//! The annotations of expressions: each `expr` node gets the text of its
//! SymPy equivalent, and is marked as a matrix, a vector or a number.

use super::declarations::{inertia_func, three};
use super::listener::{Listener, at, bound, count, half, int, less_one, split};
use super::tree::{N, Py};
use crate::error::{ErrorKind, not_ported};

impl Listener {
    /// The Python source for `Matrix([<item> for i in expr])` in the shape
    /// of `expr`; `item` comes with all that is before the `for`.
    pub(super) fn each(item: &str, expr: &str) -> String {
        format!(
            "_sm.Matrix([{item} for i in {expr}]).reshape(({expr}).shape[0], ({expr}).shape[1])"
        )
    }

    /// `node in self.matrix_expr or (expr in self.type.keys() and
    /// self.type[expr] == "matrix")`
    pub(super) fn is_matrix(&self, node: N, expr: &str) -> bool {
        node.is_some_and(|n| self.matrix_expr[n]) || self.has_type(expr, "matrix")
    }

    /// The items of `.subs({...})` for the values that assignments gave.
    pub(super) fn explicit_list(&self) -> Vec<String> {
        let pair = |(k, v): (&String, &String)| format!("{k}:{v}");
        self.explicit.iter().map(pair).collect()
    }

    /// `exitId`
    pub(super) fn exit_id(&mut self, n: usize) -> Py<()> {
        // (SymPy warns about Python's keywords)
        let id = self.t.low(self.t.get(Some(n), "ID")?)?;
        if let Ok([e1, e2]) = split(&id) {
            let side = |e: &str| Ok(self.frame(e)?.unwrap_or_else(|| e.to_string()));
            let dcm = || -> Py<String> { Ok(format!("{}.dcm({})", side(e1)?, side(e2)?)) };
            let value = dcm().unwrap_or_else(|_| id.clone());
            self.set_value(n, value);
        } else if id == "pi" {
            self.set_value(n, "_sm.pi".to_string());
            self.numeric_expr[n] = true;
        } else if id == "t" {
            self.set_value(n, "_me.dynamicsymbols._t".to_string());
            if !self.in_inputs && !self.in_outputs {
                self.time = true;
            }
        } else {
            let text = id + &"'".repeat(self.t.count(Some(n))?.saturating_sub(1));
            if self.has_type(&text, "matrix") {
                self.matrix_expr[n] = true;
            }
            if let Some(name) = self.symbol_table.get(&text) {
                self.tree_property[n] = Some(name.clone());
            } else if self.in_inputs {
                self.set_value(n, text);
            }
        }
        Ok(())
    }

    /// `exitInt`, `exitFloat`
    pub(super) fn exit_number(&mut self, n: usize, token: &str) -> Py<()> {
        let text = self.t.text(self.t.get(Some(n), token)?)?.to_string();
        self.set_value(n, text);
        self.numeric_expr[n] = true;
        Ok(())
    }

    /// Marks a node as its two operands are marked.
    fn mark(&mut self, n: usize, a: N, b: N) {
        let is = |v: &[bool], n: N| n.is_some_and(|n| v[n]);
        self.matrix_expr[n] |= is(&self.matrix_expr, a) || is(&self.matrix_expr, b);
        self.vector_expr[n] |= is(&self.vector_expr, a) || is(&self.vector_expr, b);
        self.numeric_expr[n] |= is(&self.numeric_expr, a) && is(&self.numeric_expr, b);
    }

    /// `exitAddSub`
    pub(super) fn exit_add_sub(&mut self, n: usize) -> Py<()> {
        let ctx = Some(n);
        let (a, b) = (self.expr(ctx, 0)?, self.expr(ctx, 1)?);
        self.mark(n, a, b);
        let left = self.value(a)?;
        let op = self.t.text(self.t.child(ctx, 1)?)?;
        let text = format!("{left}{op}{}", self.value(b)?);
        self.set_value(n, text);
        Ok(())
    }

    /// `exitMulDiv`, inside its `try`
    pub(super) fn exit_mul_div(&mut self, n: usize) -> Py<()> {
        let ctx = Some(n);
        let (a, b) = (self.expr(ctx, 0)?, self.expr(ctx, 1)?);
        if let (Some(x), Some(y)) = (a, b)
            && self.vector_expr[x]
            && self.vector_expr[y]
        {
            let text = format!("_me.outer({}, {})", self.value(a)?, self.value(b)?);
            self.set_value(n, text);
            return Ok(());
        }
        self.exit_add_sub(n)
    }

    /// `exitNegativeOne`
    pub(super) fn exit_negative_one(&mut self, n: usize) -> Py<()> {
        let child = self.t.child(Some(n), 1)?;
        let text = format!("-1*{}", self.value(child)?);
        self.set_value(n, text);
        // (a vector is not marked)
        self.matrix_expr[n] |= child.is_some_and(|c| self.matrix_expr[c]);
        self.numeric_expr[n] |= child.is_some_and(|c| self.numeric_expr[c]);
        Ok(())
    }

    /// `exitParens`
    pub(super) fn exit_parens(&mut self, n: usize) -> Py<()> {
        let e = self.t.get(Some(n), "expr")?;
        self.mark(n, e, e);
        let text = format!("({})", self.value(e)?);
        self.set_value(n, text);
        Ok(())
    }

    /// `exitExponent`
    pub(super) fn exit_exponent(&mut self, n: usize) -> Py<()> {
        let ctx = Some(n);
        let (a, b) = (self.expr(ctx, 0)?, self.expr(ctx, 1)?);
        self.mark(n, a, b);
        let text = format!("{}**{}", self.value(a)?, self.value(b)?);
        self.set_value(n, text);
        Ok(())
    }

    /// `exitExp`: `1.5E-07` is `1.5*10**(-7)`
    pub(super) fn exit_exp(&mut self, n: usize) -> Py<()> {
        let text = self.t.text(self.t.get(Some(n), "EXP")?)?;
        let (head, s) = text.split_once('E').ok_or(ErrorKind::ValueError)?;
        let s = match s.strip_prefix('-') {
            Some(digits) => format!("-{}", digits.trim_start_matches('0')),
            None => s.trim_start_matches('0').to_string(),
        };
        let text = format!("{head}*10**({s})");
        self.set_value(n, text);
        Ok(())
    }

    /// `exitMatrices`: `[a, b; c, d]` is `_sm.Matrix([a,b,c,d]).reshape(2, 2)`
    pub(super) fn exit_matrices(&mut self, n: usize) -> Py<()> {
        self.matrix_expr[n] = true;
        let matrix = self.t.get(Some(n), "matrix")?;
        let mut l = String::new();
        let (mut semicolons, mut commas) = (0, 0);
        for i in 0..self.t.count(matrix)? {
            let child = self.t.child(matrix, i)?;
            match self.t.text(child)? {
                ";" => {
                    semicolons += 1;
                    l.push(',');
                }
                "," => {
                    commas += 1;
                    l.push(',');
                }
                _ => {
                    if let Ok(value) = self.value(child) {
                        l += value;
                    } else {
                        let text = self.t.low(child)?;
                        l += self.symbol_table.get(&text).unwrap_or(&text);
                    }
                }
            }
        }
        let rows = semicolons + 1;
        let cols = commas / rows + 1;
        self.set_value(n, format!("_sm.Matrix({l}).reshape({rows}, {cols})"));
        Ok(())
    }

    /// `exitVectorOrDyadic`
    pub(super) fn exit_vector_or_dyadic(&mut self, n: usize) -> Py<()> {
        self.vector_expr[n] = true;
        let ch = self.t.get(Some(n), "vec")?;
        let value = match self.t.text(self.t.child(ch, 0)?)? {
            "0>" => "0".to_string(),
            "1>>" => "1>>".to_string(),
            _ => {
                let id = self.t.low(self.t.get(ch, "ID")?)?;
                let vec_text = self.t.low(ch)?;
                if count(&id, '_') == 2 {
                    self.named_vector(&id, &vec_text)?
                } else {
                    at(&self.symbol_table, &vec_text)?.clone()
                }
            }
        };
        self.set_value(n, value);
        Ok(())
    }

    /// `P_O_Q>`, `W_A_N>`, ... in `exitVectorOrDyadic`
    fn named_vector(&self, id: &str, vec_text: &str) -> Py<String> {
        let [v1, v2, v3] = three(id)?;
        Ok(match v1 {
            "p" => {
                let (e2, e3) = (self.point(v2)?, self.point(v3)?);
                format!("{}.pos_from({})", bound(e3)?, bound(e2)?)
            }
            "w" | "alf" => {
                let of = if v1 == "w" { "vel" } else { "acc" };
                let (e2, e3) = (self.frame(v2)?, self.frame(v3)?);
                format!("{}.ang_{of}_in({})", bound(e2)?, bound(e3)?)
            }
            "v" | "a" => {
                let of = if v1 == "v" { "vel" } else { "acc" };
                format!("{}.{of}({})", bound(self.point(v2)?)?, self.sym2(v3)?)
            }
            _ => vec_text.replace('>', ""),
        })
    }

    /// `exitIndexing`
    pub(super) fn exit_indexing(&mut self, n: usize) -> Py<()> {
        let ctx = Some(n);
        let items = self.t.count(ctx)?;
        if items != 4 && items != 6 {
            return Ok(());
        }
        let part = |i| self.value(self.t.child(ctx, i)?);
        let first = part(2)?;
        let symbolic = || format!("{first} - 1");
        let mut index = less_one(first).unwrap_or_else(|_| symbolic());
        if items == 6 {
            index += ", ";
            // (SymPy writes the first index again where the second is no number)
            index += &part(4).and_then(less_one).unwrap_or_else(|_| symbolic());
        }
        let text = format!("{}[{index}]", self.t.low(self.t.get(ctx, "ID")?)?);
        self.set_value(n, text);
        Ok(())
    }

    /// `exitFunction`: a function in an expression
    pub(super) fn exit_function(&mut self, n: usize) -> Py<()> {
        let ch = self.t.child(Some(n), 0)?;
        let func_name = self.t.low(self.t.child(ch, 0)?)?;
        let value = match func_name.as_str() {
            "expand" | "factor" | "d" | "dt" | "evaluate" | "exclude" | "include" | "arrange"
            | "replace" => self.elementwise(n, ch, &func_name)?,
            "express" => {
                self.vector_expr[n] = true;
                self.express(ch)?
            }
            "fr" | "frstar" => {
                self.kane(n)?;
                func_name
            }
            "explicit" => {
                let e = self.expr(ch, 0)?;
                self.vector_expr[n] |= e.is_some_and(|e| self.vector_expr[e]);
                let expr = self.value(e)?;
                if self.explicit.is_empty() {
                    expr.to_string()
                } else {
                    format!("({expr}).subs({{{}}})", self.explicit_list().join(", "))
                }
            }
            "max" | "min" => {
                let mut l = String::new();
                for i in 1..self.t.count(ch)? {
                    let child = self.t.child(ch, i)?;
                    if let Ok(value) = self.value(child) {
                        l += value;
                    } else if let text @ ("," | "(" | ")") = self.t.text(child)? {
                        l += text;
                    }
                }
                let name = if func_name == "max" { "Max" } else { "Min" };
                format!("_sm.{name}{l}")
            }
            name => {
                if matches!(
                    name,
                    "roots" | "transpose" | "inv" | "inverse" | "diagmat" | "cols" | "rows"
                ) {
                    self.matrix_expr[n] = true;
                }
                if name == "cross" {
                    self.vector_expr[n] = true;
                }
                match self.function(ch, name)? {
                    Some(value) => value,
                    None => return Ok(()),
                }
            }
        };
        self.set_value(n, value);
        Ok(())
    }

    /// The functions of `exitFunction` that work on each entry of a matrix.
    fn elementwise(&mut self, n: usize, ch: N, name: &str) -> Py<String> {
        let mut l = Vec::new();
        if name == "replace" {
            // Replace(y, sin(x)=3)
            for i in 1..self.t.count(ch)? {
                let pair = || -> Py<Option<String>> {
                    let child = self.t.child(ch, i)?;
                    if self.t.text(self.t.child(child, 1)?)? != "=" {
                        return Ok(None);
                    }
                    self.pair(child).map(Some)
                };
                l.extend(pair().ok().flatten()); // except Exception: pass
            }
        }
        let e = self.expr(ch, 0)?;
        let expr = self.value(e)?;
        if name == "evaluate" {
            // Evaluate(y, a=x, b=2)
            for i in 0..half(self.t.count(ch)?, 4) {
                l.push(self.pair(self.expr(ch, 1 + i)?)?);
            }
        }
        let is_vector = e.is_some_and(|e| self.vector_expr[e]);
        if self.is_matrix(e, expr) {
            let value = match name {
                "expand" => Self::each("i.expand()", expr),
                "factor" => Self::each(&format!("_sm.factor(i, {})", self.val(ch, 1)?), expr),
                "d" => Self::each(&format!("i.diff({})", self.val(ch, 1)?), expr),
                "dt" if is_vector => Self::each("i.dt()", expr),
                "dt" => Self::each("i.diff(_sm.Symbol('t'))", expr),
                "evaluate" | "replace" => Self::each(&format!("i.subs({{{}}})", l.join(",")), expr),
                "arrange" => {
                    // (without a blank before `for`)
                    let x = self.val(ch, 2)?;
                    format!(
                        "_sm.Matrix([i.collect({x})for i in {expr}])\
                         .reshape(({expr}).shape[0], ({expr}).shape[1])"
                    )
                }
                _ => {
                    // (SymPy's brackets do not match here)
                    let e = if name == "exclude" { "0" } else { "1" };
                    let x = self.val(ch, 1)?;
                    format!(
                        "_sm.Matrix([i.collect({x}]).coeff({x},{e})for i in {expr})\
                         .reshape(({expr}).shape[0], ({expr}).shape[1])"
                    )
                }
            };
            self.matrix_expr[n] = true;
            return Ok(value);
        }
        Ok(match name {
            "expand" => format!("({expr}).expand()"),
            "factor" => format!("_sm.factor(({expr}), {})", self.val(ch, 1)?),
            "d" if self.t.count(ch)? == 8 => {
                let frame = self.sym2(&self.low(ch, 2)?)?;
                format!("({expr}).diff({}, {frame})", self.val(ch, 1)?)
            }
            "d" => format!("({expr}).diff({})", self.val(ch, 1)?),
            "dt" if self.t.count(ch)? == 6 => {
                format!("({expr}).dt({})", self.sym2(&self.low(ch, 1)?)?)
            }
            "dt" if is_vector => format!("({expr}).dt()"),
            "dt" => format!("({expr}).diff(_sm.Symbol('t'))"),
            "evaluate" if !self.explicit.is_empty() => format!(
                "({expr}).subs({{{}}}).subs({{{}}})",
                self.explicit_list().join(","),
                l.join(",")
            ),
            "evaluate" | "replace" => format!("({expr}).subs({{{}}})", l.join(",")),
            "arrange" => format!("({expr}).collect({})", self.val(ch, 2)?),
            _ => {
                let e = if name == "exclude" { "0" } else { "1" };
                let x = self.val(ch, 1)?;
                format!("({expr}).collect({x}).coeff({x},{e})")
            }
        })
    }

    /// `a:b`, from the first and the third child of `a = b`
    fn pair(&self, e: N) -> Py<String> {
        let left = self.value(self.t.child(e, 0)?)?;
        Ok(format!("{left}:{}", self.value(self.t.child(e, 2)?)?))
    }

    /// The functions of `exitFunction` that only read; `None` for a name
    /// it does not know.
    fn function(&self, ch: N, name: &str) -> Py<Option<String>> {
        let val = |i| self.val(ch, i);
        let low = |i| self.low(ch, i);
        let items = self.t.count(ch)?;
        // the points, bodies or speeds after the first argument
        let rest = 1..half(items, 1);
        Ok(Some(match name {
            // Taylor(y, 0:2, w=a, x=0)
            "taylor" => {
                let mut out = format!("({})", val(0)?);
                let order = self.val(self.expr(ch, 1)?, 1)?;
                for i in 0..half(items, 6) {
                    let child = self.expr(ch, 2 + i)?;
                    let x = self.value(self.t.child(child, 0)?)?;
                    let x0 = self.value(self.t.child(child, 2)?)?;
                    out += &format!(".series({x}, {x0}, {order}).removeO()");
                }
                out
            }
            "polynomial" => format!("_sm.Poly({}, {})", val(0)?, val(1)?),
            // Roots(Poly, x, 2), Roots([1; 2; 3; 4])
            "roots" => {
                let e = self.expr(ch, 0)?;
                let expr = self.value(e)?;
                if self.is_matrix(e, expr) {
                    format!("[i.evalf() for i in _sm.solve(_sm.Poly({expr}, x),x)]")
                } else {
                    format!("[i.evalf() for i in _sm.solve({expr}, {})]", val(1)?)
                }
            }
            "transpose" => format!("({}).T", val(0)?),
            "inv" | "inverse" => format!("({})**(-1)", val(0)?),
            "eig" => format!(
                "_sm.Matrix([i.evalf() for i in ({}).eigenvals().keys()])",
                val(0)?
            ),
            "diagmat" => return self.diagmat(ch, items),
            "cols" | "rows" => self.cols(ch, items, name)?,
            "det" | "trace" => format!("({}).{name}()", val(0)?),
            "element" => format!(
                "({})[{},{}]",
                val(0)?,
                less_one(val(1)?)?,
                less_one(val(2)?)?
            ),
            "cos" | "sin" | "tan" | "cosh" | "sinh" | "tanh" | "acos" | "asin" | "atan" | "log"
            | "exp" | "sqrt" | "factorial" | "floor" | "sign" => {
                format!("_sm.{name}({})", val(0)?)
            }
            "ceil" => format!("_sm.ceiling({})", val(0)?),
            "sqr" => format!("({})**2", val(0)?),
            "log10" => format!("_sm.log({}, 10)", val(0)?),
            "atan2" => format!("_sm.atan2({}, {})", val(0)?, val(1)?),
            "int" | "round" => format!("{name}({})", val(0)?),
            "abs" => format!("_sm.Abs({})", val(0)?),
            "coef" => self.coef(ch)?,
            "rhs" => at(&self.explicit, val(0)?)?.clone(),
            "dot" => {
                let e = self.expr(ch, 1)?;
                let matrix = self.t.child(e, 0)?;
                let items = self.t.count(matrix)?;
                if e.is_some_and(|e| self.matrix_expr[e]) {
                    let dot = |i| Ok(format!("_me.dot({}, {})", val(0)?, self.val(matrix, i)?));
                    let l = (0..half(items, 1)).map(dot).collect::<Py<Vec<_>>>()?;
                    let l = l.join(",");
                    if items == 0 {
                        // the name of a matrix: (0 - 1) // 2 rows
                        "_sm.Matrix([]).reshape(-1, 1)".to_string()
                    } else {
                        format!("_sm.Matrix([{l}]).reshape({}, 1)", half(items, 1))
                    }
                } else {
                    format!("_me.dot({}, {})", val(0)?, val(1)?)
                }
            }
            "cross" => format!("_me.cross({}, {})", val(0)?, val(1)?),
            "mag" => format!("{}.magnitude()", val(0)?),
            // MATRIX(A, I_R>>)
            "matrix" => {
                let frame = self.frame(&low(0)?)?;
                format!("({}).to_matrix({})", val(1)?, bound(frame)?)
            }
            // VECTOR(A, ROWS(EIGVECS,1))
            "vector" => {
                let frame = self.frame(&low(0)?)?;
                let v = val(1)?;
                let f = bound(frame)?;
                format!("{v}[0]*{f}.x +{v}[1]*{f}.y +{v}[2]*{f}.z")
            }
            // CM(O), CM(O, P1, R)
            "cm" => {
                let point = low(0)?;
                let text = if self.ty2(&point)? == "point" {
                    ""
                } else {
                    ".point"
                };
                let (point, bodies) = if items == 4 {
                    let all: Vec<_> = self.bodies.values().cloned().collect();
                    (self.sym2(&point)?, all)
                } else {
                    let name = |i| Ok(self.sym2(&low(i)?)?.to_string());
                    let all = rest.map(name).collect::<Py<Vec<_>>>()?;
                    (self.sym2(&point)?, all)
                };
                let bodies = bodies.join(", ");
                format!("_me.functions.center_of_mass({point}{text},{bodies})")
            }
            // PARTIALS(V_P1_E>,U1)
            "partials" => {
                let mut speeds = Vec::new();
                for i in rest {
                    let speed = at(&self.symbol_table, &low(i)?)?;
                    speeds.push(if self.kd_equivalents2.is_empty() {
                        speed.clone()
                    } else {
                        at(&self.kd_equivalents2, speed)?.clone()
                    });
                }
                let v = low(0)?.replace('>', "");
                let [_, v2, v3] = three(&v)?;
                let point = self.point(v2)?;
                let frame = self.sym2(v3)?;
                let speeds = speeds.join(",");
                format!("{}.partial_velocity({frame}, {speeds})", bound(point)?)
            }
            "unitvec" => format!("({}).normalize()", val(0)?),
            "units" => {
                let first = low(0)?;
                // (the second is read only after `deg` and `rad`)
                let second = if first == "deg" || first == "rad" {
                    low(1)?
                } else {
                    String::new()
                };
                match (first.as_str(), second.as_str()) {
                    ("deg", "rad") => "0.0174533".to_string(),
                    ("rad", "deg") => "57.2958".to_string(),
                    _ => return Err(ErrorKind::UnboundLocalError),
                }
            }
            // Mass(A), Mass()
            "mass" => {
                let mut l = Vec::new();
                let id = |i| self.t.low(self.t.nth(ch, "ID", i)?);
                let mut named = || -> Py<()> {
                    id(0)?;
                    for i in 0..half(items, 1) {
                        l.push(format!("{}.mass", self.sym2(&id(i)?)?));
                    }
                    Ok(())
                };
                // except Exception: (after the names that were found)
                if named().is_err() {
                    l.extend(self.bodies.values().map(|b| format!("{b}.mass")));
                }
                l.join("+")
            }
            _ => return Ok(None),
        }))
    }

    /// `Diagmat(3, 1)`, `Diagmat(n, m, x)`
    fn diagmat(&self, ch: N, items: usize) -> Py<Option<String>> {
        Ok(match items {
            6 => {
                let n = int(self.val(ch, 0)?)?;
                let n = match n.as_i64() {
                    Some(n) if n < 10_000_000 => usize::try_from(n).unwrap_or(0),
                    _ => not_ported("parse_autolev: Diagmat of more than ten million"),
                };
                let l = if n == 0 {
                    vec![]
                } else {
                    vec![self.val(ch, 1)?; n]
                };
                Some(format!("_sm.diag({})", l.join(",")))
            }
            8 => {
                let (n, m, x) = (self.val(ch, 0)?, self.val(ch, 1)?, self.val(ch, 2)?);
                Some(format!(
                    "_sm.Matrix([{x} if i==j else 0 for i in range({n}) for j in range({m})])\
                     .reshape({n}, {m})"
                ))
            }
            _ => None,
        })
    }

    /// `Cols(A)`, `Cols(A, 1)`, `Cols(A, 1, 2:4, 3)`, and `Rows`
    fn cols(&self, ch: N, items: usize, name: &str) -> Py<String> {
        let (e1, e2) = if name == "cols" {
            ("col", ".T.")
        } else {
            ("row", ".")
        };
        Ok(match items {
            4 => format!("({}).{e1}s", self.val(ch, 0)?),
            6 => format!(
                "({}).{e1}({})",
                self.val(ch, 0)?,
                less_one(self.val(ch, 1)?)?
            ),
            _ => {
                let mut l = Vec::new();
                for i in 4..items {
                    let child = self.t.child(ch, i)?;
                    let mut add = || -> Py<()> {
                        let text = |i| self.t.text(self.t.child(child, i)?);
                        let mut row = |j: &str| -> Py<()> {
                            let matrix = self.value(self.t.child(ch, 2)?)?;
                            l.push(format!("({matrix}){e2}row({j})"));
                            Ok(())
                        };
                        if self.t.count(child)? > 1 && text(1)? == ":" {
                            let (a, b) = (int(text(0)?)?, int(text(2)?)?);
                            let (Some(a), Some(b)) = (a.as_i64(), b.as_i64()) else {
                                not_ported("parse_autolev: a range of huge numbers")
                            };
                            if b.saturating_sub(a) > 10_000_000 {
                                not_ported("parse_autolev: ten million rows")
                            }
                            for j in a..=b {
                                row(&(j - 1).to_string())?;
                            }
                            Ok(())
                        } else {
                            row(&less_one(self.t.text(child)?)?)
                        }
                    };
                    let _ = add(); // except Exception: pass
                }
                format!("_sm.Matrix([{}])", l.join(","))
            }
        })
    }

    /// `Coef(y, x)`, `Coef([y1; y2], [x1, x2])`
    fn coef(&self, ch: N) -> Py<String> {
        let (a, b) = (self.expr(ch, 0)?, self.expr(ch, 1)?);
        let is_matrix = |e: N| e.is_some_and(|e| self.matrix_expr[e]);
        if !(is_matrix(a) && is_matrix(b)) {
            return Ok(format!(
                "({}).expand().coeff({})",
                self.value(a)?,
                self.value(b)?
            ));
        }
        let entries = |m: N| -> Py<usize> {
            let mut n = 0;
            for i in 0..self.t.count(m)? {
                n += usize::from(self.t.rule(self.t.child(m, i)?).is_ok());
            }
            Ok(n)
        };
        let (a, b) = (self.t.child(a, 0)?, self.t.child(b, 0)?);
        let (icount, jcount) = (entries(a)?, entries(b)?);
        let mut l = Vec::new();
        for i in 0..icount {
            for j in 0..jcount {
                l.push(format!(
                    "{}.expand().coeff({})",
                    self.val(a, i)?,
                    self.val(b, j)?
                ));
            }
        }
        let l = l.join(", ");
        Ok(format!("_sm.Matrix([{l}]).reshape({icount}, {jcount})"))
    }

    /// `Express(A2>, B)`, and with it all that `Inertia` can be asked for
    fn express(&self, ch: N) -> Py<String> {
        let name = self.low(ch, 1)?;
        let frame = if self.ty2(&name)? == "frame" {
            self.sym2(&name)?.to_string()
        } else {
            format!("{}_f", self.sym2(&name)?)
        };
        let e = self.expr(ch, 0)?;
        let text = self.t.low(e)?;
        if text == "1>>" {
            return Ok(format!("_me.inertia({frame}, 1, 1, 1)"));
        }
        let sum = |bodies: &[String], v2: &str| -> Py<String> {
            let one = |v1: &String| inertia_func(self, v1, v2, &frame).transpose();
            let l = bodies.iter().filter_map(one).collect::<Py<Vec<_>>>()?;
            Ok(l.join(" + "))
        };
        // I_P_O>>
        if text.starts_with('i') && count(&text, '_') == 2 && text.ends_with(">>") {
            let [_, v1, v2] = three(&text[..text.len() - 2])?;
            return sum(&[v1.to_string()], v2);
        }
        let call = self.t.child(e, 0)?;
        if self.t.low(self.t.child(call, 0)?)? == "inertia" {
            // Inertia(O), Inertia(O, P, R)
            let id = |i| self.t.low(self.t.nth(call, "ID", i)?);
            let items = self.t.count(call)?;
            let v2 = id(0)?;
            let bodies = if items == 4 {
                self.bodies.keys().cloned().collect()
            } else {
                (1..half(items, 2)).map(id).collect::<Py<Vec<_>>>()?
            };
            return sum(&bodies, &v2);
        }
        // (a body is not turned into its frame)
        Ok(format!(
            "({}).express({})",
            self.value(e)?,
            self.sym2(&name)?
        ))
    }

    /// `Fr() + FrStar()`: writes Kane's equations before the statement.
    fn kane(&mut self, n: usize) -> Py<()> {
        if !self.kane_parsed {
            self.kinematics(n)?;
        }
        // deal with velocity constraints
        for i in &self.dependent_variables {
            self.u_dep.push(i.clone());
            if let Some(at) = self.u_ind.iter().position(|u| u == i) {
                self.u_ind.remove(at);
            }
        }
        let known = &self.kd_equivalents;
        self.u_dep.retain(|i| !known.values().any(|v| v == i));
        let parent = self.t.parent(n);
        if !parent.is_some_and(|p| self.fr_expr[p]) {
            let forces: Vec<String> = self
                .forces
                .iter()
                .map(|(k, v)| format!("({k},{v})"))
                .collect();
            let u_dep = if self.u_dep.is_empty() {
                String::new()
            } else {
                format!(", u_dependent=[{}]", self.u_dep.join(", "))
            };
            let constraints = if self.dependent_variables.is_empty() {
                ""
            } else {
                ", velocity_constraints = velocity_constraints"
            };
            let bodies: Vec<&str> = self.bodies.values().map(String::as_str).collect();
            let text = format!(
                "kd_eqs = [{}]\n\
                 forceList = [{}]\n\
                 kane = _me.KanesMethod({}, q_ind=[{}], u_ind=[{}]{u_dep}, \
                 kd_eqs = kd_eqs{constraints})\n\
                 fr, frstar = kane.kanes_equations([{}], forceList)\n",
                self.kd_eqs.join(", "),
                forces.join(", "),
                self.newtonian.as_ref().ok_or(ErrorKind::TypeError)?,
                self.q_ind.join(","),
                self.u_ind.join(", "),
                bodies.join(", ")
            );
            self.write(&text);
            if let Some(p) = parent {
                self.fr_expr[p] = true;
            }
        }
        self.kane_parsed = true;
        Ok(())
    }

    /// The coordinates, speeds and kinematic equations, on the first `Fr()`.
    fn kinematics(&mut self, n: usize) -> Py<()> {
        for i in &mut self.kd_eqs {
            let mut sides = i.trim().split('-');
            let a = sides.next().unwrap_or_default();
            let b = sides.next().ok_or(ErrorKind::IndexError)?;
            let plain = |s: &str| at(&self.symbol_table, &s.replace('\'', "")).cloned();
            self.q_ind.push(plain(a)?);
            self.u_ind.push(plain(b)?);
            *i = format!(
                "{} - {}",
                at(&self.symbol_table, a)?,
                at(&self.symbol_table, b)?
            );
        }
        if self.kd_eqs.is_empty() {
            self.matrix_expr[n] = true;
            let motion = |(_, t): &(&String, &String)| *t == "motionvariable";
            let names: Vec<String> = self
                .types
                .iter()
                .filter(motion)
                .map(|(k, _)| k.clone())
                .collect();
            for i in names {
                let symbol = at(&self.symbol_table, &i)?.clone();
                use super::listener::Sign::Order;
                match at(&self.sign, &symbol)? {
                    Order(0) => self.q_ind.push(symbol),
                    Order(1) => {
                        let name = format!("u_{symbol}");
                        self.symbol_table.insert(name.clone(), name.clone());
                        self.write(&format!("{name} = _me.dynamicsymbols('{name}')\n"));
                        if self.dependent_variables.contains(&symbol) {
                            self.u_dep.push(name.clone());
                        } else {
                            self.u_ind.push(name.clone());
                        }
                        self.kd_equivalents.insert(name, symbol);
                    }
                    _ => {}
                }
            }
            for (i, v) in self.kd_equivalents.iter() {
                self.kd_eqs.push(format!("{v}-{i}"));
            }
        }
        if self.u_ind.is_empty() && self.kd_eqs.is_empty() {
            self.u_ind = std::mem::take(&mut self.q_ind);
        }
        Ok(())
    }
}
