//! The declarations: `CONSTANTS`, `VARIABLES`, `FRAMES`, `MASS`, `INERTIA`, ...

use rsympy_num::Int;

use super::listener::{Dict, Listener, Sign, at, bound, count, half, int, split};
use super::tree::{N, Py};
use crate::error::{ErrorKind, not_ported};

/// The kinds that `processVariables` keeps in `self.type`.
const VARIABLES: [&str; 4] = ["variable", "specified", "motionvariable", "motionvariable'"];

/// `strfunc(z)`
fn strfunc(z: usize) -> String {
    match z {
        0 => String::new(),
        1 => "_d".to_string(),
        z => format!("_{}", "d".repeat(z)),
    }
}

impl Listener {
    /// `int(ctx.INT(i).getText())`
    fn int_token(&self, ctx: N, i: usize) -> Py<i64> {
        let v: Int = int(self.t.text(self.t.nth(ctx, "INT", i)?)?)?;
        match v.as_i64() {
            Some(v) if v < 10_000_000 => Ok(v),
            // (Python runs out of memory or time)
            _ => not_ported("parse_autolev: a range of more than ten million names"),
        }
    }

    /// `self.getValue(ctx.parentCtx.varType())`
    fn var_type(&self, ctx: usize) -> Py<String> {
        let parent = self.t.get(self.t.parent(ctx), "varType")?;
        self.value(parent).map(str::to_string)
    }

    /// `exitVarType`
    pub(super) fn exit_var_type(&mut self, n: usize) -> Py<()> {
        let mut name = self.t.low(self.t.child(Some(n), 0)?)?;
        if name.is_empty() {
            return Err(ErrorKind::IndexError);
        }
        if name.ends_with('s') && name != "bodies" {
            name.pop();
        }
        self.set_value(n, name);
        Ok(())
    }

    /// `exitVarDecl`
    pub(super) fn exit_var_decl(&mut self, n: usize) -> Py<()> {
        let kind = self.value(self.t.get(Some(n), "varType")?)?.to_string();
        match kind.as_str() {
            "constant" => self.write_constants(),
            k if VARIABLES.contains(&k) => self.write_variables(),
            "imaginary" => {
                self.write_imaginary();
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// `exitVarDecl2`
    pub(super) fn exit_var_decl2(&mut self, n: usize) -> Py<()> {
        let kind = self.var_type(n)?;
        match kind.as_str() {
            "constant" => self.process_constants(n),
            k if VARIABLES.contains(&k) => self.process_variables(n),
            "imaginary" => {
                let name = self.t.low(self.t.get(Some(n), "ID")?)?;
                self.symbol_table.insert(name.clone(), name.clone());
                self.types.insert(name.clone(), "imaginary".to_string());
                self.var_list.push(name);
                Ok(())
            }
            "frame" | "newtonian" | "point" | "particle" | "bodies" => {
                let (first, second) = self.ranges(n)?;
                for i in first.0..first.1 {
                    let all = || -> Py<Vec<i64>> {
                        let (a, b) = bound(second)?;
                        Ok((a..b).collect())
                    };
                    let mut declare = |j| self.declare_phy_entities(n, &kind, i, j);
                    let done =
                        all().and_then(|js| js.into_iter().try_for_each(|j| declare(Some(j))));
                    // except Exception:
                    if done.is_err() {
                        declare(None)?;
                    }
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// The bounds of the ranges of `A{3}`, `A{2,3}`, `A{1:2}`, `A{1:2,1:3}`
    /// (`num1` to `num4`) in `exitVarDecl2`.
    #[allow(clippy::type_complexity)]
    fn ranges(&self, n: usize) -> Py<((i64, i64), Option<(i64, i64)>)> {
        let ctx = Some(n);
        let text = self.t.text(ctx)?;
        if !text.contains('{') {
            return Ok(((1, 2), None));
        }
        let int = |i| self.int_token(ctx, i);
        Ok(match (text.contains(':'), text.contains(',')) {
            (true, false) => ((int(0)?, int(1)? + 1), None),
            (false, true) => ((1, int(0)? + 1), Some((1, int(1)? + 1))),
            (true, true) => ((int(0)?, int(1)? + 1), Some((int(2)?, int(3)? + 1))),
            (false, false) => ((1, int(0)? + 1), None),
        })
    }

    /// `declare_phy_entities`
    fn declare_phy_entities(&mut self, n: usize, kind: &str, i: i64, j: Option<i64>) -> Py<()> {
        let ctx = Some(n);
        let mut name1 = self.t.low(self.t.get(ctx, "ID")?)?;
        if self.t.text(ctx)?.contains('{') {
            name1 += &i.to_string();
            // `if j:`
            if let Some(j) = j.filter(|j| *j != 0) {
                name1 += &j.to_string();
            }
        }
        match kind {
            "frame" | "newtonian" => self.declare_frame(name1, kind == "newtonian"),
            "particle" => {
                let name2 = format!("particle_{name1}");
                let line = format!(
                    "{name2} = _me.Particle('{name1}', _me.Point('{name1}_pt'), _sm.Symbol('m'))\n"
                );
                self.symbol_table2.insert(name1.clone(), name2.clone());
                self.type2.insert(name1.clone(), "particle");
                self.bodies.insert(name1, name2);
                self.write(&line);
            }
            "point" => {
                let name2 = format!("point_{name1}");
                let line = format!("{name2} = _me.Point('{name1}')\n");
                self.symbol_table2.insert(name1.clone(), name2);
                self.type2.insert(name1, "point");
                self.write(&line);
            }
            "bodies" => self.declare_body(name1),
            _ => {}
        }
        Ok(())
    }

    fn declare_axes(&mut self, name: &str, frame: &str) {
        for (i, axis) in [(1, "x"), (2, "y"), (3, "z")] {
            self.symbol_table
                .insert(format!("{name}{i}>"), format!("{frame}.{axis}"));
        }
    }

    /// `declare_frames`
    fn declare_frame(&mut self, name1: String, newtonian: bool) {
        let name2 = format!("frame_{name1}");
        if newtonian {
            self.newtonian = Some(name2.clone());
        }
        self.declare_axes(&name1, &name2);
        self.write(&format!("{name2} = _me.ReferenceFrame('{name1}')\n"));
        self.type2.insert(name1.clone(), "frame");
        self.symbol_table2.insert(name1, name2);
    }

    /// `declare_bodies`
    fn declare_body(&mut self, name1: String) {
        let name2 = format!("body_{name1}");
        let masscenter = format!("{name2}_cm");
        let frame = format!("{name2}_f");
        self.bodies.insert(name1.clone(), name2.clone());
        self.symbol_table2.insert(name1.clone(), name2.clone());
        self.symbol_table2
            .insert(format!("{name1}o"), masscenter.clone());
        self.declare_axes(&name1, &frame);
        self.type2.insert(name1.clone(), "bodies");
        self.type2.insert(format!("{name1}o"), "point");
        self.write(&format!("{masscenter} = _me.Point('{name1}_cm')\n"));
        if let Some(n) = &self.newtonian {
            let line = format!("{masscenter}.set_vel({n}, 0)\n");
            self.write(&line);
        }
        // a dummy mass and inertia, set later in the code
        self.write(&format!(
            "{frame} = _me.ReferenceFrame('{name1}_f')\n\
             {name2} = _me.RigidBody('{name1}', {masscenter}, {frame}, _sm.symbols('m'), \
             (_me.outer({frame}.x,{frame}.x),{masscenter}))\n"
        ));
    }

    /// `processConstants`
    fn process_constants(&mut self, n: usize) -> Py<()> {
        let ctx = Some(n);
        let name = self.t.low(self.t.get(ctx, "ID")?)?;
        let text = self.t.text(ctx)?.to_string();
        let constant = || "constants".to_string();
        // CONSTANTS F = 3, G = 9.81
        if text.contains('=') {
            let value = self.value(self.t.child(ctx, 2)?);
            let line = value.map(|v| format!("{name} = _sm.S({v})\n"));
            self.symbol_table.insert(name.clone(), name.clone());
            self.write(&line?);
            self.types.insert(name, constant());
            return Ok(());
        }
        let braces = text.contains('{');
        // CONSTANTS A, B
        if !braces {
            self.symbol_table.insert(name.clone(), name.clone());
            self.types.insert(name.clone(), constant());
        }
        // CONSTANTS C+, D-
        if self.t.count(ctx)? == 2 {
            let sign = match self.t.text(self.t.child(ctx, 1)?)? {
                "+" => Some('+'),
                "-" => Some('-'),
                _ => None,
            };
            if let Some(sign) = sign {
                self.sign.insert(name.clone(), Sign::Of(sign));
            }
        } else if !braces {
            self.sign.insert(name.clone(), Sign::Of('o'));
        }
        if !braces {
            self.var_list.push(name);
            return Ok(());
        }
        // CONSTANTS K{4}, A{1:2, 1:2}, B{1:2}
        let ((num1, num2), second) = self.constant_ranges(ctx, &text)?;
        for i in num1..num2 {
            let Some((num3, num4)) = second else {
                let name = format!("{name}{i}");
                self.symbol_table.insert(name.clone(), name.clone());
                self.add_constant(name);
                continue;
            };
            for j in num3..num4 {
                let full = format!("{name}{i}{j}");
                // (`A{2,3}` keeps only its last name in the table)
                let key = if text.contains(':') { &full } else { &name };
                self.symbol_table.insert(key.clone(), full.clone());
                self.add_constant(full);
            }
        }
        Ok(())
    }

    fn add_constant(&mut self, name: String) {
        self.types.insert(name.clone(), "constants".to_string());
        self.sign.insert(name.clone(), Sign::Of('o'));
        self.var_list.push(name);
    }

    /// `num1` to `num4` of `processConstants`
    #[allow(clippy::type_complexity)]
    fn constant_ranges(&self, ctx: N, text: &str) -> Py<((i64, i64), Option<(i64, i64)>)> {
        let int = |i| self.int_token(ctx, i);
        let pair = text.contains(',');
        Ok(if text.contains(':') {
            let first = (int(0)?, int(1)? + 1);
            let second = if pair {
                Some((int(2)?, int(3)? + 1))
            } else {
                None
            };
            (first, second)
        } else {
            let first = (1, int(0)? + 1);
            // INT(1) is read in the loop over the first index
            let second = if pair && first.1 > 1 {
                Some((1, int(1)? + 1))
            } else {
                None
            };
            (first, second)
        })
    }

    /// The names of `self.var_list` with this sign, in order.
    fn signed(&self, sign: Sign) -> Py<Vec<String>> {
        let mut out = Vec::new();
        for x in &self.var_list {
            if *at(&self.sign, x)? == sign {
                out.push(x.clone());
            }
        }
        Ok(out)
    }

    /// `writeConstants`
    fn write_constants(&mut self) -> Py<()> {
        let lists = [
            (self.signed(Sign::Of('o'))?, ""),
            (self.signed(Sign::Of('+'))?, ", nonnegative=True"),
            (self.signed(Sign::Of('-'))?, ", nonpositive=True"),
        ];
        let real = match self.settings.get("complex").map(String::as_str) {
            None | Some("on") => Some(", real=True"),
            Some("off") => Some(""),
            Some(_) => None,
        };
        for (l, sign) in lists.iter().filter(|(l, _)| !l.is_empty()) {
            let (names, words, real) = (l.join(", "), l.join(" "), bound(real)?);
            self.write(&format!("{names} = _sm.symbols('{words}'{real}{sign})\n"));
        }
        self.var_list.clear();
        Ok(())
    }

    /// `processVariables`
    fn process_variables(&mut self, n: usize) -> Py<()> {
        let ctx = Some(n);
        let name = self.t.low(self.t.get(ctx, "ID")?)?;
        let text = self.t.text(ctx)?.to_string();
        let items = self.t.count(ctx)?;
        // SPECIFIED F = X*N1> + Y*N2>
        if text.contains('=') {
            let quotes = "'".repeat(items.saturating_sub(3));
            let value = self.value(self.t.get(ctx, "expr")?)?;
            let line = format!("{name}{quotes} = {value}\n");
            self.write(&line);
            return Ok(());
        }
        let dash_count = text.contains('\'').then(|| count(&text, '\''));
        // VARIABLES QA, QB
        if items == 1 {
            self.symbol_table.insert(name.clone(), name.clone());
            self.variable_type(n, &name)?;
            self.sign.insert(name.clone(), Sign::Order(0));
            self.var_list.push(name);
        // VARIABLES X', Y''
        } else if let Some(d) = dash_count
            && !text.contains('{')
        {
            self.max_degree = self.max_degree.max(d);
            for i in 0..items {
                let new = name.clone() + &strfunc(i);
                let old = name.clone() + &"'".repeat(i);
                self.sign.insert(new.clone(), Sign::Order(i));
                self.symbol_table.insert(old.clone(), new.clone());
                self.variable_type(n, &old)?;
                self.var_list.push(new);
            }
        // VARIABLES X{3}, Y{2}
        } else if text.contains('{') {
            self.max_degree = self.max_degree.max(dash_count.unwrap_or(0));
            let ((num1, num2), second) = self.ranges(n)?;
            for i in num1..num2 {
                let mut names = || -> Py<()> {
                    let (num3, num4) = bound(second)?;
                    for j in num3..num4 {
                        self.add_variable(n, &format!("{name}{i}{j}"), dash_count)?;
                    }
                    Ok(())
                };
                // except Exception:
                if names().is_err() {
                    self.add_variable(n, &format!("{name}{i}"), dash_count)?;
                }
            }
        }
        Ok(())
    }

    /// `self.type.update({name: ...})` for the kinds of variables
    fn variable_type(&mut self, n: usize, name: &str) -> Py<()> {
        let first = self.t.child(self.t.parent(n), 0)?;
        let kind = self.value(first)?;
        if VARIABLES.contains(&kind) {
            let kind = kind.to_string();
            self.types.insert(name.to_string(), kind);
        }
        Ok(())
    }

    /// The `for z in range(dash_count+1)` of `processVariables`, and what
    /// its `except` does instead (without a `'`, `dash_count` is unbound).
    fn add_variable(&mut self, n: usize, name: &str, dash_count: Option<usize>) -> Py<()> {
        let mut orders = || -> Py<()> {
            for z in 0..=bound(dash_count)? {
                self.add_derivative(n, name, z)?;
            }
            Ok(())
        };
        orders().or_else(|_| self.add_derivative(n, name, 0))
    }

    fn add_derivative(&mut self, n: usize, name: &str, z: usize) -> Py<()> {
        let old = name.to_string() + &"'".repeat(z);
        let new = name.to_string() + &strfunc(z);
        self.symbol_table.insert(old.clone(), new.clone());
        self.variable_type(n, &old)?;
        self.sign.insert(new.clone(), Sign::Order(z));
        self.var_list.push(new);
        Ok(())
    }

    /// `writeVariables`
    fn write_variables(&mut self) -> Py<()> {
        if !self.var_list.is_empty() {
            for i in 0..=self.max_degree {
                let names = self.signed(Sign::Order(i))?;
                // `q_dd` is dynamicsymbols('q_', 2)
                let cut = i.min(2);
                let l: Vec<&str> = names
                    .iter()
                    .map(|k| &k[..k.len().saturating_sub(cut)])
                    .collect();
                let order = if i == 0 {
                    String::new()
                } else {
                    format!(", {i}")
                };
                self.write(&format!(
                    "{} = _me.dynamicsymbols('{}'{order})\n",
                    names.join(", "),
                    l.join(" ")
                ));
            }
            self.max_degree = 0;
        }
        self.var_list.clear();
        Ok(())
    }

    /// `writeImaginary`
    fn write_imaginary(&mut self) {
        let names = self.var_list.join(", ");
        let words = self.var_list.join(" ");
        self.write(&format!(
            "{names} = _sm.symbols('{words}')\n{names} = _sm.I\n"
        ));
        self.var_list.clear();
    }

    /// A name that a declaration of a mass or an inertia uses first: a new
    /// constant.
    fn new_constant(&mut self, name: &str) {
        self.symbol_table.insert(name.to_string(), name.to_string());
        self.types.insert(name.to_string(), "constants".to_string());
        self.write(&format!("{name} = _sm.symbols('{name}')\n"));
    }

    /// The value of an expression, a number as `_sm.S(3)`.
    fn sympy_value(&self, e: N) -> Py<String> {
        let value = self.value(e)?;
        Ok(if e.is_some_and(|e| self.numeric_expr[e]) {
            format!("_sm.S({value})")
        } else {
            value.to_string()
        })
    }

    /// `exitMassDecl2`
    pub(super) fn exit_mass_decl2(&mut self, n: usize) -> Py<()> {
        let ctx = Some(n);
        let particle = self.t.low(self.t.child(ctx, 0)?)?;
        let particle = self.sym2(&particle)?.to_string();
        let expr = self.t.get(ctx, "expr")?;
        let mass = if count(self.t.text(ctx)?, '=') == 2 {
            let e = self.sympy_value(self.expr(expr, 1)?)?;
            let mass = self.low(expr, 0)?;
            self.symbol_table.insert(mass.clone(), mass.clone());
            self.write(&format!("{mass} = {e}\n"));
            mass
        } else if let Ok(mass) = self.sympy_value(expr) {
            mass
        } else {
            let mass = self.t.low(expr)?;
            self.new_constant(&mass);
            mass
        };
        self.write(&format!("{particle}.mass = {mass}\n"));
        Ok(())
    }

    /// `exitInertiaDecl`
    pub(super) fn exit_inertia_decl(&mut self, n: usize) -> Py<()> {
        let ctx = Some(n);
        let id = |l: &Listener, i| l.t.low(l.t.nth(ctx, "ID", i)?);
        let num = if id(self, 1).is_ok() { 5 } else { 2 };
        let mut inertia_list = Vec::new();
        for i in 0..half(self.t.count(ctx)?, num) {
            let e = self.expr(ctx, i)?;
            if let Ok(value) = self.sympy_value(e) {
                inertia_list.push(value);
            } else {
                let name = self.t.low(e)?;
                self.new_constant(&name);
                inertia_list.push(name);
            }
        }
        while inertia_list.len() < 6 {
            inertia_list.push("0".to_string());
        }
        let list = inertia_list.join(", ");
        // INERTIA A_P(B), ...: about the point P, in the frame B
        let about_point = || -> Py<(String, String, String)> {
            let frame = self.sym2(&id(self, 1)?)?.to_string();
            let name = id(self, 0)?;
            let mut parts = name.split('_');
            let body = parts.next().unwrap_or_default();
            let point = parts.next().ok_or(ErrorKind::IndexError)?;
            let new = self.sym2(point)?;
            let line = format!(
                "{}.inertia = (_me.inertia({frame}, {list}), {new})\n",
                self.sym2(body)?
            );
            Ok((body.to_string(), point.to_string(), line))
        };
        let (body, point, line) = if let Ok(v) = about_point() {
            v
        } else {
            let id = id(self, 0)?;
            let body = self.sym2(&id)?;
            let line = format!("{body}.inertia = (_me.inertia({body}_f, {list}), {body}_cm)\n");
            let center = format!("{id}o");
            (id, center, line)
        };
        self.inertia_point.insert(body, point);
        self.write(&line);
        Ok(())
    }
}

/// `inertia_func(self, v1, v2, l, frame)`: what it appends to `l`
pub(super) fn inertia_func(l: &Listener, v1: &str, v2: &str, frame: &str) -> Py<Option<String>> {
    let of_mass = |body: &str, point: &str| -> Py<String> {
        Ok(format!(
            "_me.inertia_of_point_mass({body}.mass, {body}.masscenter.pos_from({}), {frame})",
            l.sym2(point)?
        ))
    };
    let body = |d: &Dict<String>| at(d, v1).cloned();
    Ok(match l.ty2(v1)? {
        "particle" => {
            let body = body(&l.bodies)?;
            Some(format!(
                "_me.inertia_of_point_mass({body}.mass, {body}.point.pos_from({}), {frame})",
                l.sym2(v2)?
            ))
        }
        "bodies" => {
            let about = at(&l.inertia_point, v1)?;
            let center = format!("{v1}o");
            Some(if v2 == about {
                format!("{}.inertia[0]", body(&l.symbol_table2)?)
            } else {
                let body = body(&l.bodies)?;
                if *about == center {
                    format!("{body}.inertia[0] + {}", of_mass(&body, v2)?)
                } else if v2 == center {
                    format!("{body}.inertia[0] - {}", of_mass(&body, about)?)
                } else {
                    format!(
                        "{body}.inertia[0] - {} + {}",
                        of_mass(&body, about)?,
                        of_mass(&body, v2)?
                    )
                }
            })
        }
        _ => None,
    })
}

/// `text.split('_')` for the three parts of `P_O_Q>`
pub(super) fn three(text: &str) -> Py<[&str; 3]> {
    split(text)
}
