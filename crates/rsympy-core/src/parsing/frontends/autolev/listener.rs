//! `MyListener`: its state, and the statements that are not declarations.

use rsympy_num::{Int, PyDict};

use super::tree::{N, Py, Tree};
use crate::error::ErrorKind;
use crate::parsing::pyrepr::str_repr;

pub(super) type Dict<V> = PyDict<String, V>;

/// An entry of `self.sign`.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Sign {
    /// `"o"`, `"+"` or `"-"`, for a constant
    Of(char),
    /// the order of the derivative, for a variable
    Order(usize),
}

/// An entry of `self.inputs`: a value, or a value and its unit.
pub(super) enum Input {
    One(String),
    Two(String, String),
}

impl Input {
    /// The entry where Python appends it to a `str`.
    pub(super) fn str(&self) -> Py<&str> {
        match self {
            Input::One(s) => Ok(s),
            Input::Two(..) => Err(ErrorKind::TypeError),
        }
    }

    /// `x[0] if type(x) is tuple else x`
    fn value(&self) -> &str {
        match self {
            Input::One(s) | Input::Two(s, _) => s,
        }
    }

    /// `str(x)`
    fn to_str(&self) -> String {
        match self {
            Input::One(s) => s.clone(),
            Input::Two(a, b) => format!("({}, {})", str_repr(a), str_repr(b)),
        }
    }
}

pub(super) struct Listener {
    pub(super) t: Tree,
    pub(super) include_numeric: bool,
    /// What the nodes are annotated with, by node.
    pub(super) tree_property: Vec<Option<String>>,
    pub(super) matrix_expr: Vec<bool>,
    pub(super) numeric_expr: Vec<bool>,
    pub(super) vector_expr: Vec<bool>,
    pub(super) fr_expr: Vec<bool>,
    pub(super) symbol_table: Dict<String>,
    pub(super) symbol_table2: Dict<String>,
    pub(super) sign: Dict<Sign>,
    pub(super) var_list: Vec<String>,
    /// `self.type`
    pub(super) types: Dict<String>,
    pub(super) type2: Dict<&'static str>,
    pub(super) output_code: String,
    pub(super) explicit: Dict<String>,
    pub(super) max_degree: usize,
    pub(super) inputs: Dict<Input>,
    pub(super) outputs: Vec<String>,
    pub(super) settings: Dict<String>,
    pub(super) in_inputs: bool,
    pub(super) in_outputs: bool,
    pub(super) newtonian: Option<String>,
    pub(super) bodies: Dict<String>,
    pub(super) constants: Vec<String>,
    pub(super) forces: Dict<String>,
    pub(super) q_ind: Vec<String>,
    pub(super) u_ind: Vec<String>,
    pub(super) u_dep: Vec<String>,
    pub(super) kd_eqs: Vec<String>,
    pub(super) dependent_variables: Vec<String>,
    pub(super) kd_equivalents: Dict<String>,
    pub(super) kd_equivalents2: Dict<String>,
    pub(super) inertia_point: Dict<String>,
    pub(super) kane_parsed: bool,
    /// `self.t`: whether the time appeared
    pub(super) time: bool,
}

/// `d[k]`
pub(super) fn at<'a, V>(d: &'a Dict<V>, k: &str) -> Py<&'a V> {
    d.get(k).ok_or(ErrorKind::KeyError)
}

/// A local variable that not every branch sets.
pub(super) fn bound<T>(v: Option<T>) -> Py<T> {
    v.ok_or(ErrorKind::UnboundLocalError)
}

/// `int(text)`: the texts here have no blanks or underscores.
pub(super) fn int(text: &str) -> Py<Int> {
    text.parse().map_err(|_| ErrorKind::ValueError)
}

/// `str(int(text) - 1)`
pub(super) fn less_one(text: &str) -> Py<String> {
    Ok((int(text)? - Int::small(1)).to_string())
}

/// `text.split('_')`, for exactly `K` parts
pub(super) fn split<const K: usize>(text: &str) -> Py<[&str; K]> {
    let parts: Vec<&str> = text.split('_').collect();
    parts.try_into().map_err(|_| ErrorKind::ValueError)
}

/// `range((count - less) // 2)`
pub(super) fn half(count: usize, less: usize) -> usize {
    count.saturating_sub(less) / 2
}

pub(super) fn count(text: &str, c: char) -> usize {
    text.matches(c).count()
}

impl Listener {
    pub(super) fn new(t: Tree, include_numeric: bool) -> Listener {
        let n = t.len();
        Listener {
            t,
            include_numeric,
            tree_property: vec![None; n],
            matrix_expr: vec![false; n],
            numeric_expr: vec![false; n],
            vector_expr: vec![false; n],
            fr_expr: vec![false; n],
            symbol_table: Dict::new(),
            symbol_table2: Dict::new(),
            sign: Dict::new(),
            var_list: Vec::new(),
            types: Dict::new(),
            type2: Dict::new(),
            output_code: "import sympy.physics.mechanics as _me\n\
                          import sympy as _sm\n\
                          import math as m\n\
                          import numpy as _np\n\
                          \n"
            .to_string(),
            explicit: Dict::new(),
            max_degree: 0,
            inputs: Dict::new(),
            outputs: Vec::new(),
            settings: Dict::new(),
            in_inputs: false,
            in_outputs: false,
            newtonian: None,
            bodies: Dict::new(),
            constants: Vec::new(),
            forces: Dict::new(),
            q_ind: Vec::new(),
            u_ind: Vec::new(),
            u_dep: Vec::new(),
            kd_eqs: Vec::new(),
            dependent_variables: Vec::new(),
            kd_equivalents: Dict::new(),
            kd_equivalents2: Dict::new(),
            inertia_point: Dict::new(),
            kane_parsed: false,
            time: false,
        }
    }

    pub(super) fn write(&mut self, text: &str) {
        self.output_code.push_str(text);
    }

    /// `self.getValue(node)`
    pub(super) fn value(&self, n: N) -> Py<&str> {
        n.and_then(|n| self.tree_property[n].as_deref())
            .ok_or(ErrorKind::KeyError)
    }

    pub(super) fn set_value(&mut self, n: usize, value: String) {
        self.tree_property[n] = Some(value);
    }

    /// `ctx.expr(i)`
    pub(super) fn expr(&self, ctx: N, i: usize) -> Py<N> {
        self.t.nth(ctx, "expr", i)
    }

    /// `self.getValue(ctx.expr(i))`
    pub(super) fn val(&self, ctx: N, i: usize) -> Py<&str> {
        self.value(self.expr(ctx, i)?)
    }

    /// `ctx.expr(i).getText().lower()`
    pub(super) fn low(&self, ctx: N, i: usize) -> Py<String> {
        self.t.low(self.expr(ctx, i)?)
    }

    /// `self.symbol_table2[name]`
    pub(super) fn sym2(&self, name: &str) -> Py<&str> {
        at(&self.symbol_table2, name).map(String::as_str)
    }

    /// `self.type2[name]`
    pub(super) fn ty2(&self, name: &str) -> Py<&'static str> {
        at(&self.type2, name).copied()
    }

    /// `name in self.type.keys() and self.type[name] == what`
    pub(super) fn has_type(&self, name: &str, what: &str) -> bool {
        self.types.get(name).is_some_and(|t| t == what)
    }

    /// The SymPy point of a point or a particle; `None` where SymPy's
    /// `if self.type2[v] == "point": ... elif ... "particle": ...` sets
    /// nothing.
    pub(super) fn point(&self, v: &str) -> Py<Option<String>> {
        Ok(match self.ty2(v)? {
            "point" => Some(self.sym2(v)?.to_string()),
            "particle" => Some(format!("{}.point", self.sym2(v)?)),
            _ => None,
        })
    }

    /// [`Listener::point`], which also takes a frame.
    pub(super) fn point_or_frame(&self, v: &str) -> Py<Option<String>> {
        match self.ty2(v)? {
            "frame" => Ok(Some(self.sym2(v)?.to_string())),
            _ => self.point(v),
        }
    }

    /// The SymPy frame of a frame or a body, `None` for others.
    pub(super) fn frame(&self, v: &str) -> Py<Option<String>> {
        Ok(match self.ty2(v)? {
            "frame" => Some(self.sym2(v)?.to_string()),
            "bodies" => Some(format!("{}_f", self.sym2(v)?)),
            _ => None,
        })
    }

    /// `ParseTreeWalker.walk`, for the events the listener handles.
    pub(super) fn walk(&mut self) -> Py<()> {
        // nodes to enter, and those to leave after them
        let mut todo = vec![(0, false)];
        while let Some((n, entered)) = todo.pop() {
            let Some(label) = self.t.label(n) else {
                continue;
            };
            if entered {
                self.exit(n, label)?;
                continue;
            }
            match label {
                "Inputs2" => self.in_inputs = true,
                "Outputs" => self.in_outputs = true,
                _ => {}
            }
            todo.push((n, true));
            todo.extend(self.t.children(n).iter().rev().map(|&c| (c, false)));
        }
        Ok(())
    }

    /// `exit<label>`
    fn exit(&mut self, n: usize, label: &str) -> Py<()> {
        match label {
            "VarDecl" => self.exit_var_decl(n),
            "VarType" => self.exit_var_type(n),
            "VarDecl2" => self.exit_var_decl2(n),
            "Id" => self.exit_id(n),
            "Int" => self.exit_number(n, "INT"),
            "Float" => self.exit_number(n, "FLOAT"),
            "AddSub" => self.exit_add_sub(n),
            "MulDiv" => {
                // try: ... except Exception: pass
                let _ = self.exit_mul_div(n);
                Ok(())
            }
            "NegativeOne" => self.exit_negative_one(n),
            "Parens" => self.exit_parens(n),
            "Exponent" => self.exit_exponent(n),
            "Exp" => self.exit_exp(n),
            "Function" => self.exit_function(n),
            "Matrices" => self.exit_matrices(n),
            "VectorOrDyadic" => self.exit_vector_or_dyadic(n),
            "Indexing" => self.exit_indexing(n),
            "RegularAssign" => self.exit_regular_assign(n),
            "IndexAssign" => self.exit_index_assign(n),
            "VecAssign" => self.exit_vec_assign(n),
            "Inputs2" => self.exit_inputs2(n),
            "Outputs" => {
                self.in_outputs = false;
                Ok(())
            }
            "Outputs2" => {
                let _ = self.exit_outputs2(n);
                Ok(())
            }
            "Codegen" => self.exit_codegen(n),
            "FunctionCall" => self.exit_function_call(n),
            "Settings" => {
                let _ = self.exit_settings(n);
                Ok(())
            }
            "MassDecl2" => self.exit_mass_decl2(n),
            "InertiaDecl" => self.exit_inertia_decl(n),
            _ => Ok(()),
        }
    }

    /// The Python operator of an assignment; `None` if the text is no
    /// operator.
    fn equals(&self, ctx: N) -> Py<Option<&'static str>> {
        Ok(match self.t.text(self.t.get(ctx, "equals")?)? {
            "=" => Some("="),
            "+=" => Some("+="),
            "-=" => Some("-="),
            "*=" => Some("*="),
            "/=" => Some("/="),
            ":=" => Some(" = "),
            "^=" => Some("**="),
            _ => None,
        })
    }

    /// `exitRegularAssign`: `ID = expr`
    fn exit_regular_assign(&mut self, n: usize) -> Py<()> {
        const MOTION: [&str; 2] = ["motionvariable", "motionvariable'"];
        let ctx = Some(n);
        let equals = self.equals(ctx)?;
        let id = self.t.get(ctx, "ID")?;
        let quotes = self.t.get(ctx, "diff")?;
        let mut a = self.t.low(id)?;
        if let Ok(quotes) = self.t.text(quotes) {
            a += &"'".repeat(count(quotes, '\''));
        }
        let expr = self.t.get(ctx, "expr")?;
        let is_motion = |l: &Listener, k: &str| at(&l.types, k).map(|t| MOTION.contains(&&**t));
        if self.types.contains_key(&a)
            && is_motion(self, &a)?
            && is_motion(self, &self.t.low(expr)?)?
        {
            let mut b = self.t.low(expr)?;
            if b.contains('\'') && !a.contains('\'') {
                std::mem::swap(&mut a, &mut b);
            }
            if !self.kane_parsed {
                self.kd_eqs.push(format!("{a}-{b}"));
                let sa = at(&self.symbol_table, &a)?.clone();
                let sb = at(&self.symbol_table, &b)?.clone();
                self.kd_equivalents.insert(sa.clone(), sb.clone());
                self.kd_equivalents2.insert(sb, sa);
            }
        }
        if self.symbol_table.contains_key(&a)
            && (self.has_type(&a, "variable") || self.has_type(&a, "motionvariable"))
        {
            let name = at(&self.symbol_table, &a)?.clone();
            let value = self.value(expr)?.to_string();
            self.explicit.insert(name, value);
            return Ok(());
        }
        if expr.is_some_and(|e| self.matrix_expr[e]) {
            self.types.insert(a.clone(), "matrix".to_string());
        }
        if !self.symbol_table.contains_key(&a) {
            self.symbol_table.insert(a.clone(), a.clone());
        }
        if let Ok([e1, e2]) = split(&a) {
            let is_frame = |e: &str| matches!(self.type2.get(e).copied(), Some("frame" | "bodies"));
            if is_frame(e1) && is_frame(e2) {
                let line = format!(
                    "{}.orient({}, 'DCM', {})\n",
                    bound(self.frame(e2)?)?,
                    bound(self.frame(e1)?)?,
                    self.value(expr)?
                );
                self.write(&line);
                return Ok(());
            }
        }
        let line = format!(
            "{} {} {}\n",
            at(&self.symbol_table, &a)?,
            bound(equals)?,
            self.value(expr)?
        );
        self.write(&line);
        Ok(())
    }

    /// `exitIndexAssign`: `ID[index] = expr`
    fn exit_index_assign(&mut self, n: usize) -> Py<()> {
        let ctx = Some(n);
        let equals = self.equals(ctx)?;
        let text = self.t.low(self.t.get(ctx, "ID")?)?;
        self.types.insert(text.clone(), "matrix".to_string());
        let index = self.t.get(ctx, "index")?;
        let expr = self.t.get(ctx, "expr")?;
        // ID[2] = expr
        if self.t.count(index)? == 1 {
            if self.t.text(self.t.child(index, 0)?)? == "1" {
                self.symbol_table.insert(text.clone(), text.clone());
                let line = format!(
                    "{text} = _sm.Matrix([[0]])\n{text}[0] = {}\n",
                    self.value(expr)?
                );
                self.write(&line);
            } else {
                let line = format!(
                    "{text} = {text}.row_insert({text}.shape[0], _sm.Matrix([[0]]))\n\
                     {text}[{text}.shape[0]-1] = {}\n",
                    self.value(expr)?
                );
                self.write(&line);
            }
        // ID[2, 2] = expr
        } else if self.t.count(index)? == 3 {
            let part = |i| {
                let value = self.value(self.t.child(index, i)?)?;
                Ok(less_one(value).unwrap_or_else(|_| format!("{value}-1")))
            };
            let (i, j) = (part(0)?, part(2)?);
            let line = format!(
                "{}[{i},{j}] {} {}\n",
                at(&self.symbol_table, &text)?,
                bound(equals)?,
                self.value(expr)?
            );
            self.write(&line);
        }
        Ok(())
    }

    /// `exitVecAssign`: `vec = expr`
    fn exit_vec_assign(&mut self, n: usize) -> Py<()> {
        let ctx = Some(n);
        let ch = self.t.get(ctx, "vec")?;
        let vec_text = self.t.low(ch)?;
        let name = self.t.low(self.t.get(ch, "ID")?)?;
        let expr = self.t.get(ctx, "expr")?;
        let line = match count(&name, '_') {
            2 => {
                let [v1, v2, v3] = split(&name)?;
                match v1 {
                    "p" => {
                        let e2 = self.point(v2)?;
                        let e3 = self.point(v3)?;
                        // ab.set_pos(na, la*a.x)
                        format!(
                            "{}.set_pos({}, {})\n",
                            bound(e3)?,
                            bound(e2)?,
                            self.value(expr)?
                        )
                    }
                    "w" | "alf" => {
                        let set = if v1 == "w" { "vel" } else { "acc" };
                        let frame = |v| -> Py<String> {
                            let body = if self.ty2(v)? == "bodies" { "_f" } else { "" };
                            Ok(format!("{}{body}", self.sym2(v)?))
                        };
                        // a.set_ang_vel(n, qad*a.z)
                        let (e2, e3) = (frame(v2)?, frame(v3)?);
                        format!("{e2}.set_ang_{set}({e3}, {})\n", self.value(expr)?)
                    }
                    "v" | "a" => {
                        let set = if v1 == "v" { "vel" } else { "acc" };
                        format!(
                            "{}.set_{set}({}, {})\n",
                            bound(self.point(v2)?)?,
                            self.sym2(v3)?,
                            self.value(expr)?
                        )
                    }
                    "i" if self.type2.get(v2).copied() == Some("bodies") => {
                        let line = format!(
                            "{}.inertia = ({}, {})\n",
                            self.sym2(v2)?,
                            self.value(expr)?,
                            self.sym2(v3)?
                        );
                        self.inertia_point.insert(v2.to_string(), v3.to_string());
                        line
                    }
                    _ => format!("{name} = {}\n", self.value(expr)?),
                }
            }
            1 => {
                let [v1, v2] = split(&name)?;
                if v1 == "force" || v1 == "torque" {
                    let e2 = self.point_or_frame(v2)?;
                    self.symbol_table.insert(vec_text, name.clone());
                    let (e2, value) = (bound(e2)?, self.value(expr)?);
                    let force = match self.forces.get(&e2) {
                        Some(f) => format!("{f} + {value}"),
                        None => value.to_string(),
                    };
                    let line = format!("{name} = {force}\n");
                    self.forces.insert(e2, force);
                    line
                } else {
                    self.symbol_table.insert(vec_text, name.clone());
                    format!("{name} = {}\n", self.value(expr)?)
                }
            }
            _ => {
                self.symbol_table.insert(vec_text, name.clone());
                format!(
                    "{name} {} {}\n",
                    self.t.text(self.t.child(ctx, 1)?)?,
                    self.value(expr)?
                )
            }
        };
        self.write(&line);
        Ok(())
    }

    /// `exitInputs2`
    fn exit_inputs2(&mut self, n: usize) -> Py<()> {
        let ctx = Some(n);
        let items = self.t.count(ctx)?;
        if items == 3 || items == 4 {
            let id = self.t.low(self.t.get(ctx, "id_diff")?)?;
            let value = self.val(ctx, 0)?.to_string();
            let input = if items == 3 {
                Input::One(value)
            } else {
                Input::Two(value, self.val(ctx, 1)?.to_string())
            };
            let key = self.symbol_table.get(&id).unwrap_or(&id).clone();
            self.inputs.insert(key, input);
        }
        self.in_inputs = false;
        Ok(())
    }

    /// `exitOutputs2`, inside its `try`
    fn exit_outputs2(&mut self, n: usize) -> Py<()> {
        let ctx = Some(n);
        let unit = self.low(ctx, 1)?;
        let mut name = at(&self.symbol_table, &self.low(ctx, 0)?)?.clone();
        if unit.contains('[') {
            name += &unit;
        }
        self.outputs.push(name);
        Ok(())
    }

    /// `exitSettings`, inside its `try`
    fn exit_settings(&mut self, n: usize) -> Py<()> {
        let name = self.t.low(self.t.child(Some(n), 0)?)?;
        let value = self.t.low(self.t.child(Some(n), 1)?)?;
        self.settings.insert(name, value);
        Ok(())
    }

    /// `exitCodegen`: the `CODE` commands
    fn exit_codegen(&mut self, n: usize) -> Py<()> {
        let call = self.t.get(Some(n), "functionCall")?;
        let name = self.t.low(self.t.child(call, 0)?)?;
        // the unknowns, after the matrix
        let unknowns = |l: &Listener| -> Py<Vec<String>> {
            (1..half(l.t.count(call)?, 2))
                .map(|i| l.val(call, i).map(str::to_string))
                .collect()
        };
        match name.as_str() {
            "algebraic" => {
                let matrix = self.val(call, 0)?.to_string();
                let e = unknowns(self)?;
                let d = self
                    .inputs
                    .iter()
                    .map(|(k, v)| Ok(format!("{k}:{}", v.str()?)))
                    .collect::<Py<Vec<_>>>()?;
                self.write(&format!(
                    "{matrix}_list = []\n\
                     for i in {matrix}:  {matrix}_list.append(i.subs({{{}}}))\n\
                     print(_sm.linsolve({matrix}_list, {}))\n",
                    d.join(", "),
                    e.join(",")
                ));
            }
            "nonlinear" => {
                let e = unknowns(self)?;
                let (mut d, mut guess) = (Vec::new(), Vec::new());
                for (i, v) in self.inputs.iter() {
                    if !self.symbol_table.contains_key(i) {
                        continue;
                    }
                    let value = match v {
                        Input::Two(j, z) if z == "deg" => format!("_np.deg2rad({j})"),
                        v => v.value().to_string(),
                    };
                    if e.contains(i) {
                        guess.push(value);
                    } else {
                        d.push(format!("{i}:{value}"));
                    }
                }
                let text = format!(
                    "matrix_list = []\n\
                     for i in {}:matrix_list.append(i.subs({{{}}}))\n\
                     print(_sm.nsolve(matrix_list,({}),({})))\n",
                    self.val(call, 0)?,
                    d.join(", "),
                    e.join(","),
                    guess.join(",")
                );
                self.write(&text);
            }
            // (`self.kane_type` is never anything but "no_args")
            "ode" | "dynamics" if self.include_numeric => self.code_dynamics()?,
            _ => {}
        }
        Ok(())
    }

    /// `CODE DYNAMICS()`: a PyDy system
    fn code_dynamics(&mut self) -> Py<()> {
        for (i, name) in self.symbol_table.iter() {
            let is = |k: &str| at(&self.types, k).map(|t| t == "constants");
            // try: ... except Exception: pass
            if is(i).and_then(|yes| Ok(yes || is(name)?)) == Ok(true) {
                self.constants.push(name.clone());
            }
        }
        // self.q_ind + self.q_dep + self.u_ind + self.u_dep, where nothing
        // ever goes into q_dep
        let q_add_u: Vec<&String> = [&self.q_ind, &self.u_ind, &self.u_dep]
            .into_iter()
            .flatten()
            .collect();
        let mut x0 = Vec::new();
        for i in &q_add_u {
            match self.inputs.get(*i) {
                Some(Input::Two(v, unit)) if unit == "deg" => {
                    x0.push(format!("{i}:_np.deg2rad({v})"));
                }
                Some(v) => x0.push(format!("{i}:{}", v.value())),
                None => {
                    let other = self.kd_equivalents.get(*i);
                    if let Some(v) = other.and_then(|k| self.inputs.get(k)) {
                        x0.push(format!("{i}:{}", v.value()));
                    }
                }
            }
        }
        let numerical_constants: Vec<&str> = self
            .constants
            .iter()
            .filter_map(|i| self.inputs.get(i).map(Input::value))
            .collect();
        let t_final = at(&self.inputs, "tfinal")?.to_str();
        let integ_stp = at(&self.inputs, "integstp")?.to_str();

        let mut const_list = Vec::new();
        if !numerical_constants.is_empty() {
            for (i, c) in self.constants.iter().enumerate() {
                let value = numerical_constants.get(i).ok_or(ErrorKind::IndexError)?;
                const_list.push(format!("{c}:{value}"));
            }
        }
        let mut specifieds = Vec::new();
        if self.time {
            specifieds.push("_me.dynamicsymbols('t'):lambda x, t: t".to_string());
        }
        for (i, v) in self.inputs.iter() {
            if let Some(name) = self.symbol_table.get(i)
                && !self.constants.contains(name)
                && !q_add_u.contains(&name)
            {
                specifieds.push(format!("{name}:{}", v.str()?));
            }
        }
        let mut out = format!(
            "from pydy.system import System\n\
             sys = System(kane, constants = {{{}}},\n\
             specifieds={{{}}},\n\
             initial_conditions={{{}}},\n\
             times = _np.linspace(0.0, {t_final}, {t_final}/{integ_stp}))\n\n\
             y=sys.integrate()\n",
            const_list.join(", "),
            specifieds.join(", "),
            x0.join(", ")
        );
        // For outputs other than qs and us.
        let mut other_outputs = Vec::new();
        for i in self.outputs.iter().filter(|i| !q_add_u.contains(i)) {
            if i.contains('[') {
                // (i[:-3] + i[-2], i[:-3] + "[" + str(int(i[-2])-1) + "]")
                let end = i.len().checked_sub(2).ok_or(ErrorKind::IndexError)?;
                let (head, index) = (&i[..end.saturating_sub(1)], &i[end..=end]);
                let less = less_one(index)?;
                other_outputs.push((format!("{head}{index}"), format!("{head}[{less}]")));
            } else {
                other_outputs.push((i.clone(), i.clone()));
            }
        }
        for (name, _) in &other_outputs {
            out += &format!("{name}_out = []\n");
        }
        if !other_outputs.is_empty() {
            out += "for i in y:\n    q_u_dict = dict(zip(sys.coordinates+sys.speeds, i))\n";
            for (name, value) in &other_outputs {
                out += &format!(
                    "    {name}_out.append({value}.subs(q_u_dict).subs(sys.constants).evalf())\n"
                );
            }
        }
        self.write(&out);
        Ok(())
    }
}
