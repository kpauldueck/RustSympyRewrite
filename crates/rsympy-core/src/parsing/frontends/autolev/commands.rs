//! `exitFunctionCall`: the functions that are statements of their own.

use super::declarations::three;
use super::listener::{Listener, at, bound, count, half};
use super::tree::{N, Py};
use crate::error::ErrorKind;

impl Listener {
    /// `exitFunctionCall`
    pub(super) fn exit_function_call(&mut self, n: usize) -> Py<()> {
        if self.t.rule(self.t.parent(n))? != "stat" {
            return Ok(());
        }
        let ctx = Some(n);
        let func_name = self.t.low(self.t.child(ctx, 0)?)?;
        let val = |l: &Listener, i| l.val(ctx, i).map(str::to_string);
        let line = match func_name.as_str() {
            "expand" | "factor" | "arrange" => self.in_place(ctx, &func_name)?,
            "solve" => self.solve(ctx)?,
            // Eig(M, EigenValue, EigenVec)
            "eig" => {
                let (values, vectors) = (self.low(ctx, 1)?, self.low(ctx, 2)?);
                self.symbol_table.insert(values.clone(), values.clone());
                self.symbol_table.insert(vectors.clone(), vectors.clone());
                let m = val(self, 0)?;
                format!(
                    "{values} = _sm.Matrix([i.evalf() for i in ({m}).eigenvals().keys()])\n\
                     {vectors} = _sm.Matrix([i[2][0].evalf() for i in ({m}).eigenvects()])\
                     .reshape({m}.shape[0], {m}.shape[1])\n"
                )
            }
            "simprot" => self.simprot(ctx)?,
            "express" => {
                let to = self.low(ctx, 1)?;
                let f = if self.ty2(&to)? == "bodies" { "_f" } else { "" };
                let vector = self.vector_name(ctx, false)?;
                let expr = val(self, 0)?;
                let new = format!("({expr}).express({}{f})", self.sym2(&to)?);
                assign(vector, &expr, &new)
            }
            "angvel" => format!(
                "print({}.ang_vel_in({}))\n",
                self.sym2(&self.low(ctx, 1)?)?,
                self.sym2(&self.low(ctx, 0)?)?
            ),
            "v2pts" | "a2pts" | "v2pt" | "a1pt" => self.two_points(ctx, &func_name)?,
            "gravity" => return self.gravity(ctx),
            "explicit" => {
                let e = self.expr(ctx, 0)?;
                self.vector_expr[n] |= e.is_some_and(|e| self.vector_expr[e]);
                let expr = self.value(e)?.to_string();
                if self.explicit.is_empty() {
                    return Ok(());
                }
                let new = format!("({expr}).subs({{{}}})", self.explicit_list().join(", "));
                assign(self.vector_name(ctx, true)?, &expr, &new)
            }
            "force" | "torque" => return self.force(ctx),
            // Constrain(Dependent[qB])
            "constrain" => {
                let first = self.t.child(self.t.child(ctx, 2)?, 0)?;
                if self.t.low(first)? == "dependent" {
                    self.write("velocity_constraints = [i for i in dependent]\n");
                }
                let e = self.expr(ctx, 0)?;
                for i in 0..half(self.t.count(e)?, 2) {
                    let name = self.val(e, i)?.to_string();
                    self.dependent_variables.push(name);
                }
                return Ok(());
            }
            _ => return Ok(()), // (`Kane()` sets what is set already)
        };
        self.write(&line);
        Ok(())
    }

    /// `Expand(E, n:m)`, `Factor(E, x)`, `Arrange(y, n, x)`
    fn in_place(&self, ctx: N, name: &str) -> Py<String> {
        let e = self.expr(ctx, 0)?;
        let expr = self.value(e)?;
        let symbol = at(&self.symbol_table, &self.t.low(e)?)?;
        Ok(match (name, self.is_matrix(e, expr)) {
            ("expand", true) => format!("{symbol} = {}\n", Self::each("i.expand()", expr)),
            ("expand", false) => format!("{symbol} = {symbol}.expand()\n"),
            ("factor", true) => {
                let item = format!("_sm.factor(i,{})", self.val(ctx, 1)?);
                format!("{symbol} = {}\n", Self::each(&item, expr))
            }
            ("factor", false) => {
                format!("{expr} = _sm.factor({expr}, {})\n", self.val(ctx, 1)?)
            }
            (_, true) => format!(
                "{symbol} = _sm.Matrix([i.collect({})for i in {expr}])\
                 .reshape(({expr}).shape[0], ({expr}).shape[1])\n",
                self.val(ctx, 2)?
            ),
            (_, false) => format!("{expr}.collect({})\n", self.val(ctx, 2)?),
        })
    }

    /// `Solve(Zero, x, y)`
    fn solve(&mut self, ctx: N) -> Py<String> {
        let mut l = String::new();
        let mut l2 = Vec::new();
        for i in 1..self.t.count(ctx)? {
            let child = self.t.child(ctx, i)?;
            if let Ok(value) = self.value(child) {
                l += value;
                if i != 2 {
                    l2.push(value.to_string());
                }
            } else {
                l += self.t.text(child)?;
            }
        }
        for i in l2 {
            let solution = format!("_sm.solve{l}[{i}]");
            self.explicit.insert(i, solution);
        }
        Ok(format!("print(_sm.solve{l})\n"))
    }

    /// `Simprot(N, A, 3, qA)`
    fn simprot(&self, ctx: N) -> Py<String> {
        let frame1 = self.frame(&self.low(ctx, 0)?)?;
        let frame2 = self.frame(&self.low(ctx, 1)?)?;
        let axis = self.expr(ctx, 2)?;
        let text = self.t.text(axis)?;
        if text.is_empty() {
            return Err(ErrorKind::IndexError);
        }
        let sign = if text.starts_with('-') { "-1*" } else { "" };
        let along = |axis| Ok(format!("{sign}{}.{axis}", bound(frame1.as_ref())?));
        let e = match text {
            "1" | "-1" => along("x")?,
            "2" | "-2" => along("y")?,
            "3" | "-3" => along("z")?,
            _ => self.value(axis)?.to_string(),
        };
        let angle = self.expr(ctx, 3)?;
        let radians = self.settings.get("degrees").is_some_and(|v| v == "off");
        let value = if !radians && angle.is_some_and(|a| self.numeric_expr[a]) {
            format!("_np.deg2rad({})", self.value(angle)?)
        } else {
            self.value(angle)?.to_string()
        };
        Ok(format!(
            "{}.orient({}, 'Axis', [{value}, {e}])\n",
            bound(frame2)?,
            bound(frame1)?
        ))
    }

    /// For a first argument with two `_`, such as `P_O_Q>`: how to set it
    /// (`point_q.set_pos(point_o, `), or nothing if it is of no known kind.
    /// `Explicit` sets the velocity of the last point, `Express` that of the
    /// first.
    fn vector_name(&self, ctx: N, explicit: bool) -> Py<Option<String>> {
        let text = self.low(ctx, 0)?;
        if count(&text, '_') != 2 {
            return Ok(None);
        }
        let vec = text.replace('>', "");
        let [kind, v1, v2] = three(&vec)?;
        let (v1, v2) = (self.sym2(v1)?, self.sym2(v2)?);
        let (of, from) = if explicit || kind == "p" {
            (v2, v1)
        } else {
            (v1, v2)
        };
        Ok(match kind {
            "p" => Some(format!("{of}.set_pos({from}, ")),
            "v" => Some(format!("{of}.set_vel({from}, ")),
            "a" => Some(format!("{of}.set_acc({from}, ")),
            _ => None,
        })
    }

    /// `V2pts(N, A, O, P)`, `A2pts`, `V2pt`, `A1pt`
    fn two_points(&self, ctx: N, name: &str) -> Py<String> {
        let text = match name {
            "v2pts" => Some("v2pt_theory"),
            "a2pts" => Some("a2pt_theory"),
            "a1pt" => Some("a1pt_theory"),
            _ => None, // (SymPy has `v1pt` where it means `v2pt`)
        };
        let frame = self.frame(&self.low(ctx, 1)?)?;
        let mut points = Vec::new();
        for i in 2..4 {
            points.extend(self.point(&self.low(ctx, i)?)?);
        }
        let [first, second] = &points[..] else {
            return Err(ErrorKind::IndexError);
        };
        Ok(format!(
            "{second}.{}({first},{},{})\n",
            bound(text)?,
            self.sym2(&self.low(ctx, 0)?)?,
            bound(frame)?
        ))
    }

    /// `Gravity(g*N1>)`
    fn gravity(&mut self, ctx: N) -> Py<()> {
        // `e` stays from the body before if the name is something else now
        let mut e = None;
        for i in self.bodies.keys().cloned().collect::<Vec<_>>() {
            match self.ty2(&i)? {
                "bodies" => e = Some(format!("{}.masscenter", self.sym2(&i)?)),
                "particle" => e = Some(format!("{}.point", self.sym2(&i)?)),
                _ => {}
            }
            let e = bound(e.clone())?;
            let weight = format!("{}.mass*({})", self.sym2(&i)?, self.val(ctx, 0)?);
            // (SymPy forgets the ` + `)
            let force = self.forces.get(&e).cloned().unwrap_or_default() + &weight;
            self.write(&format!("force_{i} = {force}\n"));
            self.forces.insert(e, force);
        }
        Ok(())
    }

    /// `Force(O/Q, -k*Stretch*Uvec>)`, `Torque(A/B, ...)`
    fn force(&mut self, ctx: N) -> Py<()> {
        let e = self.expr(ctx, 0)?;
        let text = self.t.low(e)?;
        let mut parts = text.split('/');
        if let (Some(p1), Some(p2)) = (parts.next(), parts.next()) {
            let (pt1, pt2) = (self.point_or_frame(p1)?, self.point_or_frame(p2)?);
            let pt1 = bound(pt1)?;
            let value = self.val(ctx, 1)?.to_string();
            let force = match self.forces.get(&pt1) {
                Some(f) => format!("{f} + -1*({value})"),
                None => format!("-1*({value})"),
            };
            self.write(&format!("force_{p1} = {force}\n"));
            self.forces.insert(pt1, force);
            let pt2 = bound(pt2)?;
            let force = match self.forces.get(&pt2) {
                Some(f) => format!("{f}+ {value}"),
                None => value,
            };
            self.write(&format!("force_{p2} = {force}\n"));
            self.forces.insert(pt2, force);
        } else if self.t.count(e)? == 1 {
            let pt1 = bound(self.point_or_frame(&text)?)?;
            let value = self.val(ctx, 1)?;
            let force = match self.forces.get(&pt1) {
                Some(f) => format!("{f}+ -1*({value})"),
                None => format!("-1*({value})"),
            };
            self.forces.insert(pt1, force);
        }
        Ok(())
    }
}

/// The line that gives a vector its new value.
fn assign(vector: Option<String>, expr: &str, new: &str) -> String {
    match vector {
        Some(set) => format!("{set}{new})\n"),
        None => format!("{expr} = {new}\n"),
    }
}
