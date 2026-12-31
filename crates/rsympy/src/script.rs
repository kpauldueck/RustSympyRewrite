//! Python programs that use SymPy.

use rsympy_core::parsing::Obj;
use rsympy_core::parsing::pyrun::Session;

use crate::error::Result;
use crate::value::Value;
use crate::worker::run;

/// Runs a Python program and gives what `wanted`, an expression in its names,
/// is at the end: for work with objects that have no counterpart here, such as
/// the reference frames and bodies of `sympy.physics.mechanics`, and for
/// programs that exist already. No Python is needed for it.
///
/// The program imports what it uses, from SymPy and from the parts of Python's
/// library, NumPy and SciPy that SymPy itself uses. The names `x`, `t`, ... of
/// its answer are those that [`symbol`](crate::symbol) makes. What the program
/// prints is lost.
///
/// It is meant for programs of your own. One of a stranger reaches no files,
/// but it can calculate for ever: see [`set_time_limit`](crate::set_time_limit).
///
/// ```
/// use rsympy::{python, symbol};
///
/// let program = "
/// from sympy import symbols, simplify
/// from sympy.physics.mechanics import *
/// q = dynamicsymbols('q')
/// m, g, l = symbols('m g l')
/// N = ReferenceFrame('N')
/// A = N.orientnew('A', 'Axis', [q, N.z])
/// O = Point('O')
/// O.set_vel(N, 0)
/// P = O.locatenew('P', l*A.x)
/// P.v2pt_theory(O, N, A)
/// bob = Particle('bob', P, m)
/// bob.potential_energy = -m*g*P.pos_from(O).dot(N.x)
/// method = LagrangesMethod(Lagrangian(N, bob), [q])
/// method.form_lagranges_equations()
/// ";
/// let forces = python(program, "simplify(method.rhs())")?.into_matrix()?;
/// assert_eq!(forces.get(1, 0).unwrap().to_string(), "-g*sin(q(t))/l");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn python(program: &str, wanted: &str) -> Result<Value> {
    let (program, wanted) = (program.to_string(), wanted.to_string());
    run(move || {
        let off = Packages::on();
        let mut session = Session::default();
        session.run(&program)?;
        let (value, _) = session.run(&wanted)?;
        let value = Value::from_obj(&value.unwrap_or(Obj::None));
        drop(session);
        drop(off);
        Ok(value)
    })
}

/// NumPy and SciPy can be imported while this is there.
struct Packages;

impl Packages {
    fn on() -> Packages {
        rsympy_core::parsing::scipy::install(true);
        Packages
    }
}

impl Drop for Packages {
    fn drop(&mut self) {
        rsympy_core::parsing::scipy::install(false);
        rsympy_core::parsing::numpy::install(false);
    }
}
