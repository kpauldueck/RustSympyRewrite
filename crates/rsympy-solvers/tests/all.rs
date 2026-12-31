//! The differential tests, one program for all of them, like those of
//! `rsympy-core`. Run one with
//! `cargo test -p rsympy-solvers --test all diff_pde::`.

#[path = "../../rsympy-core/tests/common/mod.rs"]
mod common;
#[path = "../../rsympy-core/tests/common/python.rs"]
mod python;

mod diff_code_lines;
mod diff_continued;
mod diff_dioph;
mod diff_ode_more;
mod diff_ode_single;
mod diff_pde;
mod diff_solve;
mod diff_solve_more;
mod diff_solvers_misc;
mod diff_solveset;
mod diff_systems;

#[test]
fn every_file_is_here() {
    let here = include_str!("all.rs");
    let folder = concat!(env!("CARGO_MANIFEST_DIR"), "/tests");
    for file in std::fs::read_dir(folder).expect("the folder of the tests") {
        let name = file.expect("a file").file_name();
        let name = name.to_str().expect("a name");
        if let Some(module) = name.strip_suffix(".rs").filter(|m| *m != "all") {
            let line = format!("\nmod {module};\n");
            assert!(here.contains(&line), "tests/all.rs lacks `mod {module};`");
        }
    }
}
