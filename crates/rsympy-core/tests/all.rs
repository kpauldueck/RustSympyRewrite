//! The differential tests, one program for all of them: as programs of their own
//! they were 110 times the whole library, 90 MB each. Run one with
//! `cargo test -p rsympy-core --test all diff_trig::`.
//!
//! A new file in this folder needs a line here; `every_file_is_here` tells.

mod common;
#[path = "common/elementary.rs"]
mod elementary;
#[path = "common/matrices.rs"]
mod matrices;
#[path = "common/programs.rs"]
mod programs;
#[path = "common/python.rs"]
mod python;
#[path = "common/route.rs"]
mod route;

mod diff_agca;
mod diff_antlr;
mod diff_approx;
mod diff_args;
mod diff_arith;
mod diff_arith_facts;
mod diff_array;
mod diff_arrayexpr;
mod diff_assumptions;
mod diff_autolev;
mod diff_calculus;
mod diff_categories;
mod diff_ccode;
mod diff_codegen;
mod diff_codeprinters;
mod diff_comb;
mod diff_combi;
mod diff_compare;
mod diff_concrete;
mod diff_cse;
mod diff_deriv;
mod diff_diffgeom;
mod diff_discrete;
mod diff_dommat;
mod diff_eigen;
mod diff_elementary;
mod diff_evalf;
mod diff_evaluator;
mod diff_exprtools;
mod diff_factors;
mod diff_frames;
mod diff_fu;
mod diff_function;
mod diff_gamma;
mod diff_gammasimp;
mod diff_gaps;
mod diff_geometry;
mod diff_geometry_b;
mod diff_holonomic;
mod diff_hooks;
mod diff_hyper;
mod diff_hyperexpand;
mod diff_indexed;
mod diff_integrals;
mod diff_inttransforms;
mod diff_iterables;
mod diff_lambdify;
mod diff_lark;
mod diff_latex;
mod diff_latex_special;
mod diff_liealgebras;
mod diff_limits;
mod diff_manual;
mod diff_match;
mod diff_mathematica;
mod diff_mathml;
mod diff_matrices;
mod diff_mats;
mod diff_matsimp;
mod diff_mechanics;
mod diff_meijerint;
mod diff_numberfields;
mod diff_numbers;
mod diff_numeric;
mod diff_parser;
mod diff_physics;
mod diff_physprint;
mod diff_physvec;
mod diff_piece;
mod diff_plotting;
mod diff_polydocs;
mod diff_polyext;
mod diff_polyrest;
mod diff_polyrings;
mod diff_polys;
mod diff_powrad;
mod diff_pretty;
mod diff_printers;
mod diff_printing;
mod diff_printing2;
mod diff_pyobj;
mod diff_pyrun;
mod diff_quaternion;
mod diff_rational;
mod diff_rde;
mod diff_regions;
mod diff_relational;
mod diff_risch;
mod diff_sat;
mod diff_sequences;
mod diff_series;
mod diff_sets;
mod diff_simp;
mod diff_special;
mod diff_specseries;
mod diff_stats;
mod diff_stats_c;
mod diff_stats_dist;
mod diff_strategies;
mod diff_student;
mod diff_subs;
mod diff_symprob;
mod diff_tensor;
mod diff_tensorarr;
mod diff_tensorcan;
mod diff_transforms;
mod diff_trig;
mod diff_trigsimp;
mod diff_util;
mod diff_utilcodegen;
mod diff_vecfields;
mod diff_vector;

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

/// The tests inside the crate (`src/unit_tests.rs`), each in a thread of its own as
/// tests are.
#[cfg(debug_assertions)]
#[test]
fn unit_tests() {
    let mut failed = Vec::new();
    for (name, test) in rsympy_core::unit_tests::ALL {
        if std::thread::spawn(test).join().is_err() {
            failed.push(name);
        }
    }
    assert!(failed.is_empty(), "failed: {failed:?}");
}

#[cfg(debug_assertions)]
#[test]
fn every_unit_test_is_run() {
    fn look(folder: &std::path::Path, found: &mut Vec<String>, named: &mut usize) {
        for entry in std::fs::read_dir(folder).expect("a folder of the crate") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                look(&path, found, named);
            } else if path.extension().is_some_and(|e| e == "rs")
                && !path.ends_with("unit_tests.rs")
            {
                let text = std::fs::read_to_string(&path).expect("a source file");
                if text.lines().any(|l| l.trim() == "#[test]") {
                    found.push(path.display().to_string());
                }
                if let Some((_, tests)) = text.split_once("\npub(crate) mod tests {\n") {
                    *named += tests.matches("\n    pub(crate) fn ").count();
                    *named += usize::from(tests.starts_with("    pub(crate) fn "));
                }
            }
        }
    }
    let (mut found, mut named) = (Vec::new(), 0);
    let src = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    look(&src, &mut found, &mut named);
    assert!(
        found.is_empty(),
        "`#[test]` does not run in {found:?}: see src/unit_tests.rs"
    );
    assert_eq!(
        named,
        rsympy_core::unit_tests::ALL.len(),
        "src/unit_tests.rs lacks one"
    );
}
