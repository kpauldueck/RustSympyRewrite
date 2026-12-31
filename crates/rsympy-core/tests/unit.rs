//! The tests inside the crate (`src/unit_tests.rs`), which are there in debug
//! builds. A program without the other tests, as some of those install the solvers
//! for all threads.
#![cfg(debug_assertions)]

/// Each in a thread of its own, as tests are.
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
