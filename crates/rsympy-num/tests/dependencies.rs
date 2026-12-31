//! Every crate of others that the workspace uses is in docs/DEPENDENCIES.md,
//! with its version and licence, so that none comes in unnoticed. Needs no
//! network.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

use serde_json::Value as Json;

/// What a crate may be under. `AND` needs both sides, `OR` one.
const LICENCES: [&str; 9] = [
    "0BSD",
    "Apache-2.0",
    "BSD-2-Clause",
    "BSD-3-Clause",
    "ISC",
    "MIT",
    "Unicode-3.0",
    "Unlicense",
    "Zlib",
];

fn permissive(licence: &str) -> bool {
    // (no crate nests `OR` in anything but one pair of brackets)
    if let Some((left, right)) = licence.rsplit_once(") AND ") {
        return permissive(left.trim_start_matches('(')) && permissive(right);
    }
    licence
        .split(" OR ")
        .any(|one| one.split(" AND ").all(|l| LICENCES.contains(&l)))
}

/// Name and version to licence and use.
type Table = BTreeMap<(String, String), (String, String)>;

fn run(program: &str, args: &[&str]) -> String {
    let out = Command::new(program)
        .args(args)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .unwrap_or_else(|e| panic!("{program}: {e}"));
    assert!(
        out.status.success(),
        "{program} {args:?} failed (`cargo fetch --locked` gets what is missing):\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).expect("UTF-8")
}

fn text(json: &Json) -> String {
    json.as_str().unwrap_or_default().to_string()
}

/// What Cargo knows: `library` for what a program with rsympy contains,
/// `tests` for what only our tests and examples do.
fn built() -> Table {
    let version = run("rustc", &["-vV"]);
    let host = version
        .lines()
        .find_map(|l| l.strip_prefix("host: "))
        .expect("a host");
    let cargo = env!("CARGO");
    let options = ["--format-version=1", "--offline", "--locked"];
    let args = [&["metadata", "--filter-platform", host], &options[..]].concat();
    let data: Json = serde_json::from_str(&run(cargo, &args)).expect("JSON");
    let list = |json: &Json| json.as_array().cloned().unwrap_or_default();
    let packages = list(&data["packages"]);
    let nodes: BTreeMap<String, Json> = list(&data["resolve"]["nodes"])
        .into_iter()
        .map(|n| (text(&n["id"]), n))
        .collect();
    let top = packages.iter().find(|p| p["name"] == "rsympy");
    let mut open = vec![text(&top.expect("rsympy")["id"])];
    let mut library = BTreeSet::new();
    while let Some(id) = open.pop() {
        if library.insert(id.clone()) {
            for dep in list(&nodes[&id]["deps"]) {
                if list(&dep["dep_kinds"]).iter().any(|k| k["kind"] != "dev") {
                    open.push(text(&dep["pkg"]));
                }
            }
        }
    }
    packages
        .iter()
        .filter(|p| !p["source"].is_null())
        .map(|p| {
            let used = if library.contains(&text(&p["id"])) {
                "library"
            } else {
                "tests"
            };
            // (a crate may still use `/` for `OR`)
            let licence = text(&p["license"]).replace(" / ", "/").replace('/', " OR ");
            let key = (text(&p["name"]), text(&p["version"]));
            (key, (licence, used.to_string()))
        })
        .collect()
}

/// The crates of others in Cargo.lock, on any system.
fn locked(root: &Path) -> BTreeSet<(String, String)> {
    let lock = std::fs::read_to_string(root.join("Cargo.lock")).expect("Cargo.lock");
    let mut out = BTreeSet::new();
    for package in lock.split("[[package]]").skip(1) {
        let field = |name: &str| {
            let start = format!("{name} = \"");
            let line = package.lines().find_map(|l| l.strip_prefix(&start));
            line.map(|l| l.trim_end_matches('"').to_string())
        };
        let Some(source) = field("source") else {
            continue;
        };
        let name = field("name").expect("a name");
        assert_eq!(
            source, "registry+https://github.com/rust-lang/crates.io-index",
            "{name} does not come from crates.io"
        );
        assert!(field("checksum").is_some(), "{name} has no checksum");
        out.insert((name, field("version").expect("a version")));
    }
    out
}

/// The rows ``| `name` | version | licence | use | ...``.
fn documented(root: &Path) -> Table {
    let page = std::fs::read_to_string(root.join("docs/DEPENDENCIES.md")).expect("the page");
    page.lines()
        .filter_map(|l| {
            let cells: Vec<&str> = l.strip_prefix("| `")?.split('|').map(str::trim).collect();
            let [name, version, licence, used, ..] = cells[..] else {
                return None;
            };
            let key = (name.trim_end_matches('`').to_string(), version.to_string());
            Some((key, (licence.to_string(), used.to_string())))
        })
        .collect()
}

#[test]
fn every_crate_is_documented() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let (table, built) = (documented(&root), built());
    let mut wrong = Vec::new();
    let locked = locked(&root);
    for key in &locked {
        let (name, version) = key;
        // (what is for other systems only is in the lock file, but not built)
        let known = built.get(key).cloned();
        match (table.get(key), known) {
            (None, known) => wrong.push(format!("{name} {version} is not in the table: {known:?}")),
            (Some((_, used)), None) if used == "never built" => {}
            (Some(row), None) => {
                wrong.push(format!("{name} {version} is not built, but has {row:?}"))
            }
            (Some(row), Some(known)) if *row != known => {
                wrong.push(format!(
                    "{name} {version} is {known:?}, the table says {row:?}"
                ));
            }
            _ => {}
        }
    }
    for (key, (licence, _)) in &table {
        if !locked.contains(key) {
            wrong.push(format!("{} {} is not used any more", key.0, key.1));
        }
        if !permissive(licence) {
            wrong.push(format!("{} is under {licence:?}", key.0));
        }
    }
    assert!(
        wrong.is_empty(),
        "docs/DEPENDENCIES.md, which says what to look at before adding a crate:\n{}",
        wrong.join("\n")
    );
}

/// The names that begin a line of `licenses/CRATES`, before a wide gap.
fn noticed(root: &Path) -> BTreeSet<String> {
    let page = std::fs::read_to_string(root.join("licenses/CRATES")).expect("the notices");
    let (list, _) = page
        .split_once("\nAll of them")
        .expect("the licence's text");
    list.lines()
        .filter_map(|l| l.split_once("  "))
        .flat_map(|(names, _)| names.split(", "))
        .filter(|n| !n.is_empty())
        .map(str::to_string)
        .collect()
}

#[test]
fn every_crate_of_the_library_has_its_notice() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let library: BTreeSet<String> = documented(&root)
        .into_iter()
        .filter(|(_, (_, used))| used == "library")
        .map(|((name, _), _)| name)
        .collect();
    assert_eq!(
        library,
        noticed(&root),
        "left: the library's crates in docs/DEPENDENCIES.md, right: licenses/CRATES"
    );
}

#[test]
fn licences_that_are_not_permissive() {
    for good in [
        "MIT OR Apache-2.0",
        "(MIT OR Apache-2.0) AND Unicode-3.0",
        "MIT OR LGPL-3.0-only",
    ] {
        assert!(permissive(good), "{good}");
    }
    for bad in [
        "",
        "GPL-3.0-only",
        "MIT AND LGPL-3.0-only",
        "MPL-2.0",
        "(MIT OR Apache-2.0) AND GPL-2.0-only",
    ] {
        assert!(!permissive(bad), "{bad}");
    }
}
