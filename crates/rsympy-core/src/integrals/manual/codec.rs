//! Rules in the text form of `oracle/suite/codec.py`:
//!
//! ```text
//! New_(1, 'sympy.integrals.manualintegrate.SinRule', None,
//!      {'integrand': sin(Symbol('x')), 'variable': Symbol('x')})
//! ```
//!
//! where 1 is the object's number, and `Ref_(1)` the same object again.

use std::collections::HashMap;
use std::fmt::Write;
use std::rc::Rc;

use crate::error::not_ported;
use crate::testing;

use super::rule::{Field, Rule, RuleClass, RuleRef};

/// The module the rule classes are in.
pub const MODULE: &str = "sympy.integrals.manualintegrate";

/// The text of `rule`.
pub fn encode(rule: &RuleRef) -> String {
    let mut out = String::new();
    write_rule(&mut out, rule, &mut HashMap::new());
    out
}

fn write_rule(out: &mut String, rule: &RuleRef, numbers: &mut HashMap<*const Rule, usize>) {
    if let Some(n) = numbers.get(&Rc::as_ptr(rule)) {
        let _ = write!(out, "Ref_({n})");
        return;
    }
    let n = numbers.len() + 1;
    numbers.insert(Rc::as_ptr(rule), n);
    let name = rule.class.name();
    let _ = write!(out, "New_({n}, '{MODULE}.{name}', None, {{");
    let names = ["integrand", "variable"];
    let names = names.iter().chain(rule.class.fields());
    let fields = [&rule.integrand, &rule.variable];
    let fields = fields.into_iter().chain(&rule.fields);
    for (i, (name, field)) in names.zip(fields).enumerate() {
        let _ = write!(out, "{}'{name}': ", if i > 0 { ", " } else { "" });
        write_field(out, field, numbers);
    }
    out.push_str("})");
}

fn write_field(out: &mut String, field: &Field, numbers: &mut HashMap<*const Rule, usize>) {
    /// `[a, b]`.
    fn list<T>(out: &mut String, items: &[T], mut write: impl FnMut(&mut String, &T)) {
        out.push('[');
        for (i, item) in items.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            write(out, item);
        }
        out.push(']');
    }
    match field {
        Field::None => out.push_str("None"),
        Field::Int(i) => {
            let _ = write!(out, "{i}");
        }
        Field::Bool(b) => out.push_str(if *b { "True" } else { "False" }),
        Field::Expr(e) => out.push_str(&testing::encode(e)),
        Field::Exprs(v) => list(out, v, |out, e| out.push_str(&testing::encode(e))),
        Field::Rule(r) => write_rule(out, r, numbers),
        Field::Rules(v) => list(out, v, |out, r| write_rule(out, r, numbers)),
        Field::Cases(v) => list(out, v, |out, (r, cond)| {
            out.push('(');
            write_rule(out, r, numbers);
            out.push_str(", ");
            write_field(out, cond, numbers);
            out.push_str(", )");
        }),
    }
}

/// The rule whose text is `text`.
pub fn decode(text: &str) -> RuleRef {
    match read(text, &mut HashMap::new()) {
        Field::Rule(r) => r,
        _ => not_ported(format!("the text of a rule: {text}")),
    }
}

/// The items of `a, b, c` outside brackets and quotes.
fn split(text: &str) -> Vec<&str> {
    let bytes = text.as_bytes();
    let (mut depth, mut quote, mut start) = (0usize, None, 0);
    let mut items = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let c = bytes[i];
        match (quote, c) {
            (Some(_), b'\\') => i += 1,
            (Some(q), _) if c == q => quote = None,
            (Some(_), _) => {}
            (None, b'\'' | b'"') => quote = Some(c),
            (None, b'(' | b'[' | b'{') => depth += 1,
            (None, b')' | b']' | b'}') => depth = depth.saturating_sub(1),
            (None, b',') if depth == 0 => {
                items.push(&text[start..i]);
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    items.push(&text[start..]);
    items
        .into_iter()
        .map(str::trim)
        .filter(|t| !t.is_empty())
        .collect()
}

fn inside<'a>(text: &'a str, open: &str, close: &str) -> Option<&'a str> {
    text.strip_prefix(open)?.strip_suffix(close)
}

fn read(text: &str, objects: &mut HashMap<String, RuleRef>) -> Field {
    let bad = || -> ! { not_ported(format!("a rule with the value {text}")) };
    match text {
        "None" => return Field::None,
        "True" => return Field::Bool(true),
        "False" => return Field::Bool(false),
        _ => {}
    }
    if let Ok(i) = text.parse() {
        return Field::Int(i);
    }
    if let Some(n) = inside(text, "Ref_(", ")") {
        return Field::Rule(objects.get(n).unwrap_or_else(|| bad()).clone());
    }
    if let Some(items) = inside(text, "[", "]") {
        let items = split(items);
        if items.first().is_some_and(|t| t.starts_with('(')) {
            let case = |t: &&str| {
                let pair = split(inside(t, "(", ")").unwrap_or_else(|| bad()));
                let [rule, cond] = pair.as_slice() else { bad() };
                match read(rule, objects) {
                    Field::Rule(r) => (r, read(cond, objects)),
                    _ => bad(),
                }
            };
            return Field::Cases(items.iter().map(case).collect());
        }
        if items.first().is_some_and(|t| t.starts_with("New_(")) {
            let rule = |t: &&str| match read(t, objects) {
                Field::Rule(r) => r,
                _ => bad(),
            };
            return Field::Rules(items.iter().map(rule).collect());
        }
        return Field::Exprs(items.iter().map(|t| testing::parse(t)).collect());
    }
    let Some(parts) = inside(text, "New_(", ")") else {
        return Field::Expr(testing::parse(text));
    };
    let parts = split(parts);
    let [number, class, "None", attributes] = parts.as_slice() else {
        bad()
    };
    let class = inside(class, "'", "'")
        .and_then(|c| c.strip_prefix(MODULE)?.strip_prefix('.'))
        .and_then(RuleClass::by_name)
        .unwrap_or_else(|| bad());
    let mut fields = split(inside(attributes, "{", "}").unwrap_or_else(|| bad()))
        .into_iter()
        .zip(["integrand", "variable"].iter().chain(class.fields()))
        .map(|(t, name)| {
            let value = inside(t, "'", "")
                .and_then(|t| t.strip_prefix(name)?.strip_prefix("': "))
                .unwrap_or_else(|| bad());
            read(value, objects)
        })
        .collect::<Vec<Field>>()
        .into_iter();
    let (Some(integrand), Some(variable)) = (fields.next(), fields.next()) else {
        bad()
    };
    let fields: Vec<Field> = fields.collect();
    if fields.len() != class.fields().len() {
        bad();
    }
    let rule = Rule::new(class, integrand, variable, fields);
    objects.insert((*number).to_string(), rule.clone());
    Field::Rule(rule)
}
