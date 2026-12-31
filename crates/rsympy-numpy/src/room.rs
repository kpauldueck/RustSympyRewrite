//! Whether there is room for an array. An allocation that fails would end the
//! program, where numpy raises an error.

use rsympy_num::limit;

use crate::DType;
use crate::array::shape_text;

/// The number of items of an array of this shape, before a vector of them (or
/// of their places) is made.
pub fn total(shape: &[usize], t: DType) -> usize {
    let n = product(shape);
    let each = match t {
        DType::Bool => 1,
        DType::Complex(_) => 16,
        DType::Object => 32,
        _ => 8,
    };
    limit::before_items(n, each, || {
        format!(
            "Unable to allocate {} for an array with shape {} and data type {}",
            bytes_text(n as f64 * t.itemsize() as f64),
            shape_text(shape).replace(',', ", ").replace(", )", ",)"),
            t.name()
        )
    });
    n
}

/// The product of the lengths, or the largest number.
pub(crate) fn product(shape: &[usize]) -> usize {
    if shape.contains(&0) {
        return 0;
    }
    shape.iter().fold(1, |n, s| n.saturating_mul(*s))
}

/// `7.28 TiB`: three digits, as numpy's `_size_to_string`.
fn bytes_text(mut n: f64) -> String {
    let mut unit = "bytes";
    for next in ["KiB", "MiB", "GiB", "TiB", "PiB", "EiB"] {
        if n < 1023.5 {
            break;
        }
        n /= 1024.0;
        unit = next;
    }
    let text = match n {
        n if n >= 999.5 => format!("{n:.0}"),
        n if n >= 99.95 => format!("{n:.0}."),
        n if n >= 9.995 => format!("{n:.1}"),
        n => format!("{n:.2}"),
    };
    format!("{text} {unit}")
}
