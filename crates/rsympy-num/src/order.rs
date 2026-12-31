//! Sorting with little code. Each call of std's sorts with a type or a
//! closure of its own puts about 8 KB into the program; rsympy has two
//! hundred such calls, nearly all of them for a handful of things. Here the
//! order is worked out on the places of the things, by one function that is in
//! the program once, and only moving them is compiled for each type.

use std::cmp::Ordering;

/// Slices that sort like std's `sort`, `sort_by` and `sort_by_key` (stable),
/// for a fraction of the code. Std's are faster for long slices of numbers.
pub trait InOrder<T> {
    fn in_order(&mut self)
    where
        T: Ord;
    fn in_order_by(&mut self, compare: impl FnMut(&T, &T) -> Ordering);
    fn in_order_by_key<K: Ord>(&mut self, key: impl FnMut(&T) -> K);
}

/// As many places as are kept without asking for memory.
const FEW: usize = 24;

impl<T> InOrder<T> for [T] {
    fn in_order(&mut self)
    where
        T: Ord,
    {
        self.in_order_by(T::cmp);
    }

    fn in_order_by(&mut self, mut compare: impl FnMut(&T, &T) -> Ordering) {
        let (mut few, mut many) = ([0; FEW], Vec::new());
        let n = self.len();
        let places = if n <= FEW {
            &mut few[..n]
        } else {
            many.resize(n, 0);
            &mut many[..]
        };
        if places_in_order(places, &mut |a, b| compare(&self[a], &self[b])) {
            return;
        }
        // Each cycle of the places, by exchanges.
        for start in 0..n {
            let mut at = start;
            loop {
                let from = std::mem::replace(&mut places[at], at);
                if from == start {
                    break;
                }
                self.swap(at, from);
                at = from;
            }
        }
    }

    fn in_order_by_key<K: Ord>(&mut self, mut key: impl FnMut(&T) -> K) {
        self.in_order_by(|a, b| key(a).cmp(&key(b)));
    }
}

/// Writes which thing belongs to each place; whether all are there already.
#[inline(never)]
fn places_in_order(
    places: &mut [usize],
    compare: &mut dyn FnMut(usize, usize) -> Ordering,
) -> bool {
    let n = places.len();
    places.iter_mut().enumerate().for_each(|(i, p)| *p = i);
    let Some(first) = (1..n).find(|&i| compare(i - 1, i).is_gt()) else {
        return true;
    };
    if n > FEW {
        places.sort_by(|&a, &b| compare(a, b));
        return false;
    }
    for i in first..n {
        // Behind all that are not greater, found by halving.
        let (mut low, mut high) = (0, i);
        while low < high {
            let middle = (low + high) / 2;
            if compare(places[middle], i).is_gt() {
                high = middle;
            } else {
                low = middle + 1;
            }
        }
        places[low..=i].rotate_right(1);
    }
    false
}

#[cfg(test)]
mod tests {
    use super::InOrder;
    use crate::PyRandom;

    #[test]
    fn like_std() {
        let mut random = PyRandom::new(&5.into());
        for n in 0..200usize {
            for values in [2.0, 10.0, 1000.0] {
                let things: Vec<(i64, usize)> = (0..n)
                    .map(|i| ((random.random() * values) as i64, i))
                    .collect();
                let (mut ours, mut stds) = (things.clone(), things);
                ours.in_order_by_key(|t| t.0);
                stds.sort_by_key(|t| t.0);
                assert_eq!(ours, stds);
                ours.in_order_by(|a, b| b.0.cmp(&a.0));
                stds.sort_by_key(|t| std::cmp::Reverse(t.0));
                assert_eq!(ours, stds);
                ours.in_order();
                stds.sort();
                assert_eq!(ours, stds);
            }
        }
    }
}
