//! Where a name stands in a table, hashed by the compiler. A map that is made
//! at its first use costs that use up to 0.2 ms, and each process its memory.

/// Finds the place of a name among fewer than `SLOTS` names. `SLOTS` is a
/// power of two, better twice the number of names.
pub(crate) struct Places<const SLOTS: usize>([u16; SLOTS]);

impl<const SLOTS: usize> Places<SLOTS> {
    pub(crate) const EMPTY: Self = {
        assert!(SLOTS.is_power_of_two() && SLOTS <= 1 << 16);
        Places([u16::MAX; SLOTS])
    };

    /// Of two equal names the one that is added first is found.
    pub(crate) const fn add(&mut self, name: &str, place: usize) {
        assert!(place < u16::MAX as usize);
        let mut slot = Self::first_slot(name);
        while self.0[slot] != u16::MAX {
            slot = (slot + 1) % SLOTS;
        }
        self.0[slot] = place as u16;
    }

    /// The place of `name`, where `name_at` gives the name at a place.
    pub(crate) fn find(
        &self,
        name: &str,
        name_at: impl Fn(usize) -> &'static str,
    ) -> Option<usize> {
        let mut slot = Self::first_slot(name);
        loop {
            match self.0[slot] {
                u16::MAX => return None,
                place if name_at(place.into()) == name => return Some(place.into()),
                _ => slot = (slot + 1) % SLOTS,
            }
        }
    }

    /// FxHash of the words of the name; its high bits are the good ones.
    const fn first_slot(name: &str) -> usize {
        const K: u64 = 0x517c_c1b7_2722_0a95;
        let mut rest = name.as_bytes();
        let mut hash = rest.len() as u64;
        while let Some((word, more)) = rest.split_first_chunk() {
            hash = (hash.rotate_left(5) ^ u64::from_le_bytes(*word)).wrapping_mul(K);
            rest = more;
        }
        while let [byte, more @ ..] = rest {
            hash = (hash.rotate_left(5) ^ *byte as u64).wrapping_mul(K);
            rest = more;
        }
        (hash >> 40) as usize % SLOTS
    }
}

/// `places!(SLOTS; i < LEN => NAME)`: the places of the names that `NAME`
/// gives for each `i`. Of equal names the last is found, as in a map.
macro_rules! places {
    ($slots:expr; $i:ident < $len:expr => $name:expr) => {{
        let mut places = crate::places::Places::<{ $slots }>::EMPTY;
        let mut $i = $len;
        assert!($i < $slots);
        while $i > 0 {
            $i -= 1;
            places.add($name, $i);
        }
        places
    }};
}
pub(crate) use places;

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::Places;

    const NAMES: [&str; 6] = ["", "a", "b", "sympy.core", "a", "sympy.cora"];
    static PLACES: Places<8> = places!(8; i < NAMES.len() => NAMES[i]);

    pub(crate) fn finds_each_name() {
        let find = |name| PLACES.find(name, |i| NAMES[i]);
        for (name, place) in [
            ("", 0),
            ("a", 4),
            ("b", 2),
            ("sympy.core", 3),
            ("sympy.cora", 5),
        ] {
            assert_eq!(find(name), Some(place));
        }
        assert_eq!(find("sympy.corb"), None);
        assert_eq!(find("c"), None);
    }
}
