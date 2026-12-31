//! The clock behind time limits.
//!
//! It is that of the standard library, except for `wasm32-unknown-unknown`,
//! which is what a browser runs: Rust has no clock there. The application can
//! give one with [`set_clock`]; until then the time stands still, so that no
//! limit is ever reached.

#[cfg(not(all(target_family = "wasm", target_os = "unknown")))]
pub use std::time::Instant;

#[cfg(all(target_family = "wasm", target_os = "unknown"))]
pub use given::{Instant, set_clock};

/// The seconds since 1970; 0 where only differences of time are known.
#[cfg(not(all(target_family = "wasm", target_os = "unknown")))]
pub fn unix_time() -> f64 {
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH);
    now.map_or(0., |d| d.as_secs_f64())
}

/// The seconds since 1970; 0 where only differences of time are known.
#[cfg(all(target_family = "wasm", target_os = "unknown"))]
pub fn unix_time() -> f64 {
    0.
}

/// (compiled for the tests as well, so that they see it)
#[cfg(any(test, all(target_family = "wasm", target_os = "unknown")))]
#[cfg_attr(test, allow(dead_code))]
mod given {
    use std::sync::OnceLock;
    use std::time::Duration;

    static CLOCK: OnceLock<fn() -> Duration> = OnceLock::new();

    /// From now on, `clock` tells the time since some fixed moment, for
    /// example from `performance.now()`. The first one given stays.
    pub fn set_clock(clock: fn() -> Duration) {
        let _ = CLOCK.set(clock);
    }

    /// As much of [`std::time::Instant`] as is needed here.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct Instant(Duration);

    impl Instant {
        pub fn now() -> Instant {
            Instant(CLOCK.get().map_or(Duration::ZERO, |clock| clock()))
        }

        pub fn checked_add(self, d: Duration) -> Option<Instant> {
            self.0.checked_add(d).map(Instant)
        }

        pub fn saturating_duration_since(self, earlier: Instant) -> Duration {
            self.0.saturating_sub(earlier.0)
        }

        pub fn elapsed(self) -> Duration {
            Instant::now().saturating_duration_since(self)
        }
    }
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use super::given::{Instant, set_clock};

    #[test]
    fn a_clock_from_outside() {
        let first = Instant::now();
        assert_eq!(first.elapsed(), Duration::ZERO);
        set_clock(|| Duration::from_secs(3));
        assert_eq!(first.elapsed(), Duration::from_secs(3));
        let limit = first.checked_add(Duration::from_secs(5)).unwrap();
        assert!(Instant::now() < limit);
        let left = limit.saturating_duration_since(Instant::now());
        assert_eq!(left, Duration::from_secs(2));
    }
}
