//! `sympy.crypto.crypto`: classical ciphers ([`text`]), public-key
//! systems ([`public_key`]) and shift registers ([`lfsr`]).
//!
//! `NonInvertibleCipherWarning` is not given: rsympy has no warnings.

pub mod lfsr;
pub mod public_key;
pub mod text;
