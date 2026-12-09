#![doc = include_str!("../README.md")]

use std::fmt::{Binary, Debug, Display, LowerHex, Octal, UpperHex};

use ndext::{
    convert::NdxFrom,
    iter::IteratorExt,
    ops::{Def, Mut, Ref, Relaxed, Saturating, Strict, Unbounded, Wrapping},
};
use thiserror::Error;
use zerocopy::{FromBytes, Immutable, IntoBytes, transmute_mut, transmute_ref};

use crate::{codec::*, word::*};

macro_rules! aligned_impl {
    ($aligned:ident [$($primitive:ty),+ $(,)?]) => {
        $(aligned_impl!($aligned, $primitive);)+
    };
    ($aligned:ident, $primitive:ty $(,)?) => {
        impl ArrayInit for $aligned<$primitive> {
            type Array = $aligned<[$primitive; <Self as ArrayInit>::LEN]>;

            const LEN: usize = std::mem::align_of::<$aligned<()>>().div_ceil(std::mem::size_of::<$primitive>());

            #[inline]
            fn array() -> Self::Array {
                $aligned::from([0; <Self as ArrayInit>::LEN])
            }
        }

        impl<const L: usize> $aligned<[$primitive; L]> {
            #![allow(clippy::len_without_is_empty)]

            /// Aligned array length.
            #[inline]
            pub fn len(&self) -> usize {
                self.0.len()
            }
        }
    };
}

macro_rules! word_def {
    (($single:ty, $double:ty), { $($tokens:tt)* }) => {
        /// Single CPU-word unsigned primitive.
        ///
        /// # Examples
        ///
        /// ```rust
        /// # use std::mem::size_of;
        /// # use ndarch::word::*;
        /// assert_eq!(size_of::<Single>(), size_of::<usize>() * 1);
        /// ```
        ///
        /// For more info, see [module-level](crate::word) and [crate-level](crate) documentation.
        pub type Single = $single;

        /// Double CPU-word unsigned primitive.
        ///
        /// # Examples
        ///
        /// ```rust
        /// # use std::mem::size_of;
        /// # use ndarch::word::*;
        /// assert_eq!(size_of::<Double>(), size_of::<usize>() * 2);
        /// ```
        ///
        /// For more info, see [module-level](crate::word) and [crate-level](crate) documentation.
        pub type Double = $double;

        $($tokens)*
    };
}

macro_rules! word_impl {
    ([$($primitive:ty: ($single:ty, $double:ty)),+ $(,)?]) => {
        $(word_impl!($primitive: ($single, $double));)+
    };
    ($primitive:ty: ($single:ty, $double:ty) $(,)?) => {
        impl Word for $primitive {
            type Single = $single;
            type Double = $double;

            const BITS: usize = Self::BITS as usize;
            const BYTES: usize = Self::BITS as usize / 8;
            const ZERO: Self = 0;
            const ONE: Self = 1;
            const MIN: Self = Self::MIN;
            const MAX: Self = Self::MAX;

            #[inline]
            fn from_usize(value: usize) -> Self {
                value as Self
            }

            #[inline]
            fn from_single(value: Single) -> Self {
                value as Self
            }

            #[inline]
            fn from_double(value: Double) -> Self {
                value as Self
            }

            #[inline]
            fn from_single_rel(value: Self::Single) -> Self {
                value as Self
            }

            #[inline]
            fn from_double_rel(value: Self::Double) -> Self {
                value as Self
            }

            #[inline]
            fn as_usize(self) -> usize {
                self as usize
            }

            #[inline]
            fn as_single(self) -> Single {
                self as Single
            }

            #[inline]
            fn as_double(self) -> Double {
                self as Double
            }

            #[inline]
            fn as_single_rel(self) -> Self::Single {
                self as Self::Single
            }

            #[inline]
            fn as_double_rel(self) -> Self::Double {
                self as Self::Double
            }

            #[inline]
            fn order(self) -> usize {
                self.ilog2() as usize
            }

            #[inline]
            fn is_pow2(self) -> bool {
                (self & (self - 1) == 0) && self != 0
            }
        }
    };
}

macro_rules! as_word_ref_impl {
    ([$($primitive:ty),+ $(,)?]) => {
        $(as_word_ref_impl!($primitive);)+
    };
    ($primitive:ty $(,)?) => {
        impl AsWordRef for $primitive {
            #[inline]
            fn as_word_ref(&self) -> &Self::Wx {
                transmute_ref!(self)
            }
        }
    };
}

macro_rules! as_word_mut_impl {
    ([$($primitive:ty),+ $(,)?]) => {
        $(as_word_mut_impl!($primitive);)+
    };
    ($primitive:ty $(,)?) => {
        impl AsWordMut for $primitive {
            #[inline]
            fn as_word_mut(&mut self) -> &mut Self::Wx {
                transmute_mut!(self)
            }
        }
    };
}

macro_rules! as_word_ext_impl {
    ([$($primitive:ty),+ $(,)?]) => {
        $(as_word_ext_impl!($primitive);)+
    };
    ($primitive:ty $(,)?) => {
        impl AsWord for $primitive {
            #[inline]
            fn as_word(&self) -> Self::Wx {
                *self as Self::Wx
            }
        }

        impl AsWordExt for $primitive {
            #[inline]
            fn as_word_ext(&self) -> Self::Wx {
                match self >= &0 {
                    false => Self::Wx::MAX,
                    true => 0,
                }
            }
        }
    };
}

macro_rules! as_words_impl {
    ([$($primitive:ty),+] $(,)?) => {
        $(as_words_impl!($primitive);)+
    };
    ($primitive:ty $(,)?) => {
        impl AsWordsRef for $primitive {
            #[inline]
            fn as_words_ref<W: Word>(&self) -> &[W] where Self::Wx: From<W> {
                transmute_ref!(self)
            }
        }

        impl AsWordsMut for $primitive {
            #[inline]
            fn as_words_mut<W: Word>(&mut self) -> &mut [W] where Self::Wx: From<W> {
                transmute_mut!(self)
            }
        }

        impl AsArrayDynRef for $primitive {
            #[inline]
            fn as_array_dyn_ref<W: Word, const L: usize>(&self) -> &[W; L] where Self::Wx: From<W> {
                transmute_ref!(self)
            }
        }

        impl AsArrayDynMut for $primitive {
            #[inline]
            fn as_array_dyn_mut<W: Word, const L: usize>(&mut self) -> &mut [W; L] where Self::Wx: From<W> {
                transmute_mut!(self)
            }
        }

        impl AsWordsRef for [$primitive] {
            #[inline]
            fn as_words_ref<W: Word>(&self) -> &[W] where Self::Wx: From<W> {
                transmute_ref!(self)
            }
        }

        impl AsWordsMut for [$primitive] {
            #[inline]
            fn as_words_mut<W: Word>(&mut self) -> &mut [W] where Self::Wx: From<W> {
                transmute_mut!(self)
            }
        }

        impl<const L: usize> AsWordsRef for [$primitive; L] {
            #[inline]
            fn as_words_ref<W: Word>(&self) -> &[W] where Self::Wx: From<W> {
                transmute_ref!(self)
            }
        }

        impl<const L: usize> AsWordsMut for [$primitive; L] {
            #[inline]
            fn as_words_mut<W: Word>(&mut self) -> &mut [W] where Self::Wx: From<W> {
                transmute_mut!(self)
            }
        }

        impl<const L: usize> AsArrayDynRef for [$primitive; L] {
            #[inline]
            fn as_array_dyn_ref<W: Word, const N: usize>(&self) -> &[W; N] where Self::Wx: From<W> {
                transmute_ref!(self)
            }
        }

        impl<const L: usize> AsArrayDynMut for [$primitive; L] {
            #[inline]
            fn as_array_dyn_mut<W: Word, const N: usize>(&mut self) -> &mut [W; N] where Self::Wx: From<W> {
                transmute_mut!(self)
            }
        }

        impl Rand for $primitive {}

        impl Encode for $primitive {}
        impl Decode for $primitive {}

        impl Encode for [$primitive] {}
        impl Decode for [$primitive] {}

        impl<const L: usize> Encode for [$primitive; L] {}
        impl<const L: usize> Decode for [$primitive; L] {}
    };
}

macro_rules! as_array_ref_impl {
    ($self:ty: [$ty:ty; $len:expr]) => {
        impl AsArrayRef<$ty, $len> for $self {
            #[inline]
            fn as_array_ref(&self) -> &[$ty; $len] {
                transmute_ref!(self)
            }
        }
    };
    ($self:ty: $ty:ty) => {
        impl<const L: usize> AsArrayRef<$ty, L> for [$self; L] {
            #[inline]
            fn as_array_ref(&self) -> &[$ty; L] {
                transmute_ref!(self)
            }
        }
    };
}

macro_rules! as_array_mut_impl {
    ($self:ty: [$ty:ty; $len:expr]) => {
        impl AsArrayMut<$ty, $len> for $self {
            #[inline]
            fn as_array_mut(&mut self) -> &mut [$ty; $len] {
                transmute_mut!(self)
            }
        }
    };
    ($self:ty: $ty:ty) => {
        impl<const L: usize> AsArrayMut<$ty, L> for [$self; L] {
            #[inline]
            fn as_array_mut(&mut self) -> &mut [$ty; L] {
                transmute_mut!(self)
            }
        }
    };
}

pub mod word {
    //! # Word
    //!
    //! **CPU-word related definitions**
    //!
    //! For more info, see [crate-level](crate) documentation.

    use std::ops::*;

    use ndext::ops::{NdOps, NdOpsAssign, NdOpsAssignRelaxed, NdOpsRelaxed, Relaxed};

    use super::*;

    #[rustfmt::skip]
    #[cfg(all(target_pointer_width = "64", not(feature = "single-byte")))]
    word_def!((u64, u128), {
        word_impl!([
             u8: ( u8,  u16),
            u16: (u16,  u32),
            u32: (u32,  u64),
            u64: (u64, u128),
        ]);

        as_word_ref_impl!([u8, u16, u32, u64, usize]);
        as_word_ref_impl!([i8, i16, i32, i64, isize]);
        as_word_mut_impl!([u8, u16, u32, u64, usize]);
        as_word_mut_impl!([i8, i16, i32, i64, isize]);
        as_word_ext_impl!([u8, u16, u32, u64, usize]);
        as_word_ext_impl!([i8, i16, i32, i64, isize]);

        impl AsWords for    u8 { type Wx =  u8; }
        impl AsWords for   u16 { type Wx = u16; }
        impl AsWords for   u32 { type Wx = u32; }
        impl AsWords for   u64 { type Wx = u64; }
        impl AsWords for  u128 { type Wx = u64; }
        impl AsWords for usize { type Wx = u64; }

        impl AsWords for    i8 { type Wx =  u8; }
        impl AsWords for   i16 { type Wx = u16; }
        impl AsWords for   i32 { type Wx = u32; }
        impl AsWords for   i64 { type Wx = u64; }
        impl AsWords for  i128 { type Wx = u64; }
        impl AsWords for isize { type Wx = u64; }

        impl AsWordsLen for    u8 { const LEN: usize = 1; }
        impl AsWordsLen for   u16 { const LEN: usize = 1; }
        impl AsWordsLen for   u32 { const LEN: usize = 1; }
        impl AsWordsLen for   u64 { const LEN: usize = 1; }
        impl AsWordsLen for  u128 { const LEN: usize = 2; }
        impl AsWordsLen for usize { const LEN: usize = 1; }

        impl AsWordsLen for    i8 { const LEN: usize = 1; }
        impl AsWordsLen for   i16 { const LEN: usize = 1; }
        impl AsWordsLen for   i32 { const LEN: usize = 1; }
        impl AsWordsLen for   i64 { const LEN: usize = 1; }
        impl AsWordsLen for  i128 { const LEN: usize = 2; }
        impl AsWordsLen for isize { const LEN: usize = 1; }

        impl AsWords for [   u8] { type Wx =  u8; }
        impl AsWords for [  u16] { type Wx = u16; }
        impl AsWords for [  u32] { type Wx = u32; }
        impl AsWords for [  u64] { type Wx = u64; }
        impl AsWords for [ u128] { type Wx = u64; }
        impl AsWords for [usize] { type Wx = u64; }

        impl AsWords for [   i8] { type Wx =  u8; }
        impl AsWords for [  i16] { type Wx = u16; }
        impl AsWords for [  i32] { type Wx = u32; }
        impl AsWords for [  i64] { type Wx = u64; }
        impl AsWords for [ i128] { type Wx = u64; }
        impl AsWords for [isize] { type Wx = u64; }

        impl<const L: usize> AsWords for [   u8; L] { type Wx =  u8; }
        impl<const L: usize> AsWords for [  u16; L] { type Wx = u16; }
        impl<const L: usize> AsWords for [  u32; L] { type Wx = u32; }
        impl<const L: usize> AsWords for [  u64; L] { type Wx = u64; }
        impl<const L: usize> AsWords for [ u128; L] { type Wx = u64; }
        impl<const L: usize> AsWords for [usize; L] { type Wx = u64; }

        impl<const L: usize> AsWords for [   i8; L] { type Wx =  u8; }
        impl<const L: usize> AsWords for [  i16; L] { type Wx = u16; }
        impl<const L: usize> AsWords for [  i32; L] { type Wx = u32; }
        impl<const L: usize> AsWords for [  i64; L] { type Wx = u64; }
        impl<const L: usize> AsWords for [ i128; L] { type Wx = u64; }
        impl<const L: usize> AsWords for [isize; L] { type Wx = u64; }

        impl<const L: usize> AsWordsLen for [   u8; L] { const LEN: usize =     L; }
        impl<const L: usize> AsWordsLen for [  u16; L] { const LEN: usize =     L; }
        impl<const L: usize> AsWordsLen for [  u32; L] { const LEN: usize =     L; }
        impl<const L: usize> AsWordsLen for [  u64; L] { const LEN: usize =     L; }
        impl<const L: usize> AsWordsLen for [ u128; L] { const LEN: usize = 2 * L; }
        impl<const L: usize> AsWordsLen for [usize; L] { const LEN: usize =     L; }

        impl<const L: usize> AsWordsLen for [   i8; L] { const LEN: usize =     L; }
        impl<const L: usize> AsWordsLen for [  i16; L] { const LEN: usize =     L; }
        impl<const L: usize> AsWordsLen for [  i32; L] { const LEN: usize =     L; }
        impl<const L: usize> AsWordsLen for [  i64; L] { const LEN: usize =     L; }
        impl<const L: usize> AsWordsLen for [ i128; L] { const LEN: usize = 2 * L; }
        impl<const L: usize> AsWordsLen for [isize; L] { const LEN: usize =     L; }

        as_array_ref_impl!(   u8: [ u8;  1]);
        as_array_mut_impl!(   u8: [ u8;  1]);
        as_array_ref_impl!(  u16: [ u8;  2]);
        as_array_mut_impl!(  u16: [ u8;  2]);
        as_array_ref_impl!(  u16: [u16;  1]);
        as_array_mut_impl!(  u16: [u16;  1]);

        as_array_ref_impl!(  u32: [ u8;  4]);
        as_array_mut_impl!(  u32: [ u8;  4]);
        as_array_ref_impl!(  u32: [u16;  2]);
        as_array_mut_impl!(  u32: [u16;  2]);
        as_array_ref_impl!(  u32: [u32;  1]);
        as_array_mut_impl!(  u32: [u32;  1]);

        as_array_ref_impl!(  u64: [ u8;  8]);
        as_array_mut_impl!(  u64: [ u8;  8]);
        as_array_ref_impl!(  u64: [u16;  4]);
        as_array_mut_impl!(  u64: [u16;  4]);
        as_array_ref_impl!(  u64: [u32;  2]);
        as_array_mut_impl!(  u64: [u32;  2]);
        as_array_ref_impl!(  u64: [u64;  1]);
        as_array_mut_impl!(  u64: [u64;  1]);

        as_array_ref_impl!( u128: [ u8; 16]);
        as_array_mut_impl!( u128: [ u8; 16]);
        as_array_ref_impl!( u128: [u16;  8]);
        as_array_mut_impl!( u128: [u16;  8]);
        as_array_ref_impl!( u128: [u32;  4]);
        as_array_mut_impl!( u128: [u32;  4]);
        as_array_ref_impl!( u128: [u64;  2]);
        as_array_mut_impl!( u128: [u64;  2]);

        as_array_ref_impl!(usize: [ u8; 8]);
        as_array_mut_impl!(usize: [ u8; 8]);
        as_array_ref_impl!(usize: [u16; 4]);
        as_array_mut_impl!(usize: [u16; 4]);
        as_array_ref_impl!(usize: [u32; 2]);
        as_array_mut_impl!(usize: [u32; 2]);
        as_array_ref_impl!(usize: [u64; 1]);
        as_array_mut_impl!(usize: [u64; 1]);

        as_array_ref_impl!(   i8: [ u8;  1]);
        as_array_mut_impl!(   i8: [ u8;  1]);
        as_array_ref_impl!(  i16: [ u8;  2]);
        as_array_mut_impl!(  i16: [ u8;  2]);
        as_array_ref_impl!(  i16: [u16;  1]);
        as_array_mut_impl!(  i16: [u16;  1]);

        as_array_ref_impl!(  i32: [ u8;  4]);
        as_array_mut_impl!(  i32: [ u8;  4]);
        as_array_ref_impl!(  i32: [u16;  2]);
        as_array_mut_impl!(  i32: [u16;  2]);
        as_array_ref_impl!(  i32: [u32;  1]);
        as_array_mut_impl!(  i32: [u32;  1]);

        as_array_ref_impl!(  i64: [ u8;  8]);
        as_array_mut_impl!(  i64: [ u8;  8]);
        as_array_ref_impl!(  i64: [u16;  4]);
        as_array_mut_impl!(  i64: [u16;  4]);
        as_array_ref_impl!(  i64: [u32;  2]);
        as_array_mut_impl!(  i64: [u32;  2]);
        as_array_ref_impl!(  i64: [u64;  1]);
        as_array_mut_impl!(  i64: [u64;  1]);

        as_array_ref_impl!( i128: [ u8; 16]);
        as_array_mut_impl!( i128: [ u8; 16]);
        as_array_ref_impl!( i128: [u16;  8]);
        as_array_mut_impl!( i128: [u16;  8]);
        as_array_ref_impl!( i128: [u32;  4]);
        as_array_mut_impl!( i128: [u32;  4]);
        as_array_ref_impl!( i128: [u64;  2]);
        as_array_mut_impl!( i128: [u64;  2]);

        as_array_ref_impl!(isize: [ u8; 8]);
        as_array_mut_impl!(isize: [ u8; 8]);
        as_array_ref_impl!(isize: [u16; 4]);
        as_array_mut_impl!(isize: [u16; 4]);
        as_array_ref_impl!(isize: [u32; 2]);
        as_array_mut_impl!(isize: [u32; 2]);
        as_array_ref_impl!(isize: [u64; 1]);
        as_array_mut_impl!(isize: [u64; 1]);

        as_array_ref_impl!(   u8:  u8);
        as_array_mut_impl!(   u8:  u8);
        as_array_ref_impl!(  u16: u16);
        as_array_mut_impl!(  u16: u16);
        as_array_ref_impl!(  u32: u32);
        as_array_mut_impl!(  u32: u32);
        as_array_ref_impl!(  u64: u64);
        as_array_mut_impl!(  u64: u64);
        as_array_ref_impl!(usize: u64);
        as_array_mut_impl!(usize: u64);

        as_array_ref_impl!(   i8:  u8);
        as_array_mut_impl!(   i8:  u8);
        as_array_ref_impl!(  i16: u16);
        as_array_mut_impl!(  i16: u16);
        as_array_ref_impl!(  i32: u32);
        as_array_mut_impl!(  i32: u32);
        as_array_ref_impl!(  i64: u64);
        as_array_mut_impl!(  i64: u64);
        as_array_ref_impl!(isize: u64);
        as_array_mut_impl!(isize: u64);
    });

    #[rustfmt::skip]
    #[cfg(all(target_pointer_width = "32", not(feature = "single-byte")))]
    word_def!((u32, u64), {
        word_impl!([
               u8: ( u8, u16),
              u16: (u16, u32),
              u32: (u32, u64),
            usize: (u32, u64),
        ]);

        as_word_ref_impl!([u8, u16, u32, usize]);
        as_word_ref_impl!([i8, i16, i32, isize]);
        as_word_mut_impl!([u8, u16, u32, usize]);
        as_word_mut_impl!([i8, i16, i32, isize]);
        as_word_ext_impl!([u8, u16, u32, usize]);
        as_word_ext_impl!([i8, i16, i32, isize]);

        impl AsWords for    u8 { type Wx =  u8; }
        impl AsWords for   u16 { type Wx = u16; }
        impl AsWords for   u32 { type Wx = u32; }
        impl AsWords for   u64 { type Wx = u32; }
        impl AsWords for  u128 { type Wx = u32; }
        impl AsWords for usize { type Wx = u32; }

        impl AsWords for    i8 { type Wx =  u8; }
        impl AsWords for   i16 { type Wx = u16; }
        impl AsWords for   i32 { type Wx = u32; }
        impl AsWords for   i64 { type Wx = u32; }
        impl AsWords for  i128 { type Wx = u32; }
        impl AsWords for isize { type Wx = u32; }

        impl AsWordsLen for    u8 { const LEN: usize = 1; }
        impl AsWordsLen for   u16 { const LEN: usize = 1; }
        impl AsWordsLen for   u32 { const LEN: usize = 1; }
        impl AsWordsLen for   u64 { const LEN: usize = 2; }
        impl AsWordsLen for  u128 { const LEN: usize = 4; }
        impl AsWordsLen for usize { const LEN: usize = 1; }

        impl AsWordsLen for    i8 { const LEN: usize = 1; }
        impl AsWordsLen for   i16 { const LEN: usize = 1; }
        impl AsWordsLen for   i32 { const LEN: usize = 1; }
        impl AsWordsLen for   i64 { const LEN: usize = 2; }
        impl AsWordsLen for  i128 { const LEN: usize = 4; }
        impl AsWordsLen for isize { const LEN: usize = 1; }

        impl AsWords for [   u8] { type Wx =  u8; }
        impl AsWords for [  u16] { type Wx = u16; }
        impl AsWords for [  u32] { type Wx = u32; }
        impl AsWords for [  u64] { type Wx = u32; }
        impl AsWords for [ u128] { type Wx = u32; }
        impl AsWords for [usize] { type Wx = u32; }

        impl AsWords for [   i8] { type Wx =  u8; }
        impl AsWords for [  i16] { type Wx = u16; }
        impl AsWords for [  i32] { type Wx = u32; }
        impl AsWords for [  i64] { type Wx = u32; }
        impl AsWords for [ i128] { type Wx = u32; }
        impl AsWords for [isize] { type Wx = u32; }

        impl<const L: usize> AsWords for [   u8; L] { type Wx =  u8; }
        impl<const L: usize> AsWords for [  u16; L] { type Wx = u16; }
        impl<const L: usize> AsWords for [  u32; L] { type Wx = u32; }
        impl<const L: usize> AsWords for [  u64; L] { type Wx = u32; }
        impl<const L: usize> AsWords for [ u128; L] { type Wx = u32; }
        impl<const L: usize> AsWords for [usize; L] { type Wx = u32; }

        impl<const L: usize> AsWords for [   i8; L] { type Wx =  u8; }
        impl<const L: usize> AsWords for [  i16; L] { type Wx = u16; }
        impl<const L: usize> AsWords for [  i32; L] { type Wx = u32; }
        impl<const L: usize> AsWords for [  i64; L] { type Wx = u32; }
        impl<const L: usize> AsWords for [ i128; L] { type Wx = u32; }
        impl<const L: usize> AsWords for [isize; L] { type Wx = u32; }

        impl<const L: usize> AsWordsLen for [   u8; L] { const LEN: usize =     L; }
        impl<const L: usize> AsWordsLen for [  u16; L] { const LEN: usize =     L; }
        impl<const L: usize> AsWordsLen for [  u32; L] { const LEN: usize =     L; }
        impl<const L: usize> AsWordsLen for [  u64; L] { const LEN: usize = 2 * L; }
        impl<const L: usize> AsWordsLen for [ u128; L] { const LEN: usize = 4 * L; }
        impl<const L: usize> AsWordsLen for [usize; L] { const LEN: usize =     L; }

        impl<const L: usize> AsWordsLen for [   i8; L] { const LEN: usize =     L; }
        impl<const L: usize> AsWordsLen for [  i16; L] { const LEN: usize =     L; }
        impl<const L: usize> AsWordsLen for [  i32; L] { const LEN: usize =     L; }
        impl<const L: usize> AsWordsLen for [  i64; L] { const LEN: usize = 2 * L; }
        impl<const L: usize> AsWordsLen for [ i128; L] { const LEN: usize = 4 * L; }
        impl<const L: usize> AsWordsLen for [isize; L] { const LEN: usize =     L; }

        as_array_ref_impl!(   u8: [ u8;  1]);
        as_array_mut_impl!(   u8: [ u8;  1]);
        as_array_ref_impl!(  u16: [ u8;  2]);
        as_array_mut_impl!(  u16: [ u8;  2]);
        as_array_ref_impl!(  u16: [u16;  1]);
        as_array_mut_impl!(  u16: [u16;  1]);

        as_array_ref_impl!(  u32: [ u8;  4]);
        as_array_mut_impl!(  u32: [ u8;  4]);
        as_array_ref_impl!(  u32: [u16;  2]);
        as_array_mut_impl!(  u32: [u16;  2]);
        as_array_ref_impl!(  u32: [u32;  1]);
        as_array_mut_impl!(  u32: [u32;  1]);

        as_array_ref_impl!(  u64: [ u8;  8]);
        as_array_mut_impl!(  u64: [ u8;  8]);
        as_array_ref_impl!(  u64: [u16;  4]);
        as_array_mut_impl!(  u64: [u16;  4]);
        as_array_ref_impl!(  u64: [u32;  2]);
        as_array_mut_impl!(  u64: [u32;  2]);

        as_array_ref_impl!( u128: [ u8; 16]);
        as_array_mut_impl!( u128: [ u8; 16]);
        as_array_ref_impl!( u128: [u16;  8]);
        as_array_mut_impl!( u128: [u16;  8]);
        as_array_ref_impl!( u128: [u32;  4]);
        as_array_mut_impl!( u128: [u32;  4]);

        as_array_ref_impl!(usize: [ u8; 4]);
        as_array_mut_impl!(usize: [ u8; 4]);
        as_array_ref_impl!(usize: [u16; 2]);
        as_array_mut_impl!(usize: [u16; 2]);
        as_array_ref_impl!(usize: [u32; 1]);
        as_array_mut_impl!(usize: [u32; 1]);

        as_array_ref_impl!(   i8: [ u8;  1]);
        as_array_mut_impl!(   i8: [ u8;  1]);
        as_array_ref_impl!(  i16: [ u8;  2]);
        as_array_mut_impl!(  i16: [ u8;  2]);
        as_array_ref_impl!(  i16: [u16;  1]);
        as_array_mut_impl!(  i16: [u16;  1]);

        as_array_ref_impl!(  i32: [ u8;  4]);
        as_array_mut_impl!(  i32: [ u8;  4]);
        as_array_ref_impl!(  i32: [u16;  2]);
        as_array_mut_impl!(  i32: [u16;  2]);
        as_array_ref_impl!(  i32: [u32;  1]);
        as_array_mut_impl!(  i32: [u32;  1]);

        as_array_ref_impl!(  i64: [ u8;  8]);
        as_array_mut_impl!(  i64: [ u8;  8]);
        as_array_ref_impl!(  i64: [u16;  4]);
        as_array_mut_impl!(  i64: [u16;  4]);
        as_array_ref_impl!(  i64: [u32;  2]);
        as_array_mut_impl!(  i64: [u32;  2]);

        as_array_ref_impl!( i128: [ u8; 16]);
        as_array_mut_impl!( i128: [ u8; 16]);
        as_array_ref_impl!( i128: [u16;  8]);
        as_array_mut_impl!( i128: [u16;  8]);
        as_array_ref_impl!( i128: [u32;  4]);
        as_array_mut_impl!( i128: [u32;  4]);

        as_array_ref_impl!(isize: [ u8; 4]);
        as_array_mut_impl!(isize: [ u8; 4]);
        as_array_ref_impl!(isize: [u16; 2]);
        as_array_mut_impl!(isize: [u16; 2]);
        as_array_ref_impl!(isize: [u32; 1]);
        as_array_mut_impl!(isize: [u32; 1]);

        as_array_ref_impl!(   u8:  u8);
        as_array_mut_impl!(   u8:  u8);
        as_array_ref_impl!(  u16: u16);
        as_array_mut_impl!(  u16: u16);
        as_array_ref_impl!(  u32: u32);
        as_array_mut_impl!(  u32: u32);
        as_array_ref_impl!(usize: u32);
        as_array_mut_impl!(usize: u32);

        as_array_ref_impl!(   i8:  u8);
        as_array_mut_impl!(   i8:  u8);
        as_array_ref_impl!(  i16: u16);
        as_array_mut_impl!(  i16: u16);
        as_array_ref_impl!(  i32: u32);
        as_array_mut_impl!(  i32: u32);
        as_array_ref_impl!(isize: u32);
        as_array_mut_impl!(isize: u32);
    });

    #[rustfmt::skip]
    #[cfg(feature = "single-byte")]
    word_def!((u8, u16), {
        word_impl!([u8: (u8, u16)]);

        as_word_ref_impl!([u8, i8]);
        as_word_mut_impl!([u8, i8]);
        as_word_ext_impl!([u8, i8]);

        impl AsWords for    u8 { type Wx = u8; }
        impl AsWords for   u16 { type Wx = u8; }
        impl AsWords for   u32 { type Wx = u8; }
        impl AsWords for   u64 { type Wx = u8; }
        impl AsWords for  u128 { type Wx = u8; }
        impl AsWords for usize { type Wx = u8; }

        impl AsWords for    i8 { type Wx = u8; }
        impl AsWords for   i16 { type Wx = u8; }
        impl AsWords for   i32 { type Wx = u8; }
        impl AsWords for   i64 { type Wx = u8; }
        impl AsWords for  i128 { type Wx = u8; }
        impl AsWords for isize { type Wx = u8; }

        impl AsWordsLen for    u8 { const LEN: usize =  1; }
        impl AsWordsLen for   u16 { const LEN: usize =  2; }
        impl AsWordsLen for   u32 { const LEN: usize =  4; }
        impl AsWordsLen for   u64 { const LEN: usize =  8; }
        impl AsWordsLen for  u128 { const LEN: usize = 16; }
        impl AsWordsLen for usize { const LEN: usize =  8; }

        impl AsWordsLen for    i8 { const LEN: usize =  1; }
        impl AsWordsLen for   i16 { const LEN: usize =  2; }
        impl AsWordsLen for   i32 { const LEN: usize =  4; }
        impl AsWordsLen for   i64 { const LEN: usize =  8; }
        impl AsWordsLen for  i128 { const LEN: usize = 16; }
        impl AsWordsLen for isize { const LEN: usize =  8; }

        impl AsWords for [   u8] { type Wx = u8; }
        impl AsWords for [  u16] { type Wx = u8; }
        impl AsWords for [  u32] { type Wx = u8; }
        impl AsWords for [  u64] { type Wx = u8; }
        impl AsWords for [ u128] { type Wx = u8; }
        impl AsWords for [usize] { type Wx = u8; }

        impl AsWords for [   i8] { type Wx = u8; }
        impl AsWords for [  i16] { type Wx = u8; }
        impl AsWords for [  i32] { type Wx = u8; }
        impl AsWords for [  i64] { type Wx = u8; }
        impl AsWords for [ i128] { type Wx = u8; }
        impl AsWords for [isize] { type Wx = u8; }

        impl<const L: usize> AsWords for [   u8; L] { type Wx = u8; }
        impl<const L: usize> AsWords for [  u16; L] { type Wx = u8; }
        impl<const L: usize> AsWords for [  u32; L] { type Wx = u8; }
        impl<const L: usize> AsWords for [  u64; L] { type Wx = u8; }
        impl<const L: usize> AsWords for [ u128; L] { type Wx = u8; }
        impl<const L: usize> AsWords for [usize; L] { type Wx = u8; }

        impl<const L: usize> AsWords for [   i8; L] { type Wx = u8; }
        impl<const L: usize> AsWords for [  i16; L] { type Wx = u8; }
        impl<const L: usize> AsWords for [  i32; L] { type Wx = u8; }
        impl<const L: usize> AsWords for [  i64; L] { type Wx = u8; }
        impl<const L: usize> AsWords for [ i128; L] { type Wx = u8; }
        impl<const L: usize> AsWords for [isize; L] { type Wx = u8; }

        impl<const L: usize> AsWordsLen for [   u8; L] { const LEN: usize =      L; }
        impl<const L: usize> AsWordsLen for [  u16; L] { const LEN: usize =  2 * L; }
        impl<const L: usize> AsWordsLen for [  u32; L] { const LEN: usize =  4 * L; }
        impl<const L: usize> AsWordsLen for [  u64; L] { const LEN: usize =  8 * L; }
        impl<const L: usize> AsWordsLen for [ u128; L] { const LEN: usize = 16 * L; }
        impl<const L: usize> AsWordsLen for [usize; L] { const LEN: usize =  8 * L; }

        impl<const L: usize> AsWordsLen for [   i8; L] { const LEN: usize =      L; }
        impl<const L: usize> AsWordsLen for [  i16; L] { const LEN: usize =  2 * L; }
        impl<const L: usize> AsWordsLen for [  i32; L] { const LEN: usize =  4 * L; }
        impl<const L: usize> AsWordsLen for [  i64; L] { const LEN: usize =  8 * L; }
        impl<const L: usize> AsWordsLen for [ i128; L] { const LEN: usize = 16 * L; }
        impl<const L: usize> AsWordsLen for [isize; L] { const LEN: usize =  8 * L; }

        as_array_ref_impl!(   u8: [u8;  1]);
        as_array_mut_impl!(   u8: [u8;  1]);
        as_array_ref_impl!(  u16: [u8;  2]);
        as_array_mut_impl!(  u16: [u8;  2]);
        as_array_ref_impl!(  u32: [u8;  4]);
        as_array_mut_impl!(  u32: [u8;  4]);
        as_array_ref_impl!(  u64: [u8;  8]);
        as_array_mut_impl!(  u64: [u8;  8]);
        as_array_ref_impl!( u128: [u8; 16]);
        as_array_mut_impl!( u128: [u8; 16]);
        as_array_ref_impl!(usize: [u8;  8]);
        as_array_mut_impl!(usize: [u8;  8]);

        as_array_ref_impl!(   i8: [u8;  1]);
        as_array_mut_impl!(   i8: [u8;  1]);
        as_array_ref_impl!(  i16: [u8;  2]);
        as_array_mut_impl!(  i16: [u8;  2]);
        as_array_ref_impl!(  i32: [u8;  4]);
        as_array_mut_impl!(  i32: [u8;  4]);
        as_array_ref_impl!(  i64: [u8;  8]);
        as_array_mut_impl!(  i64: [u8;  8]);
        as_array_ref_impl!( i128: [u8; 16]);
        as_array_mut_impl!( i128: [u8; 16]);
        as_array_ref_impl!(isize: [u8;  8]);
        as_array_mut_impl!(isize: [u8;  8]);

        as_array_ref_impl!(u8: u8);
        as_array_mut_impl!(u8: u8);

        as_array_ref_impl!(i8: u8);
        as_array_mut_impl!(i8: u8);
    });

    /// Words error.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, Error)]
    pub enum Error {
        /// Found invalid entry.
        #[error("Found invalid entry")]
        InvalidEntry,
    }

    /// Radix of CPU-word primitive.
    ///
    /// # Examples
    ///
    /// ```rust
    /// # use ndarch::word::*;
    /// assert_eq!(RADIX, Single::MAX as Double + 1);
    /// ```
    ///
    /// For more info, see [module-level](crate::word) and [crate-level](crate) documentation.
    pub const RADIX: Double = Single::MAX as Double + 1;

    /// Word-like primitive (core).
    #[rustfmt::skip]
    #[ndfwd::decl(any)]
    pub trait WordCore : 'static + Sized + Clone + Copy
        + PartialEq + Eq
        + PartialOrd + Ord
        + Debug + Display + Binary + Octal + LowerHex + UpperHex
        + FromBytes + IntoBytes + Immutable
        + BitOr + BitAnd + BitXor
        + BitOrAssign + BitAndAssign + BitXorAssign
        + AsWordsRef + AsWordsMut
        + NdOps<All = Self> + NdOpsAssign
        + NdOpsRelaxed<All = Self> + NdOpsAssignRelaxed
    {}

    /// Word-like primitive.
    ///
    /// - On **64-bit** tragets, implemented for: [`usize`], [`u8`], [`u16`], [`u32`], [`u64`].
    /// - On **32-bit** tragets, implemented for: [`usize`], [`u8`], [`u16`], [`u32`].
    ///
    /// For more info, see [module-level](crate::word) and [crate-level](crate) documentation.
    pub trait Word: WordCore + From<u8> {
        /// Single word.
        ///
        /// # Examples
        ///
        /// ```rust
        /// # use ndarch::word::*;
        /// assert_eq!(std::mem::size_of::<<u8 as Word>::Single>(), 1 * u8::BITS as usize / 8);
        /// assert_eq!(std::mem::size_of::<<u16 as Word>::Single>(), 1 * u16::BITS as usize / 8);
        /// ```
        type Single: WordCore;

        /// Double word.
        ///
        /// # Examples
        ///
        /// ```rust
        /// # use ndarch::word::*;
        /// assert_eq!(std::mem::size_of::<<u8 as Word>::Double>(), 2 * u8::BITS as usize / 8);
        /// assert_eq!(std::mem::size_of::<<u16 as Word>::Double>(), 2 * u16::BITS as usize / 8);
        /// ```
        type Double: WordCore;

        /// Bits per Word-like primitive.
        ///
        /// # Examples
        ///
        /// ```rust
        /// # use ndarch::word::*;
        /// assert_eq!(<u8 as Word>::BITS, u8::BITS as usize);
        /// assert_eq!(<u16 as Word>::BITS, u16::BITS as usize);
        /// ```
        const BITS: usize;

        /// Bytes per Word-like primitive.
        ///
        /// # Examples
        ///
        /// ```rust
        /// # use ndarch::word::*;
        /// assert_eq!(<u8 as Word>::BYTES, u8::BITS as usize / 8);
        /// assert_eq!(<u16 as Word>::BYTES, u16::BITS as usize / 8);
        /// ```
        const BYTES: usize;

        /// Zero value of Word-like primitive.
        ///
        /// # Examples
        ///
        /// ```rust
        /// # use ndarch::word::*;
        /// assert_eq!(<u8 as Word>::ZERO, 0);
        /// assert_eq!(<u16 as Word>::ZERO, 0);
        /// ```
        const ZERO: Self;

        /// One value of Word-like primitive.
        ///
        /// # Examples
        ///
        /// ```rust
        /// # use ndarch::word::*;
        /// assert_eq!(<u8 as Word>::ONE, 1);
        /// assert_eq!(<u16 as Word>::ONE, 1);
        /// ```
        const ONE: Self;

        /// Min value of Word-like primitive.
        ///
        /// # Examples
        ///
        /// ```rust
        /// # use ndarch::word::*;
        /// assert_eq!(<u8 as Word>::ZERO, 0);
        /// assert_eq!(<u16 as Word>::ZERO, 0);
        /// ```
        const MIN: Self;

        /// Max value of Word-like primitive.
        ///
        /// # Examples
        ///
        /// ```rust
        /// # use ndarch::word::*;
        /// assert_eq!(<u8 as Word>::ONE, 1);
        /// assert_eq!(<u16 as Word>::ONE, 1);
        /// ```
        const MAX: Self;

        /// Word-like primitive from [`usize`].
        ///
        /// Truncates on overflow.
        fn from_usize(value: usize) -> Self;

        /// Word-like primitive from [`Single`].
        ///
        /// Truncates on overflow.
        fn from_single(value: Single) -> Self;

        /// Word-like primitive from [`Double`].
        ///
        /// Truncates on overflow.
        fn from_double(value: Double) -> Self;

        /// Word-like primitive from [`Self::Single`].
        ///
        /// Truncates on overflow.
        fn from_single_rel(value: Self::Single) -> Self;

        /// Word-like primitive from [`Self::Double`].
        ///
        /// Truncates on overflow.
        fn from_double_rel(value: Self::Double) -> Self;

        /// Word-like primitive to [`usize`].
        fn as_usize(self) -> usize;

        /// Word-like primitive to [`Single`].
        fn as_single(self) -> Single;

        /// Word-like primitive to [`Double`].
        fn as_double(self) -> Double;

        /// Word-like primitive to [`Self::Single`].
        fn as_single_rel(self) -> Self::Single;

        /// Word-like primitive to [`Self::Double`].
        fn as_double_rel(self) -> Self::Double;

        /// Order of Word-like value.
        ///
        /// Represents position of the most significant bit.
        fn order(self) -> usize;

        /// Checks if Word-like value is power of 2.
        fn is_pow2(self) -> bool;
    }

    /// As words.
    #[ndfwd::decl]
    #[ndfwd::decl(any ref?)]
    #[ndfwd::decl(any mut?)]
    pub trait AsWords {
        /// Word length limit.
        type Wx: Word;
    }

    /// As words length.
    #[ndfwd::decl]
    #[ndfwd::decl(any ref)]
    #[ndfwd::decl(any mut)]
    pub trait AsWordsLen: AsWords {
        /// Words length limit.
        const LEN: usize;
    }

    /// As word extension.
    #[ndfwd::decl(any ref?)]
    #[ndfwd::decl(any mut?)]
    pub trait AsWordExt: AsWords {
        /// As word extension.
        #[inline]
        fn as_word_ext(&self) -> Self::Wx {
            Self::Wx::ZERO
        }
    }

    /// As word (reference).
    #[ndfwd::decl(any ref?)]
    #[ndfwd::decl(any mut?)]
    pub trait AsWordRef: AsWords {
        /// As word (reference).
        fn as_word_ref(&self) -> &Self::Wx;
    }

    /// As word (mutable).
    #[ndfwd::decl(any mut?)]
    pub trait AsWordMut: AsWords + AsWordRef {
        /// As word (mutable).
        fn as_word_mut(&mut self) -> &mut Self::Wx;
    }

    /// As word.
    pub trait AsWord: AsWordRef + AsWordMut + AsWordExt {
        /// As word.
        fn as_word(&self) -> Self::Wx;
    }

    /// As words slice (reference).
    #[ndfwd::decl]
    #[ndfwd::decl(any ref?)]
    #[ndfwd::decl(any mut?)]
    pub trait AsWordsRef: AsWords {
        /// As words slice (reference).
        fn as_words_ref<W: Word>(&self) -> &[W]
        where
            Self::Wx: From<W>;

        /// Reads from self in bits-len.
        #[inline]
        fn read<W: Word>(&self, bits: usize) -> impl ExactSizeIterator<Item = W> + DoubleEndedIterator
        where
            Self::Wx: From<W>,
        {
            let one = Relaxed(W::ONE);
            let len = Encoded::len::<W>(self.as_words_ref().len(), bits);

            let mask = (one << bits) - one;

            (0..len).map(move |idx| {
                let offset = idx * bits;

                let shl = offset % W::BITS;
                let shr = W::BITS - shl;

                let idxs = [offset / W::BITS, (offset + bits) / W::BITS];
                let vals = [
                    Relaxed(*self.as_words_ref().get(idxs[0]).unwrap_or(&W::ZERO)) & (mask << shl),
                    Relaxed(*self.as_words_ref().get(idxs[1]).unwrap_or(&W::ZERO)) & (mask >> shr),
                ];

                (vals[0] >> shl | vals[1] << shr).0
            })
        }
    }

    /// As words slice (mutable).
    #[ndfwd::decl]
    #[ndfwd::decl(any mut!?)]
    pub trait AsWordsMut: AsWords + AsWordsRef {
        /// As words slice (mutable).
        fn as_words_mut<W: Word>(&mut self) -> &mut [W]
        where
            Self::Wx: From<W>;

        /// Writes into self in bits-len.
        #[inline]
        #[ndfwd::as_into]
        fn write<W: Word>(mut self, bits: usize, iter: impl ExactSizeIterator<Item = W> + DoubleEndedIterator) -> Self
        where
            Self: Sized,
            Self::Wx: From<W>,
        {
            let one = Relaxed(W::ONE);
            let len = Encoded::len::<W>(self.as_words_ref().len(), bits);

            let mask = (one << bits) - one;

            #[allow(clippy::option_map_unit_fn)]
            for (idx, word) in iter.take(len).enumerate() {
                let offset = idx * bits;

                let shl = offset % W::BITS;
                let shr = W::BITS - shl;

                let idxs = [offset / W::BITS, (offset + bits) / W::BITS];
                let vals = [
                    (Relaxed(word) << shl) & (mask << shl),
                    (Relaxed(word) >> shr) & (mask >> shr),
                ];

                self.as_words_mut().get_mut(idxs[0]).map(|word| *word |= vals[0].0);
                self.as_words_mut().get_mut(idxs[1]).map(|word| *word |= vals[1].0);
            }

            self
        }

        /// Writes into self in bits-len (checked).
        #[inline]
        #[ndfwd::as_map(Self::from)]
        fn try_write<W: Word>(
            self,
            bits: usize,
            iter: impl ExactSizeIterator<Item = W> + DoubleEndedIterator,
        ) -> Result<Self, Error>
        where
            Self: Sized,
            Self::Wx: From<W>,
        {
            let mut flag = false;

            let words = self.write(bits, iter.inspect(|&word| flag |= (Relaxed(W::ONE) << bits) <= Relaxed(word)));

            match flag {
                false => Ok(words),
                true => Err(Error::InvalidEntry),
            }
        }
    }

    /// As words array (reference).
    #[ndfwd::decl]
    #[ndfwd::decl(any ref)]
    #[ndfwd::decl(any mut)]
    pub trait AsArrayRef<W: Word, const L: usize>: AsWordsLen + AsWordsRef + AsArrayDynRef
    where
        Self::Wx: From<W>,
    {
        /// As words array (reference).
        fn as_array_ref(&self) -> &[W; L];
    }

    /// As words array (mutable).
    #[ndfwd::decl]
    #[ndfwd::decl(any mut)]
    pub trait AsArrayMut<W: Word, const L: usize>: AsWordsLen + AsWordsMut + AsArrayDynMut + AsArrayRef<W, L>
    where
        Self::Wx: From<W>,
    {
        /// As words array (mutable).
        fn as_array_mut(&mut self) -> &mut [W; L];
    }

    /// As words array (reference, dyn).
    #[ndfwd::decl]
    #[ndfwd::decl(any ref)]
    #[ndfwd::decl(any mut)]
    pub trait AsArrayDynRef: AsWordsLen + AsWordsRef {
        /// As words array (reference, dyn).
        ///
        /// Condition: `Bytes::<W>() * L == Bytes::<Self::Wx>() * Self::LEN`.
        ///
        /// Template: `expr.as_array_dyn_ref::<W, { <Expr as AsWordsLen>::LEN * <Expr as AsWords>::Wx::BYTES / W::BYTES }>()`.
        fn as_array_dyn_ref<W: Word, const L: usize>(&self) -> &[W; L]
        where
            Self::Wx: From<W>;
    }

    /// As words array (mutable, dyn).
    #[ndfwd::decl]
    #[ndfwd::decl(any mut)]
    pub trait AsArrayDynMut: AsWordsLen + AsWordsMut + AsArrayDynRef {
        /// As words array (mutable, dyn).
        ///
        /// Condition: `Bytes::<W>() * L == Bytes::<Self::Wx>() * Self::LEN`.
        ///
        /// Template: `expr.as_array_dyn_mut::<W, { <Expr as AsWordsLen>::LEN * <Expr as AsWords>::Wx::BYTES / W::BYTES }>()`.
        fn as_array_dyn_mut<W: Word, const L: usize>(&mut self) -> &mut [W; L]
        where
            Self::Wx: From<W>;
    }

    /// As words iterator.
    #[ndfwd::decl(any)]
    pub trait AsWordsIter: AsWordsRef {
        /// As words iterator (infinite).
        #[inline]
        fn iter_words<W: Word>(&self, ext: W) -> impl Iterator<Item = W>
        where
            Self::Wx: From<W>,
        {
            let words = self.as_words_ref();

            (0..).map(move |idx| match idx < words.len() {
                true => words[idx],
                false => ext,
            })
        }
    }
}

pub mod simd {
    //! # SIMD
    //!
    //! **SIMD related definitions**
    //!
    //! For more info, see [crate-level](crate) documentation.

    use super::*;

    /// Add CPU-word unsigned primitive with SIMD capabilities.
    pub type AddSimdWord = u64;

    /// Sub CPU-word unsigned primitive with SIMD capabilities.
    pub type SubSimdWord = u64;

    /// Mul CPU-word unsigned primitive with SIMD capabilities.
    pub type MulSimdWord = u64;

    /// Add SIMD type.
    pub type AddSimd = AlignedSimd<AddSimdWord>;

    /// Sub SIMD type.
    pub type SubSimd = AlignedSimd<SubSimdWord>;

    /// Mul SIMD type.
    pub type MulSimd = AlignedSimd<AddSimdWord>;
}

pub mod codec {
    //! # Codec
    //!
    //! **Codec (encode/decode) related definitions**
    //!
    //! For more info, see [crate-level](crate) documentation.

    use std::fmt::Formatter;

    use super::*;

    /// Dec.
    #[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
    pub struct Dec;

    /// Bin codec.
    #[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
    pub struct Bin;

    /// Oct codec.
    #[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
    pub struct Oct;

    /// Hex codec.
    #[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
    pub struct Hex;

    /// X64 codec.
    #[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
    pub struct X64;

    /// Encoded definitions.
    #[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
    pub struct Encoded;

    /// Decoded definitions.
    #[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
    pub struct Decoded;

    /// Codec.
    pub trait Codec: Debug + Default + Clone + Copy + PartialEq + Eq {
        /// Codec ASCII alphabet bit-length.
        const BITS: usize;

        /// Encode ASCII table.
        const ENCODE: Aligned<[u8; 256]>;

        /// Decode ASCII table.
        const DECODE: Aligned<[u8; 256]>;

        /// Codec prefix.
        const PREFIX: &'static [&'static str];

        /// Checks `Self::LEN`.
        const _CHECK: () = assert!(Self::BITS <= u8::BITS as usize);

        /// Payload.
        fn payload(bytes: &[u8]) -> &[u8];
    }

    /// Encode functions.
    #[ndfwd::decl]
    pub trait Encode: AsWordsRef {
        /// Encodes from self.
        #[inline]
        fn encoded<C: Codec>(&self) -> impl ExactSizeIterator<Item = u8> + DoubleEndedIterator {
            self.read(C::BITS).map(|idx| C::ENCODE[idx.as_usize()])
        }
    }

    /// Decode functions.
    #[ndfwd::decl]
    pub trait Decode: AsWordsMut {
        /// Decodes into self.
        #[inline]
        #[ndfwd::as_into]
        fn decoded<C: Codec>(self, iter: impl ExactSizeIterator<Item = u8> + DoubleEndedIterator) -> Self
        where
            Self: Sized,
        {
            self.write(C::BITS, iter.map(|idx| C::DECODE[idx as usize]))
        }

        /// Decodes into self (checked).
        #[inline]
        #[ndfwd::as_map(Self::from)]
        fn try_decoded<C: Codec>(
            self,
            iter: impl ExactSizeIterator<Item = u8> + DoubleEndedIterator,
        ) -> Result<Self, Error>
        where
            Self: Sized,
        {
            self.try_write(C::BITS, iter.map(|idx| C::DECODE[idx as usize]))
        }
    }

    impl Encoded {
        /// Length for encoded array.
        #[inline]
        pub const fn len<W: Word>(len: usize, bits: usize) -> usize {
            (W::BITS * len).div_ceil(bits)
        }
    }

    impl Decoded {
        /// Length for decoded array.
        #[inline]
        pub const fn len<W: Word>(len: usize, bits: usize) -> usize {
            (bits * len).div_ceil(W::BITS)
        }
    }

    #[rustfmt::skip]
    impl Dec {
        /// Decode ASCII table.
        pub const DECODE: Aligned<[u8; 256]> = ascii(255, &[
            (b'0' as usize, 0), (b'1' as usize, 1),
            (b'2' as usize, 2), (b'3' as usize, 3),
            (b'4' as usize, 4), (b'5' as usize, 5),
            (b'6' as usize, 6), (b'7' as usize, 7),
            (b'8' as usize, 8), (b'9' as usize, 9),
        ]);

        /// Radix in [`Single`].
        pub const RADIX: Double = (10 as Double).pow(Self::DIGITS as u32);

        /// Digits in [`Single`].
        pub const DIGITS: usize = RADIX.ilog10() as usize;
    }

    #[rustfmt::skip]
    impl Codec for Bin {
        const BITS: usize = 1;

        const ENCODE: Aligned<[u8; 256]> = ascii(0, &[
            (0, b'0'), (1, b'1'),
        ]);

        const DECODE: Aligned<[u8; 256]> = ascii(255, &[
            (b'0' as usize, 0), (b'1' as usize, 1),
        ]);

        const PREFIX: &[&str] = &["0b", "0B"];

        #[inline]
        fn payload(bytes: &[u8]) -> &[u8] {
            match bytes {
                [] => bytes,
                [_] => bytes,
                [b'0', b'b' | b'B', bytes @ ..] => bytes,
                bytes => bytes,
            }
        }
    }

    #[rustfmt::skip]
    impl Codec for Oct {
        const BITS: usize = 3;

        const ENCODE: Aligned<[u8; 256]> = ascii(0, &[
            (0, b'0'), (1, b'1'),
            (2, b'2'), (3, b'3'),
            (4, b'4'), (5, b'5'),
            (6, b'6'), (7, b'7'),
        ]);

        const DECODE: Aligned<[u8; 256]> = ascii(255, &[
            (b'0' as usize, 0), (b'1' as usize, 1),
            (b'2' as usize, 2), (b'3' as usize, 3),
            (b'4' as usize, 4), (b'5' as usize, 5),
            (b'6' as usize, 6), (b'7' as usize, 7),
        ]);

        const PREFIX: &[&str] = &["0o", "0O"];

        #[inline]
        fn payload(bytes: &[u8]) -> &[u8] {
            match bytes {
                [] => bytes,
                [_] => bytes,
                [b'0', b'o' | b'O', bytes @ ..] => bytes,
                bytes => bytes,
            }
        }
    }

    #[rustfmt::skip]
    impl Codec for Hex {
        const BITS: usize = 4;

        const ENCODE: Aligned<[u8; 256]> = ascii(0, &[
            ( 0, b'0'), ( 1, b'1'),
            ( 2, b'2'), ( 3, b'3'),
            ( 4, b'4'), ( 5, b'5'),
            ( 6, b'6'), ( 7, b'7'),
            ( 8, b'8'), ( 9, b'9'),
            (10, b'A'), (11, b'B'),
            (12, b'C'), (13, b'D'),
            (14, b'E'), (15, b'F'),
        ]);

        const DECODE: Aligned<[u8; 256]> = ascii(255, &[
            (b'0' as usize,  0), (b'1' as usize,  1),
            (b'2' as usize,  2), (b'3' as usize,  3),
            (b'4' as usize,  4), (b'5' as usize,  5),
            (b'6' as usize,  6), (b'7' as usize,  7),
            (b'8' as usize,  8), (b'9' as usize,  9),
            (b'A' as usize, 10), (b'B' as usize, 11),
            (b'C' as usize, 12), (b'D' as usize, 13),
            (b'E' as usize, 14), (b'F' as usize, 15),
            (b'a' as usize, 10), (b'b' as usize, 11),
            (b'c' as usize, 12), (b'd' as usize, 13),
            (b'e' as usize, 14), (b'f' as usize, 15),
        ]);

        const PREFIX: &[&str] = &["0x", "0X"];

        #[inline]
        fn payload(bytes: &[u8]) -> &[u8] {
            match bytes {
                [] => bytes,
                [_] => bytes,
                [b'0', b'x' | b'X', bytes @ ..] => bytes,
                bytes => bytes,
            }
        }
    }

    #[rustfmt::skip]
    impl Codec for X64 {
        const BITS: usize = 6;

        const ENCODE: Aligned<[u8; 256]> = ascii(0, &[
            ( 0, b'A'), ( 1, b'B'),
            ( 2, b'C'), ( 3, b'D'),
            ( 4, b'E'), ( 5, b'F'),
            ( 6, b'G'), ( 7, b'H'),
            ( 8, b'I'), ( 9, b'J'),
            (10, b'K'), (11, b'L'),
            (12, b'M'), (13, b'N'),
            (14, b'O'), (15, b'P'),
            (16, b'Q'), (17, b'R'),
            (18, b'S'), (19, b'T'),
            (20, b'U'), (21, b'V'),
            (22, b'W'), (23, b'X'),
            (24, b'Y'), (25, b'Z'),
            (26, b'a'), (27, b'b'),
            (28, b'c'), (29, b'd'),
            (30, b'e'), (31, b'f'),
            (32, b'g'), (33, b'h'),
            (34, b'i'), (35, b'j'),
            (36, b'k'), (37, b'l'),
            (38, b'm'), (39, b'n'),
            (40, b'o'), (41, b'p'),
            (42, b'q'), (43, b'r'),
            (44, b's'), (45, b't'),
            (46, b'u'), (47, b'v'),
            (48, b'w'), (49, b'x'),
            (50, b'y'), (51, b'z'),
            (52, b'0'), (53, b'1'),
            (54, b'2'), (55, b'3'),
            (56, b'4'), (57, b'5'),
            (58, b'6'), (59, b'7'),
            (60, b'8'), (61, b'9'),
            (62, b'-'), (63, b'_'),
        ]);

        const DECODE: Aligned<[u8; 256]> = ascii(255, &[
            (b'A' as usize,  0), (b'B' as usize,  1),
            (b'C' as usize,  2), (b'D' as usize,  3),
            (b'E' as usize,  4), (b'F' as usize,  5),
            (b'G' as usize,  6), (b'H' as usize,  7),
            (b'I' as usize,  8), (b'J' as usize,  9),
            (b'K' as usize, 10), (b'L' as usize, 11),
            (b'M' as usize, 12), (b'N' as usize, 13),
            (b'O' as usize, 14), (b'P' as usize, 15),
            (b'Q' as usize, 16), (b'R' as usize, 17),
            (b'S' as usize, 18), (b'T' as usize, 19),
            (b'U' as usize, 20), (b'V' as usize, 21),
            (b'W' as usize, 22), (b'X' as usize, 23),
            (b'Y' as usize, 24), (b'Z' as usize, 25),
            (b'a' as usize, 26), (b'b' as usize, 27),
            (b'c' as usize, 28), (b'd' as usize, 29),
            (b'e' as usize, 30), (b'f' as usize, 31),
            (b'g' as usize, 32), (b'h' as usize, 33),
            (b'i' as usize, 34), (b'j' as usize, 35),
            (b'k' as usize, 36), (b'l' as usize, 37),
            (b'm' as usize, 38), (b'n' as usize, 39),
            (b'o' as usize, 40), (b'p' as usize, 41),
            (b'q' as usize, 42), (b'r' as usize, 43),
            (b's' as usize, 44), (b't' as usize, 45),
            (b'u' as usize, 46), (b'v' as usize, 47),
            (b'w' as usize, 48), (b'x' as usize, 49),
            (b'y' as usize, 50), (b'z' as usize, 51),
            (b'0' as usize, 52), (b'1' as usize, 53),
            (b'2' as usize, 54), (b'3' as usize, 55),
            (b'4' as usize, 56), (b'5' as usize, 57),
            (b'6' as usize, 58), (b'7' as usize, 59),
            (b'8' as usize, 60), (b'9' as usize, 61),
            (b'-' as usize, 62), (b'_' as usize, 63),
        ]);

        const PREFIX: &[&str] = &[];

        #[inline]
        fn payload(bytes: &[u8]) -> &[u8] {
            bytes
        }
    }

    impl<Any: ?Sized + Encode> Encode for &Any {}
    impl<Any: ?Sized + Encode> Encode for &mut Any {}
    impl<Any: ?Sized + Decode> Decode for &mut Any {}

    /// Writes ASCII iterator into Formatter.
    #[inline]
    pub fn write<Ascii: ExactSizeIterator<Item = u8>>(fmt: &mut Formatter<'_>, mut ascii: Ascii) -> std::fmt::Result {
        let lenx = AlignedX::<u8>::array().len();

        for _ in 0..ascii.len().div_ceil(lenx) {
            let len = ascii.len().min(lenx);

            let bytes = ascii.collect_with(AlignedX::<u8>::array());

            let str = match str::from_utf8(&bytes[..len]) {
                Ok(val) => val,
                Err(_) => return Err(std::fmt::Error),
            };

            fmt.write_str(str)?;
        }

        Ok(())
    }

    #[inline]
    const fn ascii<T: Copy>(default: T, slice: &[(usize, T)]) -> Aligned<[T; 256]> {
        let mut idx = 0;
        let mut res = [default; 256];

        while idx < slice.len() {
            let (i, x) = slice[idx];

            res[i] = x;
            idx += 1;
        }

        Aligned(res)
    }
}

/// Aligned to approximate architecture cacheline size type.
///
/// Implements (conditionally) all standard Rust traits and operations of
/// `Std-kind` and `Nd-kind` if underlying type supports it.
///
/// | Architecture | Alignment |
/// | ------------ | --------- |
/// | **x86-32**   | 64 bytes  |
/// | **x86-64**   | 64 bytes  |
/// | **arm32**    | 64 bytes  |
/// | **arm64**    | 64 bytes  |
/// | **riscv32**  | 64 bytes  |
/// | **riscv64**  | 64 bytes  |
/// | **wasm32**   | 64 bytes  |
/// | **wasm64**   | 64 bytes  |
///
/// # Examples
///
/// ```rust
/// # use std::mem::align_of;
/// # use ndarch::*;
/// #[cfg(target_arch = "x86")]
/// assert_eq!(align_of::<Aligned::<usize>>(), 64);
///
/// #[cfg(target_arch = "x86_64")]
/// assert_eq!(align_of::<Aligned::<usize>>(), 64);
///
/// assert_eq!(Aligned(1).eq(&Aligned(2)), 1.eq(&2));
/// assert_eq!(Aligned(1).cmp(&Aligned(2)), 1.cmp(&2));
///
/// assert_eq!(format!("{:}", Aligned(1)), format!("{:}", 1));
/// assert_eq!(format!("{:b}", Aligned(1)), format!("{:b}", 1));
/// assert_eq!(format!("{:o}", Aligned(1)), format!("{:o}", 1));
/// assert_eq!(format!("{:x}", Aligned(1)), format!("{:x}", 1));
/// assert_eq!(format!("{:X}", Aligned(1)), format!("{:X}", 1));
///
/// assert_eq!((Aligned(1) + Aligned(2)), Aligned(1 + 2));
/// assert_eq!((Aligned(1) - Aligned(2)), Aligned(1 - 2));
/// assert_eq!((Aligned(1) * Aligned(2)), Aligned(1 * 2));
/// assert_eq!((Aligned(1) / Aligned(2)), Aligned(1 / 2));
/// ```
///
/// For more info, see [crate-level](crate) documentation.
#[rustfmt::skip]
#[ndfwd::std(self.0 with T)]
#[ndfwd::cmp(self.0 with T)]
#[ndfwd::fmt(self.0 with T)]
#[ndfwd::idx(self.0 with T)]
#[ndfwd::iter(self.0 with T)]
#[ndfwd::def(self.0 with T: AsWords)]
#[ndfwd::def(self.0 with T: AsWordsLen)]
#[ndfwd::def(self.0 with T: AsWordsRef where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsWordsMut where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayDynRef where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayDynMut where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayRef<W, L> where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayMut<W, L> where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: Rand)]
#[ndfwd::def(self.0 with T: codec::Encode where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: codec::Decode where Self: AsWords<Wx = T::Wx>)]
#[cfg_attr(target_arch = "x86",     repr(align(64)))]
#[cfg_attr(target_arch = "x86_64",  repr(align(64)))]
#[cfg_attr(target_arch = "arm",     repr(align(64)))]
#[cfg_attr(target_arch = "aarch64", repr(align(64)))]
#[cfg_attr(target_arch = "riscv32", repr(align(64)))]
#[cfg_attr(target_arch = "riscv64", repr(align(64)))]
#[cfg_attr(target_arch = "wasm32",  repr(align(64)))]
#[cfg_attr(target_arch = "wasm64",  repr(align(64)))]
#[derive(Debug, Default, Clone, Copy)]
pub struct Aligned<T>(pub T);

/// Aligned to 32-bytes type.
///
/// For more info, see [`Aligned`] and [crate-level](crate) documentation.
#[ndfwd::std(self.0 with T)]
#[ndfwd::cmp(self.0 with T)]
#[ndfwd::fmt(self.0 with T)]
#[ndfwd::idx(self.0 with T)]
#[ndfwd::iter(self.0 with T)]
#[ndfwd::def(self.0 with T: AsWords)]
#[ndfwd::def(self.0 with T: AsWordsLen)]
#[ndfwd::def(self.0 with T: AsWordsRef where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsWordsMut where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayDynRef where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayDynMut where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayRef<W, L> where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayMut<W, L> where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: Rand)]
#[ndfwd::def(self.0 with T: codec::Encode where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: codec::Decode where Self: AsWords<Wx = T::Wx>)]
#[repr(align(32))]
#[derive(Debug, Default, Clone, Copy)]
pub struct Aligned32<T>(pub T);

/// Aligned to 64-bytes type.
///
/// For more info, see [`Aligned`] and [crate-level](crate) documentation.
#[ndfwd::std(self.0 with T)]
#[ndfwd::cmp(self.0 with T)]
#[ndfwd::fmt(self.0 with T)]
#[ndfwd::idx(self.0 with T)]
#[ndfwd::iter(self.0 with T)]
#[ndfwd::def(self.0 with T: AsWords)]
#[ndfwd::def(self.0 with T: AsWordsLen)]
#[ndfwd::def(self.0 with T: AsWordsRef where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsWordsMut where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayDynRef where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayDynMut where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayRef<W, L> where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayMut<W, L> where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: Rand)]
#[ndfwd::def(self.0 with T: codec::Encode where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: codec::Decode where Self: AsWords<Wx = T::Wx>)]
#[repr(align(64))]
#[derive(Debug, Default, Clone, Copy)]
pub struct Aligned64<T>(pub T);

/// Aligned to 128-bytes type.
///
/// For more info, see [`Aligned`] and [crate-level](crate) documentation.
#[ndfwd::std(self.0 with T)]
#[ndfwd::cmp(self.0 with T)]
#[ndfwd::fmt(self.0 with T)]
#[ndfwd::idx(self.0 with T)]
#[ndfwd::iter(self.0 with T)]
#[ndfwd::def(self.0 with T: AsWords)]
#[ndfwd::def(self.0 with T: AsWordsLen)]
#[ndfwd::def(self.0 with T: AsWordsRef where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsWordsMut where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayDynRef where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayDynMut where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayRef<W, L> where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayMut<W, L> where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: Rand)]
#[ndfwd::def(self.0 with T: codec::Encode where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: codec::Decode where Self: AsWords<Wx = T::Wx>)]
#[repr(align(128))]
#[derive(Debug, Default, Clone, Copy)]
pub struct Aligned128<T>(pub T);

/// Aligned to architecture SIMD length type.
///
/// Implements (conditionally) all standard Rust traits and operations of
/// `Std-kind` and `Nd-kind` if underlying type supports it.
///
/// | Architecture | Feature     | Alignment |
/// | ------------ | ----------- | --------- |
/// | **x86-64**   | **SSE**     | 16 bytes  |
/// | **x86-64**   | **AVX**     | 16 bytes  |
/// | **x86-64**   | **AVX2**    | 32 bytes  |
/// | **x86-64**   | **AVX512**  | 64 bytes  |
/// | **ARM**      | **Neon**    | 16 bytes  |
/// | **WASM**     | **SIMD128** | 16 bytes  |
/// | **Any**      | None        | 16 bytes  |
///
/// For more info, see [`Aligned`] and [crate-level](crate) documentation.
#[rustfmt::skip]
#[ndfwd::std(self.0 with T)]
#[ndfwd::cmp(self.0 with T)]
#[ndfwd::fmt(self.0 with T)]
#[ndfwd::idx(self.0 with T)]
#[ndfwd::iter(self.0 with T)]
#[ndfwd::def(self.0 with T: AsWords)]
#[ndfwd::def(self.0 with T: AsWordsLen)]
#[ndfwd::def(self.0 with T: AsWordsRef where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsWordsMut where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayDynRef where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayDynMut where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayRef<W, L> where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayMut<W, L> where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: Rand)]
#[ndfwd::def(self.0 with T: codec::Encode where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: codec::Decode where Self: AsWords<Wx = T::Wx>)]
#[cfg_attr(all(any(
    target_feature = "sse",
    target_feature = "avx",
    target_feature = "neon",
    target_feature = "simd128",
), not(any(
    target_feature = "avx2",
    target_feature = "avx512f",
))), repr(align(16)))]
#[cfg_attr(all(any(
    target_feature = "avx2",
), not(any(
    target_feature = "avx512f",
    target_feature = "neon",
    target_feature = "simd128",
))), repr(align(32)))]
#[cfg_attr(all(any(
    target_feature = "avx512f",
), not(any(
    target_feature = "neon",
    target_feature = "simd128",
))), repr(align(64)))]
#[cfg_attr(not(any(
    target_feature = "sse",
    target_feature = "avx",
    target_feature = "avx2",
    target_feature = "avx512f",
    target_feature = "neon",
    target_feature = "simd128",
)), repr(align(1)))]
#[derive(Debug, Default, Clone, Copy)]
pub struct AlignedSimd<T>(pub T);

/// Aligned to 4096-bytes type.
///
/// For more info, see [`Aligned`] and [crate-level](crate) documentation.
#[ndfwd::std(self.0 with T)]
#[ndfwd::cmp(self.0 with T)]
#[ndfwd::fmt(self.0 with T)]
#[ndfwd::idx(self.0 with T)]
#[ndfwd::iter(self.0 with T)]
#[ndfwd::def(self.0 with T: AsWords)]
#[ndfwd::def(self.0 with T: AsWordsLen)]
#[ndfwd::def(self.0 with T: AsWordsRef where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsWordsMut where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayDynRef where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayDynMut where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayRef<W, L> where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: AsArrayMut<W, L> where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: Rand)]
#[ndfwd::def(self.0 with T: codec::Encode where Self: AsWords<Wx = T::Wx>)]
#[ndfwd::def(self.0 with T: codec::Decode where Self: AsWords<Wx = T::Wx>)]
#[repr(align(4096))]
#[derive(Debug, Default, Clone, Copy)]
pub struct AlignedX<T>(pub T);

/// Opaque type.
///
/// Forwards no traits (except [`Debug`], [`Default`], [`Clone`], [`Copy`]).
///
/// For more info, see [crate-level](crate) documentation.
#[derive(Debug, Default, Clone, Copy)]
pub struct Opaque<T>(pub T);

#[allow(unused)]
trait NdForward {}

/// Array init.
pub trait ArrayInit {
    /// Array type.
    type Array;

    /// Array length.
    const LEN: usize;

    /// Array init.
    fn array() -> Self::Array;
}

/// Random.
#[ndfwd::decl]
pub trait Rand: Sized + Default + AsWordsRef + AsWordsMut {
    /// Creates random bytes.
    #[inline]
    #[cfg(feature = "rand")]
    #[ndfwd::as_into]
    fn rand<Rng: rand::Rng>(rng: &mut Rng) -> Self {
        let mut res = Self::default();

        rng.fill_bytes(res.as_words_mut());

        res
    }

    /// Creates random bytes with length.
    #[inline]
    #[cfg(feature = "rand")]
    #[ndfwd::as_into]
    fn rand_ext<Rng: rand::Rng>(rng: &mut Rng, len: usize) -> Self {
        if len == 0 {
            return Self::default();
        }

        let len = len.min(std::mem::size_of::<Self>());
        let idx = len.div_ceil(u8::BITS as usize) - 1;

        let shift = len % u8::BITS as usize;
        let mask = u8::MAX.unbounded_shr(u8::BITS - shift as u32);
        let bit = 1u8 << shift;

        let mut res = Self::default();

        let bytes = &mut res.as_words_mut()[..idx + 1];

        rng.fill_bytes(bytes);

        bytes[idx] &= mask;
        bytes[idx] |= bit;

        res
    }
}

impl<T> From<T> for Aligned<T> {
    #[inline]
    fn from(value: T) -> Self {
        Self(value)
    }
}

impl<T> From<T> for Aligned32<T> {
    #[inline]
    fn from(value: T) -> Self {
        Self(value)
    }
}

impl<T> From<T> for Aligned64<T> {
    #[inline]
    fn from(value: T) -> Self {
        Self(value)
    }
}

impl<T> From<T> for Aligned128<T> {
    #[inline]
    fn from(value: T) -> Self {
        Self(value)
    }
}

impl<T> From<T> for AlignedSimd<T> {
    #[inline]
    fn from(value: T) -> Self {
        Self(value)
    }
}

impl<T> From<T> for AlignedX<T> {
    #[inline]
    fn from(value: T) -> Self {
        Self(value)
    }
}

impl<U, V: NdxFrom<U, ()>> NdxFrom<U, ()> for Aligned<V> {
    #[inline]
    fn ndx_from(value: U, _: ()) -> Self {
        Self(V::ndx_from(value, ()))
    }
}

impl<U, V: NdxFrom<U, ()>> NdxFrom<U, ()> for Aligned32<V> {
    #[inline]
    fn ndx_from(value: U, _: ()) -> Self {
        Self(V::ndx_from(value, ()))
    }
}

impl<U, V: NdxFrom<U, ()>> NdxFrom<U, ()> for Aligned64<V> {
    #[inline]
    fn ndx_from(value: U, _: ()) -> Self {
        Self(V::ndx_from(value, ()))
    }
}

impl<U, V: NdxFrom<U, ()>> NdxFrom<U, ()> for Aligned128<V> {
    #[inline]
    fn ndx_from(value: U, _: ()) -> Self {
        Self(V::ndx_from(value, ()))
    }
}

impl<U, V: NdxFrom<U, ()>> NdxFrom<U, ()> for AlignedSimd<V> {
    #[inline]
    fn ndx_from(value: U, _: ()) -> Self {
        Self(V::ndx_from(value, ()))
    }
}

impl<U, V: NdxFrom<U, ()>> NdxFrom<U, ()> for AlignedX<V> {
    #[inline]
    fn ndx_from(value: U, _: ()) -> Self {
        Self(V::ndx_from(value, ()))
    }
}

ndops::auto! { @ndun <Value, T> (value: &Aligned    <Value>) -> Aligned    <T>, (Value) (T) (&value.0) }
ndops::auto! { @ndun <Value, T> (value: &Aligned32  <Value>) -> Aligned32  <T>, (Value) (T) (&value.0) }
ndops::auto! { @ndun <Value, T> (value: &Aligned64  <Value>) -> Aligned64  <T>, (Value) (T) (&value.0) }
ndops::auto! { @ndun <Value, T> (value: &Aligned128 <Value>) -> Aligned128 <T>, (Value) (T) (&value.0) }
ndops::auto! { @ndun <Value, T> (value: &AlignedSimd<Value>) -> AlignedSimd<T>, (Value) (T) (&value.0) }

ndops::auto! { @ndbin <Lhs, Rhs, T> (lhs: &Aligned    <Lhs>, rhs: &Aligned    <Rhs>) -> Aligned    <T>, (Lhs) (Rhs) (T) (&lhs.0) (&rhs.0) }
ndops::auto! { @ndbin <Lhs, Rhs, T> (lhs: &Aligned32  <Lhs>, rhs: &Aligned32  <Rhs>) -> Aligned32  <T>, (Lhs) (Rhs) (T) (&lhs.0) (&rhs.0) }
ndops::auto! { @ndbin <Lhs, Rhs, T> (lhs: &Aligned64  <Lhs>, rhs: &Aligned64  <Rhs>) -> Aligned64  <T>, (Lhs) (Rhs) (T) (&lhs.0) (&rhs.0) }
ndops::auto! { @ndbin <Lhs, Rhs, T> (lhs: &Aligned128 <Lhs>, rhs: &Aligned128 <Rhs>) -> Aligned128 <T>, (Lhs) (Rhs) (T) (&lhs.0) (&rhs.0) }
ndops::auto! { @ndbin <Lhs, Rhs, T> (lhs: &AlignedSimd<Lhs>, rhs: &AlignedSimd<Rhs>) -> AlignedSimd<T>, (Lhs) (Rhs) (T) (&lhs.0) (&rhs.0) }

ndops::auto! { @ndbin @shift <Lhs, Rhs, T> (lhs: &Aligned    <Lhs>, rhs: Rhs) -> Aligned    <T>, (Lhs) (Rhs) (T) (&lhs.0) (rhs) }
ndops::auto! { @ndbin @shift <Lhs, Rhs, T> (lhs: &Aligned32  <Lhs>, rhs: Rhs) -> Aligned32  <T>, (Lhs) (Rhs) (T) (&lhs.0) (rhs) }
ndops::auto! { @ndbin @shift <Lhs, Rhs, T> (lhs: &Aligned64  <Lhs>, rhs: Rhs) -> Aligned64  <T>, (Lhs) (Rhs) (T) (&lhs.0) (rhs) }
ndops::auto! { @ndbin @shift <Lhs, Rhs, T> (lhs: &Aligned128 <Lhs>, rhs: Rhs) -> Aligned128 <T>, (Lhs) (Rhs) (T) (&lhs.0) (rhs) }
ndops::auto! { @ndbin @shift <Lhs, Rhs, T> (lhs: &AlignedSimd<Lhs>, rhs: Rhs) -> AlignedSimd<T>, (Lhs) (Rhs) (T) (&lhs.0) (rhs) }

ndops::auto! { @ndmut <Lhs, Rhs> (lhs: &mut Aligned    <Lhs>, rhs: &Aligned    <Rhs>), (Lhs) (Rhs) (&mut lhs.0) (&rhs.0) }
ndops::auto! { @ndmut <Lhs, Rhs> (lhs: &mut Aligned32  <Lhs>, rhs: &Aligned32  <Rhs>), (Lhs) (Rhs) (&mut lhs.0) (&rhs.0) }
ndops::auto! { @ndmut <Lhs, Rhs> (lhs: &mut Aligned64  <Lhs>, rhs: &Aligned64  <Rhs>), (Lhs) (Rhs) (&mut lhs.0) (&rhs.0) }
ndops::auto! { @ndmut <Lhs, Rhs> (lhs: &mut Aligned128 <Lhs>, rhs: &Aligned128 <Rhs>), (Lhs) (Rhs) (&mut lhs.0) (&rhs.0) }
ndops::auto! { @ndmut <Lhs, Rhs> (lhs: &mut AlignedSimd<Lhs>, rhs: &AlignedSimd<Rhs>), (Lhs) (Rhs) (&mut lhs.0) (&rhs.0) }

ndops::auto! { @ndmut @shift <Lhs, Rhs> (lhs: &mut Aligned    <Lhs>, rhs: Rhs), (Lhs) (Rhs) (&mut lhs.0) (rhs) }
ndops::auto! { @ndmut @shift <Lhs, Rhs> (lhs: &mut Aligned32  <Lhs>, rhs: Rhs), (Lhs) (Rhs) (&mut lhs.0) (rhs) }
ndops::auto! { @ndmut @shift <Lhs, Rhs> (lhs: &mut Aligned64  <Lhs>, rhs: Rhs), (Lhs) (Rhs) (&mut lhs.0) (rhs) }
ndops::auto! { @ndmut @shift <Lhs, Rhs> (lhs: &mut Aligned128 <Lhs>, rhs: Rhs), (Lhs) (Rhs) (&mut lhs.0) (rhs) }
ndops::auto! { @ndmut @shift <Lhs, Rhs> (lhs: &mut AlignedSimd<Lhs>, rhs: Rhs), (Lhs) (Rhs) (&mut lhs.0) (rhs) }

ndops::auto! { @stdun <Value, T> (*value: &Aligned    <Value>) -> Aligned    <T>, (Value) (T) (&value.0) }
ndops::auto! { @stdun <Value, T> (*value: &Aligned32  <Value>) -> Aligned32  <T>, (Value) (T) (&value.0) }
ndops::auto! { @stdun <Value, T> (*value: &Aligned64  <Value>) -> Aligned64  <T>, (Value) (T) (&value.0) }
ndops::auto! { @stdun <Value, T> (*value: &Aligned128 <Value>) -> Aligned128 <T>, (Value) (T) (&value.0) }
ndops::auto! { @stdun <Value, T> (*value: &AlignedSimd<Value>) -> AlignedSimd<T>, (Value) (T) (&value.0) }

ndops::auto! { @stdbin <Lhs, Rhs, T> (*lhs: &Aligned    <Lhs>, *rhs: &Aligned    <Rhs>) -> Aligned    <T>, (Lhs) (Rhs) (T) (&lhs.0) (&rhs.0) }
ndops::auto! { @stdbin <Lhs, Rhs, T> (*lhs: &Aligned32  <Lhs>, *rhs: &Aligned32  <Rhs>) -> Aligned32  <T>, (Lhs) (Rhs) (T) (&lhs.0) (&rhs.0) }
ndops::auto! { @stdbin <Lhs, Rhs, T> (*lhs: &Aligned64  <Lhs>, *rhs: &Aligned64  <Rhs>) -> Aligned64  <T>, (Lhs) (Rhs) (T) (&lhs.0) (&rhs.0) }
ndops::auto! { @stdbin <Lhs, Rhs, T> (*lhs: &Aligned128 <Lhs>, *rhs: &Aligned128 <Rhs>) -> Aligned128 <T>, (Lhs) (Rhs) (T) (&lhs.0) (&rhs.0) }
ndops::auto! { @stdbin <Lhs, Rhs, T> (*lhs: &AlignedSimd<Lhs>, *rhs: &AlignedSimd<Rhs>) -> AlignedSimd<T>, (Lhs) (Rhs) (T) (&lhs.0) (&rhs.0) }

ndops::auto! { @stdbin @shift <Lhs, Rhs, T> (*lhs: &Aligned    <Lhs>, rhs: Rhs) -> Aligned    <T>, (Lhs) (Rhs) (T) (&lhs.0) (rhs) }
ndops::auto! { @stdbin @shift <Lhs, Rhs, T> (*lhs: &Aligned32  <Lhs>, rhs: Rhs) -> Aligned32  <T>, (Lhs) (Rhs) (T) (&lhs.0) (rhs) }
ndops::auto! { @stdbin @shift <Lhs, Rhs, T> (*lhs: &Aligned64  <Lhs>, rhs: Rhs) -> Aligned64  <T>, (Lhs) (Rhs) (T) (&lhs.0) (rhs) }
ndops::auto! { @stdbin @shift <Lhs, Rhs, T> (*lhs: &Aligned128 <Lhs>, rhs: Rhs) -> Aligned128 <T>, (Lhs) (Rhs) (T) (&lhs.0) (rhs) }
ndops::auto! { @stdbin @shift <Lhs, Rhs, T> (*lhs: &AlignedSimd<Lhs>, rhs: Rhs) -> AlignedSimd<T>, (Lhs) (Rhs) (T) (&lhs.0) (rhs) }

ndops::auto! { @stdmut <Lhs, Rhs> (lhs: &mut Aligned    <Lhs>, *rhs: &Aligned    <Rhs>), (Lhs) (Rhs) (&mut lhs.0) (&rhs.0) }
ndops::auto! { @stdmut <Lhs, Rhs> (lhs: &mut Aligned32  <Lhs>, *rhs: &Aligned32  <Rhs>), (Lhs) (Rhs) (&mut lhs.0) (&rhs.0) }
ndops::auto! { @stdmut <Lhs, Rhs> (lhs: &mut Aligned64  <Lhs>, *rhs: &Aligned64  <Rhs>), (Lhs) (Rhs) (&mut lhs.0) (&rhs.0) }
ndops::auto! { @stdmut <Lhs, Rhs> (lhs: &mut Aligned128 <Lhs>, *rhs: &Aligned128 <Rhs>), (Lhs) (Rhs) (&mut lhs.0) (&rhs.0) }
ndops::auto! { @stdmut <Lhs, Rhs> (lhs: &mut AlignedSimd<Lhs>, *rhs: &AlignedSimd<Rhs>), (Lhs) (Rhs) (&mut lhs.0) (&rhs.0) }

ndops::auto! { @stdmut @shift <Lhs, Rhs> (lhs: &mut Aligned    <Lhs>, rhs: Rhs), (Lhs) (Rhs) (&mut lhs.0) (rhs) }
ndops::auto! { @stdmut @shift <Lhs, Rhs> (lhs: &mut Aligned32  <Lhs>, rhs: Rhs), (Lhs) (Rhs) (&mut lhs.0) (rhs) }
ndops::auto! { @stdmut @shift <Lhs, Rhs> (lhs: &mut Aligned64  <Lhs>, rhs: Rhs), (Lhs) (Rhs) (&mut lhs.0) (rhs) }
ndops::auto! { @stdmut @shift <Lhs, Rhs> (lhs: &mut Aligned128 <Lhs>, rhs: Rhs), (Lhs) (Rhs) (&mut lhs.0) (rhs) }
ndops::auto! { @stdmut @shift <Lhs, Rhs> (lhs: &mut AlignedSimd<Lhs>, rhs: Rhs), (Lhs) (Rhs) (&mut lhs.0) (rhs) }

aligned_impl!(Aligned     [i8, i16, i32, i64, i128, isize]);
aligned_impl!(Aligned     [u8, u16, u32, u64, u128, usize]);
aligned_impl!(Aligned32   [i8, i16, i32, i64, i128, isize]);
aligned_impl!(Aligned32   [u8, u16, u32, u64, u128, usize]);
aligned_impl!(Aligned64   [i8, i16, i32, i64, i128, isize]);
aligned_impl!(Aligned64   [u8, u16, u32, u64, u128, usize]);
aligned_impl!(Aligned128  [i8, i16, i32, i64, i128, isize]);
aligned_impl!(Aligned128  [u8, u16, u32, u64, u128, usize]);
aligned_impl!(AlignedSimd [i8, i16, i32, i64, i128, isize]);
aligned_impl!(AlignedSimd [u8, u16, u32, u64, u128, usize]);
aligned_impl!(AlignedX    [i8, i16, i32, i64, i128, isize]);
aligned_impl!(AlignedX    [u8, u16, u32, u64, u128, usize]);

as_words_impl!([i8, i16, i32, i64, i128, isize]);
as_words_impl!([u8, u16, u32, u64, u128, usize]);

#[ndfwd::def(self.0 with N: word::AsWords)]
#[ndfwd::def(self.0 with N: word::AsWordsLen)]
#[ndfwd::def(self.0 with N: word::AsWordsRef where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: word::AsWordsMut where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: word::AsArrayDynRef where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: word::AsArrayDynMut where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: Rand)]
impl<N> NdForward for Def<N> {}

#[ndfwd::def(self.0 with &'num N: word::AsWords)]
#[ndfwd::def(self.0 with &'num N: word::AsWordsLen)]
#[ndfwd::def(self.0 with &'num N: word::AsWordsRef where Self: AsWords<Wx = <&'num N as AsWords>::Wx>)]
#[ndfwd::def(self.0 with &'num N: word::AsWordsMut where Self: AsWords<Wx = <&'num N as AsWords>::Wx>)]
#[ndfwd::def(self.0 with &'num N: word::AsArrayDynRef where Self: AsWords<Wx = <&'num N as AsWords>::Wx>)]
#[ndfwd::def(self.0 with &'num N: word::AsArrayDynMut where Self: AsWords<Wx = <&'num N as AsWords>::Wx>)]
impl<'num, N> NdForward for Ref<'num, N> {}

#[ndfwd::def(self.0 with &'num mut N: word::AsWords)]
#[ndfwd::def(self.0 with &'num mut N: word::AsWordsLen)]
#[ndfwd::def(self.0 with &'num mut N: word::AsWordsRef where Self: AsWords<Wx = <&'num mut N as AsWords>::Wx>)]
#[ndfwd::def(self.0 with &'num mut N: word::AsWordsMut where Self: AsWords<Wx = <&'num mut N as AsWords>::Wx>)]
#[ndfwd::def(self.0 with &'num mut N: word::AsArrayDynRef where Self: AsWords<Wx = <&'num mut N as AsWords>::Wx>)]
#[ndfwd::def(self.0 with &'num mut N: word::AsArrayDynMut where Self: AsWords<Wx = <&'num mut N as AsWords>::Wx>)]
impl<'num, N> NdForward for Mut<'num, N> {}

#[ndfwd::def(self.0 with N: word::AsWords)]
#[ndfwd::def(self.0 with N: word::AsWordsLen)]
#[ndfwd::def(self.0 with N: word::AsWordsRef where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: word::AsWordsMut where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: word::AsArrayDynRef where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: word::AsArrayDynMut where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: Rand)]
impl<N> NdForward for Strict<N> {}

#[ndfwd::def(self.0 with N: word::AsWords)]
#[ndfwd::def(self.0 with N: word::AsWordsLen)]
#[ndfwd::def(self.0 with N: word::AsWordsRef where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: word::AsWordsMut where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: word::AsArrayDynRef where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: word::AsArrayDynMut where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: Rand)]
impl<N> NdForward for Wrapping<N> {}

#[ndfwd::def(self.0 with N: word::AsWords)]
#[ndfwd::def(self.0 with N: word::AsWordsLen)]
#[ndfwd::def(self.0 with N: word::AsWordsRef where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: word::AsWordsMut where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: word::AsArrayDynRef where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: word::AsArrayDynMut where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: Rand)]
impl<N> NdForward for Saturating<N> {}

#[ndfwd::def(self.0 with N: word::AsWords)]
#[ndfwd::def(self.0 with N: word::AsWordsLen)]
#[ndfwd::def(self.0 with N: word::AsWordsRef where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: word::AsWordsMut where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: word::AsArrayDynRef where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: word::AsArrayDynMut where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: Rand)]
impl<N> NdForward for Unbounded<N> {}

#[ndfwd::def(self.0 with N: word::AsWords)]
#[ndfwd::def(self.0 with N: word::AsWordsLen)]
#[ndfwd::def(self.0 with N: word::AsWordsRef where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: word::AsWordsMut where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: word::AsArrayDynRef where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: word::AsArrayDynMut where Self: AsWords<Wx = N::Wx>)]
#[ndfwd::def(self.0 with N: Rand)]
impl<N> NdForward for Relaxed<N> {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[allow(clippy::unnecessary_cast)]
    fn std() {
        ndassert::check! { (val in ndassert::range!(i64, 60)) [
            Aligned(Box::new(val)).as_ref() == &val,
            Aligned(Box::new(val)).as_mut() == &val,
        ] }
    }

    #[test]
    #[allow(clippy::unnecessary_cast)]
    fn fmt_signed() {
        ndassert::check! { @eq (val in ndassert::range!(i64, 52)) [
            (format!("{:}",   Aligned(val)), format!("{:}",   val)),
            (format!("{:b}",  Aligned(val)), format!("{:b}",  val)),
            (format!("{:o}",  Aligned(val)), format!("{:o}",  val)),
            (format!("{:x}",  Aligned(val)), format!("{:x}",  val)),
            (format!("{:X}",  Aligned(val)), format!("{:X}",  val)),
            (format!("{:#}",  Aligned(val)), format!("{:#}",  val)),
            (format!("{:#b}", Aligned(val)), format!("{:#b}", val)),
            (format!("{:#o}", Aligned(val)), format!("{:#o}", val)),
            (format!("{:#x}", Aligned(val)), format!("{:#x}", val)),
            (format!("{:#X}", Aligned(val)), format!("{:#X}", val)),
        ] }
    }

    #[test]
    #[allow(clippy::unnecessary_cast)]
    fn fmt_unsigned() {
        ndassert::check! { @eq (val in ndassert::range!(u64, 52)) [
            (format!("{:}",   Aligned(val)), format!("{:}",   val)),
            (format!("{:b}",  Aligned(val)), format!("{:b}",  val)),
            (format!("{:o}",  Aligned(val)), format!("{:o}",  val)),
            (format!("{:x}",  Aligned(val)), format!("{:x}",  val)),
            (format!("{:X}",  Aligned(val)), format!("{:X}",  val)),
            (format!("{:#}",  Aligned(val)), format!("{:#}",  val)),
            (format!("{:#b}", Aligned(val)), format!("{:#b}", val)),
            (format!("{:#o}", Aligned(val)), format!("{:#o}", val)),
            (format!("{:#x}", Aligned(val)), format!("{:#x}", val)),
            (format!("{:#X}", Aligned(val)), format!("{:#X}", val)),
        ] }
    }

    #[test]
    fn cmp_signed() {
        ndassert::check! { @eq (
            lhs in ndassert::range!(i64, 56),
            rhs in ndassert::range!(i64, 56),
        ) [
            (Aligned(lhs).eq (&Aligned(rhs)), lhs.eq (&rhs)),
            (Aligned(lhs).cmp(&Aligned(rhs)), lhs.cmp(&rhs)),
        ] }
    }

    #[test]
    fn cmp_unsigned() {
        ndassert::check! { @eq (
            lhs in ndassert::range!(u64, 56),
            rhs in ndassert::range!(u64, 56),
        ) [
            (Aligned(lhs).eq (&Aligned(rhs)), lhs.eq (&rhs)),
            (Aligned(lhs).cmp(&Aligned(rhs)), lhs.cmp(&rhs)),
        ] }
    }

    #[test]
    fn ops_signed() {
        ndassert::check! { @eq (
            lhs in ndassert::range!(i64, 60, 0),
            rhs in ndassert::range!(i64, 60, 1),
        ) [
            ndassert::catch!(Aligned(lhs) + Aligned(rhs), Aligned(lhs + rhs)),
            ndassert::catch!(Aligned(lhs) - Aligned(rhs), Aligned(lhs - rhs)),
            ndassert::catch!(Aligned(lhs) * Aligned(rhs), Aligned(lhs * rhs)),
            ndassert::catch!(Aligned(lhs) / Aligned(rhs), Aligned(lhs / rhs)),
            ndassert::catch!(Aligned(lhs) % Aligned(rhs), Aligned(lhs % rhs)),

            (Aligned(lhs) | Aligned(rhs), Aligned(lhs | rhs)),
            (Aligned(lhs) & Aligned(rhs), Aligned(lhs & rhs)),
            (Aligned(lhs) ^ Aligned(rhs), Aligned(lhs ^ rhs)),

            ndassert::catch!({ let mut val = Aligned(lhs); val += Aligned(rhs); val }, Aligned(lhs + rhs)),
            ndassert::catch!({ let mut val = Aligned(lhs); val -= Aligned(rhs); val }, Aligned(lhs - rhs)),
            ndassert::catch!({ let mut val = Aligned(lhs); val *= Aligned(rhs); val }, Aligned(lhs * rhs)),
            ndassert::catch!({ let mut val = Aligned(lhs); val /= Aligned(rhs); val }, Aligned(lhs / rhs)),
            ndassert::catch!({ let mut val = Aligned(lhs); val %= Aligned(rhs); val }, Aligned(lhs % rhs)),

            ({ let mut val = Aligned(lhs); val |= Aligned(rhs); val }, Aligned(lhs | rhs)),
            ({ let mut val = Aligned(lhs); val &= Aligned(rhs); val }, Aligned(lhs & rhs)),
            ({ let mut val = Aligned(lhs); val ^= Aligned(rhs); val }, Aligned(lhs ^ rhs)),
        ] }
    }

    #[test]
    fn ops_unsigned() {
        ndassert::check! { @eq (
            lhs in ndassert::range!(u64, 60, 0),
            rhs in ndassert::range!(u64, 60, 1),
        ) [
            ndassert::catch!(Aligned(lhs) + Aligned(rhs), Aligned(lhs + rhs)),
            ndassert::catch!(Aligned(lhs) - Aligned(rhs), Aligned(lhs - rhs)),
            ndassert::catch!(Aligned(lhs) * Aligned(rhs), Aligned(lhs * rhs)),
            ndassert::catch!(Aligned(lhs) / Aligned(rhs), Aligned(lhs / rhs)),
            ndassert::catch!(Aligned(lhs) % Aligned(rhs), Aligned(lhs % rhs)),

            (Aligned(lhs) | Aligned(rhs), Aligned(lhs | rhs)),
            (Aligned(lhs) & Aligned(rhs), Aligned(lhs & rhs)),
            (Aligned(lhs) ^ Aligned(rhs), Aligned(lhs ^ rhs)),

            ndassert::catch!({ let mut val = Aligned(lhs); val += Aligned(rhs); val }, Aligned(lhs + rhs)),
            ndassert::catch!({ let mut val = Aligned(lhs); val -= Aligned(rhs); val }, Aligned(lhs - rhs)),
            ndassert::catch!({ let mut val = Aligned(lhs); val *= Aligned(rhs); val }, Aligned(lhs * rhs)),
            ndassert::catch!({ let mut val = Aligned(lhs); val /= Aligned(rhs); val }, Aligned(lhs / rhs)),
            ndassert::catch!({ let mut val = Aligned(lhs); val %= Aligned(rhs); val }, Aligned(lhs % rhs)),

            ({ let mut val = Aligned(lhs); val |= Aligned(rhs); val }, Aligned(lhs | rhs)),
            ({ let mut val = Aligned(lhs); val &= Aligned(rhs); val }, Aligned(lhs & rhs)),
            ({ let mut val = Aligned(lhs); val ^= Aligned(rhs); val }, Aligned(lhs ^ rhs)),
        ] }
    }

    #[test]
    fn ops_shift_signed() {
        ndassert::check! { @eq (
            lhs in ndassert::range!(i64, 60),
            rhs in 0..96,
        ) [
            ndassert::catch!(Aligned(lhs) << rhs, Aligned(lhs << rhs)),
            ndassert::catch!(Aligned(lhs) >> rhs, Aligned(lhs >> rhs)),

            ndassert::catch!({ let mut val = Aligned(lhs); val <<= rhs; val }, Aligned(lhs << rhs)),
            ndassert::catch!({ let mut val = Aligned(lhs); val >>= rhs; val }, Aligned(lhs >> rhs)),
        ] }
    }

    #[test]
    fn ops_shift_unsigned() {
        ndassert::check! { @eq (
            lhs in ndassert::range!(u64, 60),
            rhs in 0..96,
        ) [
            ndassert::catch!(Aligned(lhs) << rhs, Aligned(lhs << rhs)),
            ndassert::catch!(Aligned(lhs) >> rhs, Aligned(lhs >> rhs)),

            ndassert::catch!({ let mut val = Aligned(lhs); val <<= rhs; val }, Aligned(lhs << rhs)),
            ndassert::catch!({ let mut val = Aligned(lhs); val >>= rhs; val }, Aligned(lhs >> rhs)),
        ] }
    }

    #[test]
    fn encode() {
        ndassert::check! { (
            val in ndassert::range!(u64, 48, 0),
        ) [
            ndassert::iter!(val.encoded::<Bin>(), format!("{:b}", val).bytes().rev()),
            ndassert::iter!(val.encoded::<Oct>(), format!("{:o}", val).bytes().rev()),
            ndassert::iter!(val.encoded::<Hex>(), format!("{:X}", val).bytes().rev()),
        ] }

        ndassert::check! { (
            val in ndassert::range!(u64, 48, 0),
        ) [
            ndassert::iter!(Aligned(val).encoded::<Bin>(), format!("{:b}", val).bytes().rev()),
            ndassert::iter!(Aligned(val).encoded::<Oct>(), format!("{:o}", val).bytes().rev()),
            ndassert::iter!(Aligned(val).encoded::<Hex>(), format!("{:X}", val).bytes().rev()),
        ] }
    }

    #[test]
    fn decode() {
        ndassert::check! { @eq (
            val in ndassert::range!(u64, 48, 0),
        ) [
            (0u64.decoded::<Bin>(val.encoded::<Bin>()), val),
            (0u64.decoded::<Oct>(val.encoded::<Oct>()), val),
            (0u64.decoded::<Hex>(val.encoded::<Hex>()), val),
            (0u64.decoded::<X64>(val.encoded::<X64>()), val),
        ] }

        ndassert::check! { @eq (
            val in ndassert::range!(u64, 48, 0),
        ) [
            (Aligned(0u64).decoded::<Bin>(Aligned(val).encoded::<Bin>()), Aligned(val)),
            (Aligned(0u64).decoded::<Oct>(Aligned(val).encoded::<Oct>()), Aligned(val)),
            (Aligned(0u64).decoded::<Hex>(Aligned(val).encoded::<Hex>()), Aligned(val)),
            (Aligned(0u64).decoded::<X64>(Aligned(val).encoded::<X64>()), Aligned(val)),
        ] }
    }
}
