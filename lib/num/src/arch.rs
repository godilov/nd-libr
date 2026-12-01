// #[ndfwd::def(self.0 with T: crate::NumFn)]
// #[ndfwd::def(self.0 with T: crate::Num)]
// #[ndfwd::def(self.0 with T: crate::NumExt)]
// #[ndfwd::def(self.0 with T: crate::NumSigned)]
// #[ndfwd::def(self.0 with T: crate::NumSignedCt)]
// #[ndfwd::def(self.0 with T: crate::NumUnsigned)]
// #[ndfwd::def(self.0 with T: crate::NumUnsignedCt)]
// #[ndfwd::def(self.0 with T: crate::NumBinary)]
// #[ndfwd::def(self.0 with T: crate::NumCt)]
// #[ndfwd::def(self.0 with T: crate::NumExtCt)]
// #[ndfwd::def(self.0 with T: crate::NdPow)]
// #[ndfwd::def(self.0 with T: crate::NdGcd)]
// #[ndfwd::def(self.0 with T: crate::NdGcdChecked)]
// #[ndfwd::def(self.0 with T: crate::Zero { const ZERO: Self = Self(T::ZERO); })]
// #[ndfwd::def(self.0 with T: crate::One { const ONE: Self = Self(T::ONE); })]
// #[ndfwd::def(self.0 with T: crate::Min { const MIN: Self = Self(T::MIN); })]
// #[ndfwd::def(self.0 with T: crate::Max { const MAX: Self = Self(T::MAX); })]
// #[ndfwd::def(self.0 with T: crate::IsZeroCt)]
// #[ndfwd::def(self.0 with T: crate::IsOneCt)]
// #[ndfwd::def(self.0 with T: crate::IsPosCt)]
// #[ndfwd::def(self.0 with T: crate::IsNegCt)]
// #[ndfwd::def(self.0 with T: crate::EqCt)]
// #[ndfwd::def(self.0 with T: crate::LtCt)]
// #[ndfwd::def(self.0 with T: crate::GtCt)]
// #[ndfwd::def(self.0 with T: crate::LeCt)]
// #[ndfwd::def(self.0 with T: crate::GeCt)]
// #[ndfwd::def(self.0 with T: crate::SignCt)]
// #[ndfwd::def(self.0 with T: crate::CmpCt)]
// #[ndfwd::def(self.0 with T: crate::MinCt)]
// #[ndfwd::def(self.0 with T: crate::MaxCt)]
// #[ndfwd::def(self.0 with T: crate::PosxCt)]
// #[ndfwd::def(self.0 with T: crate::NegxCt)]
// #[ndfwd::def(self.0 with T: crate::SelectCt)]
// #[ndfwd::def(self.0 with T: crate::PowCt)]

// #[cfg(test)]
// mod tests {
//     use super::*;
//
//     mod ops {
//         use crate::{
//             arch::Aligned,
//             long::alias::{S64, U64},
//             *,
//         };
//
//         #[test]
//         fn cmp_ct() {
//             #![allow(clippy::absurd_extreme_comparisons)]
//             #![allow(unused_comparisons)]
//
//             ndassert::check! { @eq (
//                 lhs in ndassert::range!(i64, 56, 0).map(Aligned),
//                 rhs in ndassert::range!(i64, 56, 1).map(Aligned),
//             ) [
//                 (lhs.eq_ct(&rhs),  MaskCt::MAX * (lhs == rhs) as MaskCt),
//                 (lhs.cmp_ct(&rhs), lhs.0.cmp(&rhs.0) as RelCt),
//                 (lhs.sign_ct(),    lhs.0.cmp(&0)     as RelCt),
//
//                 (lhs.is_zero_ct(), MaskCt::MAX * (lhs.0 == 0) as MaskCt),
//                 (lhs.is_one_ct(),  MaskCt::MAX * (lhs.0 == 1) as MaskCt),
//                 (lhs.is_pos_ct(),  MaskCt::MAX * (lhs.0 >  0) as MaskCt),
//                 (lhs.is_neg_ct(),  MaskCt::MAX * (lhs.0 <  0) as MaskCt),
//                 (lhs.lt_ct(&rhs),  MaskCt::MAX * (lhs <  rhs) as MaskCt),
//                 (lhs.gt_ct(&rhs),  MaskCt::MAX * (lhs >  rhs) as MaskCt),
//                 (lhs.le_ct(&rhs),  MaskCt::MAX * (lhs <= rhs) as MaskCt),
//                 (lhs.ge_ct(&rhs),  MaskCt::MAX * (lhs >= rhs) as MaskCt),
//                 (lhs.min_ct(&rhs), Aligned(lhs.0.min(rhs.0))),
//                 (lhs.max_ct(&rhs), Aligned(lhs.0.max(rhs.0))),
//                 (lhs.posx_ct(),    Aligned(lhs.0.wrapping_abs())),
//                 (lhs.negx_ct(),    Aligned(lhs.0.wrapping_abs().wrapping_neg())),
//             ] }
//
//             ndassert::check! { @eq (
//                 lhs in ndassert::range!(u64, 56, 0).map(Aligned),
//                 rhs in ndassert::range!(u64, 56, 1).map(Aligned),
//             ) [
//                 (lhs.eq_ct(&rhs),  MaskCt::MAX * (lhs == rhs) as MaskCt),
//                 (lhs.cmp_ct(&rhs), lhs.0.cmp(&rhs.0) as RelCt),
//                 (lhs.sign_ct(),    lhs.0.cmp(&0)     as RelCt),
//
//                 (lhs.is_zero_ct(), MaskCt::MAX * (lhs.0 == 0) as MaskCt),
//                 (lhs.is_one_ct(),  MaskCt::MAX * (lhs.0 == 1) as MaskCt),
//                 (lhs.is_pos_ct(),  MaskCt::MAX * (lhs.0 >  0) as MaskCt),
//                 (lhs.is_neg_ct(),  MaskCt::MAX * (lhs.0 <  0) as MaskCt),
//                 (lhs.lt_ct(&rhs),  MaskCt::MAX * (lhs <  rhs) as MaskCt),
//                 (lhs.gt_ct(&rhs),  MaskCt::MAX * (lhs >  rhs) as MaskCt),
//                 (lhs.le_ct(&rhs),  MaskCt::MAX * (lhs <= rhs) as MaskCt),
//                 (lhs.ge_ct(&rhs),  MaskCt::MAX * (lhs >= rhs) as MaskCt),
//                 (lhs.min_ct(&rhs), Aligned(lhs.0.min(rhs.0))),
//                 (lhs.max_ct(&rhs), Aligned(lhs.0.max(rhs.0))),
//             ] }
//         }
//
//         #[test]
//         fn long() {
//             ndassert::check! { @eq (
//                 lhs in ndassert::range!(i64, 60, 0).map(S64::from),
//                 rhs in ndassert::range!(i64, 60, 1).map(S64::from),
//             ) [
//                 ndassert::catch!(Aligned(lhs) + Aligned(rhs), Aligned(lhs + rhs)),
//                 ndassert::catch!(Aligned(lhs) - Aligned(rhs), Aligned(lhs - rhs)),
//                 ndassert::catch!(Aligned(lhs) * Aligned(rhs), Aligned(lhs * rhs)),
//                 ndassert::catch!(Aligned(lhs) / Aligned(rhs), Aligned(lhs / rhs)),
//                 ndassert::catch!(Aligned(lhs) % Aligned(rhs), Aligned(lhs % rhs)),
//
//                 (Aligned(lhs) | Aligned(rhs), Aligned(lhs | rhs)),
//                 (Aligned(lhs) & Aligned(rhs), Aligned(lhs & rhs)),
//                 (Aligned(lhs) ^ Aligned(rhs), Aligned(lhs ^ rhs)),
//
//                 ndassert::catch!({ let mut val = Aligned(lhs); val += Aligned(rhs); val }, Aligned(lhs + rhs)),
//                 ndassert::catch!({ let mut val = Aligned(lhs); val -= Aligned(rhs); val }, Aligned(lhs - rhs)),
//                 ndassert::catch!({ let mut val = Aligned(lhs); val *= Aligned(rhs); val }, Aligned(lhs * rhs)),
//                 ndassert::catch!({ let mut val = Aligned(lhs); val /= Aligned(rhs); val }, Aligned(lhs / rhs)),
//                 ndassert::catch!({ let mut val = Aligned(lhs); val %= Aligned(rhs); val }, Aligned(lhs % rhs)),
//
//                 ({ let mut val = Aligned(lhs); val |= Aligned(rhs); val }, Aligned(lhs | rhs)),
//                 ({ let mut val = Aligned(lhs); val &= Aligned(rhs); val }, Aligned(lhs & rhs)),
//                 ({ let mut val = Aligned(lhs); val ^= Aligned(rhs); val }, Aligned(lhs ^ rhs)),
//             ] }
//
//             ndassert::check! { @eq (
//                 lhs in ndassert::range!(u64, 60, 0).map(U64::from),
//                 rhs in ndassert::range!(u64, 60, 1).map(U64::from),
//             ) [
//                 ndassert::catch!(Aligned(lhs) + Aligned(rhs), Aligned(lhs + rhs)),
//                 ndassert::catch!(Aligned(lhs) - Aligned(rhs), Aligned(lhs - rhs)),
//                 ndassert::catch!(Aligned(lhs) * Aligned(rhs), Aligned(lhs * rhs)),
//                 ndassert::catch!(Aligned(lhs) / Aligned(rhs), Aligned(lhs / rhs)),
//                 ndassert::catch!(Aligned(lhs) % Aligned(rhs), Aligned(lhs % rhs)),
//
//                 (Aligned(lhs) | Aligned(rhs), Aligned(lhs | rhs)),
//                 (Aligned(lhs) & Aligned(rhs), Aligned(lhs & rhs)),
//                 (Aligned(lhs) ^ Aligned(rhs), Aligned(lhs ^ rhs)),
//
//                 ndassert::catch!({ let mut val = Aligned(lhs); val += Aligned(rhs); val }, Aligned(lhs + rhs)),
//                 ndassert::catch!({ let mut val = Aligned(lhs); val -= Aligned(rhs); val }, Aligned(lhs - rhs)),
//                 ndassert::catch!({ let mut val = Aligned(lhs); val *= Aligned(rhs); val }, Aligned(lhs * rhs)),
//                 ndassert::catch!({ let mut val = Aligned(lhs); val /= Aligned(rhs); val }, Aligned(lhs / rhs)),
//                 ndassert::catch!({ let mut val = Aligned(lhs); val %= Aligned(rhs); val }, Aligned(lhs % rhs)),
//
//                 ({ let mut val = Aligned(lhs); val |= Aligned(rhs); val }, Aligned(lhs | rhs)),
//                 ({ let mut val = Aligned(lhs); val &= Aligned(rhs); val }, Aligned(lhs & rhs)),
//                 ({ let mut val = Aligned(lhs); val ^= Aligned(rhs); val }, Aligned(lhs ^ rhs)),
//             ] }
//         }
//
//         #[test]
//         fn single() {
//             ndassert::check! { @eq (
//                 lhs in ndassert::range!(i64, 60, 0).map(S64::from),
//                 rhs in ndassert::range!(i64, 60, 1),
//             ) [
//                 ndassert::catch!(Aligned(lhs) + Aligned(rhs), Aligned(lhs + rhs)),
//                 ndassert::catch!(Aligned(lhs) - Aligned(rhs), Aligned(lhs - rhs)),
//                 ndassert::catch!(Aligned(lhs) * Aligned(rhs), Aligned(lhs * rhs)),
//                 ndassert::catch!(Aligned(lhs) / Aligned(rhs), Aligned(lhs / rhs)),
//                 ndassert::catch!(Aligned(lhs) % Aligned(rhs), Aligned(lhs % rhs)),
//
//                 ndassert::catch!(Aligned(rhs) + Aligned(lhs), Aligned(rhs + lhs)),
//                 ndassert::catch!(Aligned(rhs) - Aligned(lhs), Aligned(rhs - lhs)),
//                 ndassert::catch!(Aligned(rhs) * Aligned(lhs), Aligned(rhs * lhs)),
//
//                 (Aligned(lhs) | Aligned(rhs), Aligned(lhs | rhs)),
//                 (Aligned(lhs) & Aligned(rhs), Aligned(lhs & rhs)),
//                 (Aligned(lhs) ^ Aligned(rhs), Aligned(lhs ^ rhs)),
//
//                 (Aligned(rhs) | Aligned(lhs), Aligned(rhs | lhs)),
//                 (Aligned(rhs) & Aligned(lhs), Aligned(rhs & lhs)),
//                 (Aligned(rhs) ^ Aligned(lhs), Aligned(rhs ^ lhs)),
//
//                 ndassert::catch!({ let mut val = Aligned(lhs); val += Aligned(rhs); val }, Aligned(lhs + rhs)),
//                 ndassert::catch!({ let mut val = Aligned(lhs); val -= Aligned(rhs); val }, Aligned(lhs - rhs)),
//                 ndassert::catch!({ let mut val = Aligned(lhs); val *= Aligned(rhs); val }, Aligned(lhs * rhs)),
//                 ndassert::catch!({ let mut val = Aligned(lhs); val /= Aligned(rhs); val }, Aligned(lhs / rhs)),
//                 ndassert::catch!({ let mut val = Aligned(lhs); val %= Aligned(rhs); val }, Aligned(lhs % rhs)),
//
//                 ({ let mut val = Aligned(lhs); val |= Aligned(rhs); val }, Aligned(lhs | rhs)),
//                 ({ let mut val = Aligned(lhs); val &= Aligned(rhs); val }, Aligned(lhs & rhs)),
//                 ({ let mut val = Aligned(lhs); val ^= Aligned(rhs); val }, Aligned(lhs ^ rhs)),
//             ] }
//
//             ndassert::check! { @eq (
//                 lhs in ndassert::range!(u64, 60, 0).map(U64::from),
//                 rhs in ndassert::range!(u64, 60, 1),
//             ) [
//                 ndassert::catch!(Aligned(lhs) + Aligned(rhs), Aligned(lhs + rhs)),
//                 ndassert::catch!(Aligned(lhs) - Aligned(rhs), Aligned(lhs - rhs)),
//                 ndassert::catch!(Aligned(lhs) * Aligned(rhs), Aligned(lhs * rhs)),
//                 ndassert::catch!(Aligned(lhs) / Aligned(rhs), Aligned(lhs / rhs)),
//                 ndassert::catch!(Aligned(lhs) % Aligned(rhs), Aligned(lhs % rhs)),
//
//                 ndassert::catch!(Aligned(rhs) + Aligned(lhs), Aligned(rhs + lhs)),
//                 ndassert::catch!(Aligned(rhs) - Aligned(lhs), Aligned(rhs - lhs)),
//                 ndassert::catch!(Aligned(rhs) * Aligned(lhs), Aligned(rhs * lhs)),
//
//                 (Aligned(lhs) | Aligned(rhs), Aligned(lhs | rhs)),
//                 (Aligned(lhs) & Aligned(rhs), Aligned(lhs & rhs)),
//                 (Aligned(lhs) ^ Aligned(rhs), Aligned(lhs ^ rhs)),
//
//                 (Aligned(rhs) | Aligned(lhs), Aligned(rhs | lhs)),
//                 (Aligned(rhs) & Aligned(lhs), Aligned(rhs & lhs)),
//                 (Aligned(rhs) ^ Aligned(lhs), Aligned(rhs ^ lhs)),
//
//                 ndassert::catch!({ let mut val = Aligned(lhs); val += Aligned(rhs); val }, Aligned(lhs + rhs)),
//                 ndassert::catch!({ let mut val = Aligned(lhs); val -= Aligned(rhs); val }, Aligned(lhs - rhs)),
//                 ndassert::catch!({ let mut val = Aligned(lhs); val *= Aligned(rhs); val }, Aligned(lhs * rhs)),
//                 ndassert::catch!({ let mut val = Aligned(lhs); val /= Aligned(rhs); val }, Aligned(lhs / rhs)),
//                 ndassert::catch!({ let mut val = Aligned(lhs); val %= Aligned(rhs); val }, Aligned(lhs % rhs)),
//
//                 ({ let mut val = Aligned(lhs); val |= Aligned(rhs); val }, Aligned(lhs | rhs)),
//                 ({ let mut val = Aligned(lhs); val &= Aligned(rhs); val }, Aligned(lhs & rhs)),
//                 ({ let mut val = Aligned(lhs); val ^= Aligned(rhs); val }, Aligned(lhs ^ rhs)),
//             ] }
//         }
//
//         #[test]
//         fn shift() {
//             ndassert::check! { @eq (
//                 lhs in ndassert::range!(i64, 60).map(S64::from),
//                 rhs in 0..96,
//             ) [
//                 ndassert::catch!(Aligned(lhs) << rhs, Aligned(lhs << rhs)),
//                 ndassert::catch!(Aligned(lhs) >> rhs, Aligned(lhs >> rhs)),
//
//                 ndassert::catch!({ let mut val = Aligned(lhs); val <<= rhs; val }, Aligned(lhs << rhs)),
//                 ndassert::catch!({ let mut val = Aligned(lhs); val >>= rhs; val }, Aligned(lhs >> rhs)),
//             ] }
//
//             ndassert::check! { @eq (
//                 lhs in ndassert::range!(u64, 60).map(U64::from),
//                 rhs in 0..96,
//             ) [
//                 ndassert::catch!(Aligned(lhs) << rhs, Aligned(lhs << rhs)),
//                 ndassert::catch!(Aligned(lhs) >> rhs, Aligned(lhs >> rhs)),
//
//                 ndassert::catch!({ let mut val = Aligned(lhs); val <<= rhs; val }, Aligned(lhs << rhs)),
//                 ndassert::catch!({ let mut val = Aligned(lhs); val >>= rhs; val }, Aligned(lhs >> rhs)),
//             ] }
//         }
//     }
// }
