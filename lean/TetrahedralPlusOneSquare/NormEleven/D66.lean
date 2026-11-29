import TetrahedralPlusOneSquare.NormEleven.Reduction
import TetrahedralPlusOneSquare.NormEleven.PositiveOrbitData
import TetrahedralPlusOneSquare.NormEleven.D66Dyadic
import TetrahedralPlusOneSquare.NormEleven.Certificates

/-! Recover the index for the branch `d = 66`. The square condition forces the exponent to be odd before dyadic uniqueness is used. -/

namespace TetrahedralPlusOneSquare.NormEleven.Branch66
open TetrahedralPlusOneSquare.Quartic66
open R

theorem branch_complete (n r y : ℕ) (hr : n+3=66*r^2) (hy : n^2+2=11*y^2) : n=63 := by
  obtain ⟨ξ, hnorm_const, hnorm_omega, hzero, hindex, hy_coord⟩ := Certificates.d66 n r y hr hy
  -- The norm and the first two coordinates give a positive real embedding.
  have hpositive := (Positive66.norm_positive ξ hnorm_const hnorm_omega (by
    rw [hindex,hy_coord]; push_cast; have := cR_pos; positivity)).1
  obtain ⟨j, horbit⟩ := Window66.norm_eleven_positive ξ hnorm_const hnorm_omega hpositive
  rw [horbit] at hzero hindex
  have hsquare : (n:ℤ)+3=66*(r:ℤ)^2 := by exact_mod_cast hr
  have hr_ne_zero : (r : ℤ) ≠ 0 := by
    intro hr_zero
    rw [hr_zero] at hsquare
    norm_num at hsquare
    omega
  -- Dyadic66.coordinate first uses the square to rule out even exponents.
  have hbase_coord := Dyadic66.coordinate r hr_ne_zero j (hindex.trans hsquare) hzero
  rw [hbase_coord] at hindex
  omega

end TetrahedralPlusOneSquare.NormEleven.Branch66
