import TetrahedralPlusOneSquare.NormEleven.Reduction
import TetrahedralPlusOneSquare.NormEleven.PositiveOrbitData
import TetrahedralPlusOneSquare.NormEleven.D11Dyadic
import TetrahedralPlusOneSquare.NormEleven.Certificates

/-! Recover the index for the branch `d = 11`. The reduction already gives a single orbit. -/

namespace TetrahedralPlusOneSquare.NormEleven.Branch11
open TetrahedralPlusOneSquare.Quartic11
open R


theorem branch_complete (n r y : ℕ) (hr : n+3=11*r^2) (hy : n^2+2=66*y^2) : n=8 := by
  obtain ⟨ξ, hnorm_const, hnorm_omega, hzero, hindex, hy_coord⟩ := Certificates.d11 n r y hr hy
  -- The norm and the first two coordinates give a positive real embedding.
  have hpositive := (Positive11.norm_positive ξ hnorm_const hnorm_omega (by
    rw [hindex,hy_coord]; push_cast; have := cR_pos; positivity)).1
  obtain ⟨j, horbit⟩ := Window11.norm_eleven_positive ξ hnorm_const hnorm_omega hpositive
  rw [horbit] at hzero hindex
  have hbase_coord := Dyadic11.coordinate j hzero
  rw [hbase_coord] at hindex
  omega

end TetrahedralPlusOneSquare.NormEleven.Branch11
