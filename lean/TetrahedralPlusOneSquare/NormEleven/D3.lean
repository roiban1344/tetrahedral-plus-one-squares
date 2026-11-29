import TetrahedralPlusOneSquare.NormEleven.Reduction
import TetrahedralPlusOneSquare.OrbitReflection
import TetrahedralPlusOneSquare.NormEleven.PositiveOrbitData
import TetrahedralPlusOneSquare.NormEleven.DyadicCertificates
import TetrahedralPlusOneSquare.NormEleven.Certificates

/-! Recover the index for `d = 3` after folding the conjugate orbit. -/

namespace TetrahedralPlusOneSquare.NormEleven.Branch3
open TetrahedralPlusOneSquare.Quartic3
open R

abbrev tauHom : R →* R := Positive3.tauHom

theorem tau_rhoU : Units.map tauHom rhoU=rhoU⁻¹ := by
  ext i; fin_cases i <;> rfl

theorem tau_rho_zpow (m : ℤ) : tau (↑(rhoU^m):R)=(↑(rhoU^(-m)):R) :=
  OrbitReflection.zpow tauHom rhoU tau_rhoU m

theorem f_tau (x : R) : f (tau x)=f x := by simp only [f,tau_apply0,tau_apply1]

theorem branch_complete (n r y : ℕ) (hr : n+3=3*r^2) (hy : n^2+2=2*y^2) : n=0 ∨ n=24 := by
  obtain ⟨ξ, hnorm_const, hnorm_omega, hzero, hindex, hy_coord⟩ := Certificates.d3 n r y hr hy
  -- The norm and the first two coordinates give a positive real embedding.
  have hpositive := (Positive3.norm_positive ξ hnorm_const hnorm_omega (by
    rw [hindex,hy_coord]; push_cast; have := cR_pos; positivity)).1
  obtain ⟨j, horbit⟩ := Window3.norm_eleven_positive ξ hnorm_const hnorm_omega hpositive
  -- Conjugation preserves both the equation and the index coordinate.
  obtain ⟨z, m, hz_orbit, hz_zero, hz_index⟩ : ∃ z : R, ∃ m : ℤ,
      z=xi0*(↑(rhoU^m):R) ∧ f z=0 ∧ z 0=(n:ℤ)+3 := by
    rcases horbit with hc|hc
    · refine ⟨ξ,j,?_,hzero,hindex⟩
      rw [hc]
    · refine ⟨tau ξ,-j,?_,by rw [f_tau]; exact hzero,by simp [hindex]⟩
      have ttau : tau (tau xi0)=xi0 := by decide
      rw [hc,tau_mul,ttau,tau_rho_zpow]
  -- Evaluate the first coordinate at the two possible exponents.
  rw [hz_orbit] at hz_zero hz_index
  rcases Dyadic3.roots m hz_zero with h|h <;> subst h
  · left
    have : (xi0*(↑(rhoU^(0:ℤ)):R)) 0=3 := by decide
    rw [this] at hz_index
    omega
  · right
    rw [y1_eq] at hz_index
    have : y1 0=27 := rfl
    rw [this] at hz_index
    omega

end TetrahedralPlusOneSquare.NormEleven.Branch3
