import TetrahedralPlusOneSquare.NormEleven.Reduction
import TetrahedralPlusOneSquare.OrbitReflection
import TetrahedralPlusOneSquare.NormEleven.PositiveOrbitData
import TetrahedralPlusOneSquare.NormEleven.D2Dyadic
import TetrahedralPlusOneSquare.NormEleven.Certificates

/-! Recover the index for the branch `d = 2`. The second orbit is excluded by the original square condition and a congruence. -/

namespace TetrahedralPlusOneSquare.NormEleven.Branch2
open TetrahedralPlusOneSquare.Quartic2
open R

abbrev tauHom : R →* R := Positive2.tauHom

theorem tau_rhoU : Units.map tauHom rhoU=rhoU⁻¹ := by
  ext i; fin_cases i <;> rfl

theorem tau_rho_zpow (m : ℤ) : tau (↑(rhoU^m):R)=(↑(rhoU^(-m)):R) :=
  OrbitReflection.zpow tauHom rhoU tau_rhoU m

theorem f_tau (x : R) : f (tau x)=f x := by simp only [f,tau_apply0,tau_apply1]


theorem branch_complete (n r y : ℕ) (hr : n+3=2*r^2) (hy : n^2+2=3*y^2) : n=5 ∨ n=13775 := by
  obtain ⟨ξ, hnorm_const, hnorm_omega, hzero, hindex, hy_coord⟩ := Certificates.d2 n r y hr hy
  -- The norm and the first two coordinates give a positive real embedding.
  have hpositive := (Positive2.norm_positive ξ hnorm_const hnorm_omega (by
    rw [hindex,hy_coord]; push_cast; have := cR_pos; positivity)).1
  obtain ⟨j, horbit⟩ := Window2.norm_eleven_positive ξ hnorm_const hnorm_omega hpositive
  -- Fold each representative and its conjugate into the same orbit.
  have htau_base : tau (tau xi0)=xi0 := by decide
  have htau_shifted : tau (tau shiftedSeed)=shiftedSeed := by decide
  obtain ⟨z, m, hz_orbit, hz_zero, hz_index⟩ : ∃ z : R, ∃ m : ℤ,
      (z=xi0*(↑(rhoU^m):R) ∨ z=shiftedSeed*(↑(rhoU^m):R)) ∧
      f z=0 ∧ z 0=(n:ℤ)+3 := by
    rcases horbit with hc|hc|hc|hc
    · refine ⟨tau ξ,-j,Or.inl ?_,by rw [f_tau]; exact hzero,by simp [hindex]⟩
      rw [hc,tau_mul,htau_base,tau_rho_zpow]
    · refine ⟨ξ,j,Or.inl ?_,hzero,hindex⟩
      rw [hc]
    · refine ⟨tau ξ,-j,Or.inr ?_,by rw [f_tau]; exact hzero,by simp [hindex]⟩
      rw [hc,tau_mul,htau_shifted,tau_rho_zpow]
    · refine ⟨ξ,j,Or.inr ?_,hzero,hindex⟩
      rw [hc]
  have hsquare : (n:ℤ)+3=2*(r:ℤ)^2 := by exact_mod_cast hr
  rcases hz_orbit with hmain | hshifted
  · -- On the main orbit, dyadic uniqueness gives the three base exponents.
    rw [hmain] at hz_zero hz_index
    rcases Dyadic2.roots m hz_zero with h | h | h <;> subst h
    · -- The exponent zero gives n = -1.
      have hbase : xi0 * (↑(rhoU ^ (0 : ℤ)) : R) = c3 := by
        simpa only [one_mul] using c3_eq
      rw [hbase] at hz_index
      have hcoord : c3 0 = 2 := rfl
      rw [hcoord] at hz_index
      omega
    · have hbase : xi0 * (↑(rhoU ^ (-4 : ℤ)) : R) = c1 := by
        simpa only [one_mul] using c1_eq
      rw [hbase] at hz_index
      have hcoord : c1 0 = 13778 := rfl
      rw [hcoord] at hz_index
      right
      omega
    · have hbase : xi0 * (↑(rhoU ^ (-1 : ℤ)) : R) = c2 := by
        simpa only [one_mul] using c2_eq
      rw [hbase] at hz_index
      have hcoord : c2 0 = 8 := rfl
      rw [hcoord] at hz_index
      left
      omega
  · -- The shifted orbit cannot satisfy both the extra equation and the square coordinate.
    rw [hshifted] at hz_zero hz_index
    exact (Dyadic2.exclude r m hz_zero (hz_index.trans hsquare)).elim

end TetrahedralPlusOneSquare.NormEleven.Branch2
