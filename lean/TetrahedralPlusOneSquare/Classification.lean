import TetrahedralPlusOneSquare.Branches
import TetrahedralPlusOneSquare.NormEleven.D1
import TetrahedralPlusOneSquare.NormEleven.D2
import TetrahedralPlusOneSquare.NormEleven.D3
import TetrahedralPlusOneSquare.NormEleven.D11
import TetrahedralPlusOneSquare.NormEleven.D66

/-! Route from the original equation to the seven solutions. `Branches` reduces the
forward implication to five pairs of quadratic equations. Each norm-eleven branch
determines the possible indices. The reverse implication checks the seven values. -/

namespace TetrahedralPlusOneSquare
open NormEleven

/-- Direct quadratic parameters followed by the arithmetic of an element of relative norm 11. -/
theorem complete_classification (n : ℕ) :
    (∃ m, Solution n m) ↔ Listed n := by
  constructor
  · rintro ⟨m,hm⟩
    obtain ⟨d,r,e,y,hd,hr,hy⟩ := five_branches hm
    rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have := Branch1.branch_complete n r y (by simpa using hr) hy; unfold Listed; tauto
    · have := Branch2.branch_complete n r y hr hy; unfold Listed; tauto
    · have := Branch3.branch_complete n r y hr hy; unfold Listed; tauto
    · have := Branch11.branch_complete n r y hr hy; unfold Listed; tauto
    · have := Branch66.branch_complete n r y hr hy; unfold Listed; tauto
  · exact listed_has_solution

/-- `n(n+1)(n+2)/6 + 1` is a perfect square exactly for these seven `n`. -/
theorem tetrahedral_add_one_eq_sq_iff (n : ℕ) :
    (∃ m : ℕ, (n * (n + 1) * (n + 2) / 6 + 1 : ℚ) = m ^ 2) ↔
      n = 0 ∨ n = 5 ∨ n = 8 ∨ n = 22 ∨ n = 24 ∨ n = 63 ∨ n = 13775 := by
  simp_rw [original_equation]
  exact complete_classification n

end TetrahedralPlusOneSquare
