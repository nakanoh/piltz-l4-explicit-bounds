module

public import Bounds.Finite
public import Bounds.Fourth
public import Bounds.Hyperbola
public import Bounds.Residue
public import Bounds.Summability
public import Bounds.Rankin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# From local statements to the global bounds

The coefficient interval, hyperbola analytic input, critical-line estimates
and inversion estimates are hypotheses wherever they are used.
-/

@[expose] public section
noncomputable section
namespace Explicit

def Cstar : ℝ := ((5 : ℕ) - mainReal 4 (2 : ℕ)) / W (2 : ℕ)
def g0 : ℝ := (pa + 1/2)/2

theorem Cstar_eq : Cstar = peak pa pb pc := by
  rw [Cstar, show ((2 : ℕ) : ℝ) = 2 by norm_num,
    show ((5 : ℕ) : ℝ) = 5 by norm_num, residue4 2 le_rfl, peak]

theorem actual_model {x : ℝ} (hx : 2 ≤ x) :
    piltzError 4 x = model pa pb pc x := by
  change piltzSummatory 4 x - mainReal 4 x = _
  rw [residue4 x hx, model]

/-- Any uniform coefficient must be at least this large by evaluation at two. -/
theorem necessary (K : ℝ) (bound : ∀ x : ℝ, 2 ≤ x → |piltzError 4 x| ≤ K * W x) :
    Cstar ≤ K := by
  apply (div_le_iff₀ (W_pos (x := 2) le_rfl)).mpr
  have h := (le_abs_self _).trans (bound 2 le_rfl)
  rw [piltzError, twoCell le_rfl (by norm_num)] at h
  exact h

theorem actual_range (hc : Coeffs pa pb pc) :
    10.40306231324797015290 < Cstar ∧ Cstar < 10.40306231324797015291 :=
  Cstar_eq.symm ▸ peak_range hc

theorem initialActual (hc : Coeffs pa pb pc) (x : ℝ) (hx : 2 ≤ x) (hu : x < 3000) :
    |piltzError 4 x| ≤ Cstar * W x ∧ (|piltzError 4 x| = Cstar * W x ↔ x = 2) ∧
      (13 ≤ x → |piltzError 4 x| < 0.05 * W x) := by
  rw [actual_model hx, Cstar_eq]
  exact finiteSharp hc hx hu

theorem fromZeta (hs : SmallZeta) (hm : ZetaFourth) :
    IntegralBudget fourthIntegral := by
  apply integralBudget
  apply blockInput
  intro x _ _
  have hr : 0 ≤ Real.sqrt x / 2 := by positivity
  have hh := fun (T : ℝ) (ht : 32 ≤ T) => highFourth _ T hr ht hm
  exact ⟨fourthIntegrable _ hr hh, smallFourth _ hr hs, hh⟩

/-- Three ranges of the same error. The second and third use no finite counts. -/
theorem farTails (hc : Coeffs pa pb pc) (hs : SmallZeta) (hm : ZetaFourth)
    (hp : LargeInput (piltzError 4) fourthIntegral pa pb pc)
    (x : ℝ) (hx : 2 ≤ x) :
    (32 ≤ Real.log x → |piltzError 4 x| < 0.046 * W x) ∧
    (44 ≤ Real.log x → |piltzError 4 x| < 0.027 * W x) ∧
    (95 ≤ Real.log x → |piltzError 4 x| < 0.010 * W x) := by
  have H (hl : 32 ≤ Real.log x) : |piltzError 4 x| ≤ G (Real.log x) * W x :=
    largeBound hc hp (fromZeta hs hm) hx hl
  refine ⟨fun h => (H h).trans_lt (mul_lt_mul_of_pos_right (G32 h) (W_pos hx)), ?_, ?_⟩
  · exact fun h => (H (by linarith)).trans_lt (mul_lt_mul_of_pos_right (G44 h) (W_pos hx))
  · exact fun h => (H (by linarith)).trans_lt (mul_lt_mul_of_pos_right (G95 h) (W_pos hx))

theorem tail13 (hc : Coeffs pa pb pc) (hs : SmallZeta) (hm : ZetaFourth)
    (hp : LargeInput (piltzError 4) fourthIntegral pa pb pc)
    (ht : HyperbolaInputs (piltzError 4) (doubleRemainder g0) (correction g0))
    (x : ℝ) (hx : 13 ≤ x) : |piltzError 4 x| < 0.05 * W x := by
  have h2 : 2 ≤ x := by linarith
  rcases lt_or_ge (Real.log x) 8 with h8|h8
  · exact (initialActual hc x h2 (cutoff3000 h2 h8)).2.2 hx
  rcases le_or_gt (Real.log x) 32 with h32|h32
  · exact mediumBound (toMiddle ht) h2 h8 h32
  exact ((farTails hc hs hm hp x h2).1 h32.le).trans
    (mul_lt_mul_of_pos_right (by norm_num) (W_pos h2))


/-- The initial interval and the two estimates outside it meet at included endpoints. -/
theorem globalFour (hc : Coeffs pa pb pc) (hs : SmallZeta) (hm : ZetaFourth)
    (hp : LargeInput (piltzError 4) fourthIntegral pa pb pc)
    (ht : HyperbolaInputs (piltzError 4) (doubleRemainder g0) (correction g0))
    (x : ℝ) (hx : 2 ≤ x) :
    |piltzError 4 x| ≤ Cstar * W x ∧ (|piltzError 4 x| = Cstar * W x ↔ x = 2) ∧
    (13 ≤ x → |piltzError 4 x| < 0.05 * W x) ∧
    (44 ≤ Real.log x → |piltzError 4 x| < 0.027 * W x) ∧
    (95 ≤ Real.log x → |piltzError 4 x| < 0.010 * W x) ∧
    |piltzError 4 x| < 106000 * x ^ (3/5 : ℝ) := by
  have small := tail13 hc hs hm hp ht x
  have H : |piltzError 4 x| ≤ Cstar * W x ∧ (|piltzError 4 x| = Cstar * W x ↔ x = 2) := by
    rcases lt_or_ge x 13 with h|h
    · have hb := initialActual hc x hx (by linarith)
      exact ⟨hb.1,hb.2.1⟩
    · have hl : 0.05 < Cstar := lt_trans (by norm_num) (actual_range hc).1
      have he := (small h).trans (mul_lt_mul_of_pos_right hl (W_pos hx))
      exact ⟨he.le, iff_of_false he.ne (by linarith)⟩
  have hl : Cstar ≤ 11 := (actual_range hc).2.le.trans (by norm_num)
  have far := (farTails hc hs hm hp x hx).2
  exact ⟨H.1,H.2,small,far.1,far.2,removeLog (E := piltzError 4) x hx
    (H.1.trans (mul_le_mul_of_nonneg_right hl (W_pos hx).le)) small⟩

theorem bestFour (hc : Coeffs pa pb pc) (hs : SmallZeta) (hm : ZetaFourth)
    (hp : LargeInput (piltzError 4) fourthIntegral pa pb pc)
    (ht : HyperbolaInputs (piltzError 4) (doubleRemainder g0) (correction g0)) :
    IsLeast {K : ℝ | ∀ x : ℝ, 2 ≤ x → |piltzError 4 x| ≤ K * W x} Cstar :=
  ⟨fun x hx => (globalFour hc hs hm hp ht x hx).1, fun K hK => necessary K hK⟩

end Explicit
end
