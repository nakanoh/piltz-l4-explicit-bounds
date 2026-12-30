module

public import Bounds.Grid
public import Bounds.Power
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Sharpness throughout the initial real interval

This part is uniform over a rational box of cubic coefficients. It makes
no appeal to an estimate for zeta or its derivatives.
-/

@[expose] public section
noncomputable section
namespace Explicit

def peak (a b c : ℝ) := (5 - 2 * poly a b c (Real.log 2)) / W 2

theorem peak_range {a b c : ℝ} (hc : Coeffs a b c) :
    10.40306231324797015290 < peak a b c ∧ peak a b c < 10.40306231324797015291 :=
  sharp_interval hc

theorem peak_gt {a b c : ℝ} (hc : Coeffs a b c) : 10 < peak a b c :=
  lt_trans (by norm_num) (peak_range hc).1

theorem peak_mul (a b c : ℝ) :
    peak a b c * W 2 = 5 - 2 * poly a b c (Real.log 2) :=
  div_mul_cancel₀ _ (W_pos le_rfl).ne'

theorem twoCell {x : ℝ} (hx : 2 ≤ x) (hx3 : x < 3) : piltzSummatory 4 x = 5 := by
  have hf : ⌊x⌋₊ = 2 := (Nat.floor_eq_iff (by linarith)).mpr (by norm_num; exact ⟨hx,hx3⟩)
  rw [floorCount, hf, show box 3 2 = 5 by decide +kernel]
  norm_num

theorem peak_eq {a b c : ℝ} (hc : Coeffs a b c) :
    |model a b c 2| = peak a b c * W 2 := by
  unfold model
  rw [twoCell le_rfl (by norm_num), ← peak_mul]
  exact abs_of_pos (mul_pos (lt_trans (by norm_num) (peak_gt hc)) (W_pos le_rfl))

theorem firstCell {a b c x : ℝ} (hc : Coeffs a b c) (hx : 2 < x) (h3 : x < 3) :
    |model a b c x| < peak a b c * W x := by
  have hk : 0 < peak a b c := lt_trans (by norm_num) (peak_gt hc)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l := Real.log_le_log (by norm_num) hx.le
  have u : Real.log x ≤ 1.11 := by
    have he := logUpper 3 204 (by decide) (by decide +kernel)
    exact (Real.log_le_log (by linarith) (show x ≤ (↑(3:ℕ) : ℝ) by simpa using h3.le)).trans
      (he.trans (by norm_num [hi]))
  have z := l2.le.trans l
  have p := (mul_lt_mul_of_pos_left (W_strict le_rfl hx) hk)
  rw [peak_mul] at p
  obtain ⟨ha,ha',hb,hb',hc,hc'⟩ := hc.rough
  have pa : 0 ≤ a := by linarith
  have pb : 0 ≤ b := by linarith
  have pc : 0 ≤ c := by linarith
  have m := poly_mono (c := c) pa pb l2.le le_rfl le_rfl le_rfl l
  have g := mul_le_mul hx.le m (by unfold poly; positivity) (by linarith)
  have m' := poly_mono pa pb z ha' hb' hc' u
  have g' := mul_le_mul h3.le m' (by unfold poly; positivity) (by norm_num)
  have v : 2 * poly a b c (Real.log 2) ≤ 2 * poly 0.655 0.982 0.273 0.694 := by
    have t : Real.log 2 ≤ 0.694 := Real.log_two_lt_d9.le.trans (by norm_num)
    exact mul_le_mul_of_nonneg_left (poly_mono pa pb l2.le ha' hb' hc' t) (by norm_num)
  have num : 3 * poly 0.655 0.982 0.273 1.11 + 2 * poly 0.655 0.982 0.273 0.694 < 10 := by
    norm_num [poly]
  rw [model, twoCell hx.le h3]
  exact abs_lt.mpr ⟨by linarith only [p,g',v,num], by linarith only [p,g]⟩


theorem afterTwo {a b c x : ℝ} (hc : Coeffs a b c) (hx : 2 < x) (hu : x < 3000) :
    |model a b c x| < peak a b c * W x := by
  rcases lt_or_ge x 3 with h3|h3
  · exact firstCell hc hx h3
  have hp := W_pos hx.le
  rcases lt_or_ge x 13 with h13|h13
  · apply (headCells hc (by simpa using h3) (by simpa using h13)).trans
    exact mul_lt_mul_of_pos_right (lt_trans (by norm_num) (peak_gt hc)) hp
  · apply (tailCells hc (by simpa using h13) (by simpa using hu)).trans
    exact mul_lt_mul_of_pos_right (lt_trans (by norm_num) (peak_gt hc)) hp

theorem finiteSharp {a b c x : ℝ} (hc : Coeffs a b c) (hx : 2 ≤ x) (hu : x < 3000) :
    |model a b c x| ≤ peak a b c * W x ∧
    (|model a b c x| = peak a b c * W x ↔ x = 2) ∧
    (13 ≤ x → |model a b c x| < 0.05 * W x) := by
  refine ⟨?_, ?_, fun h => tailCells hc (by simpa using h) (by simpa using hu)⟩
  · rcases hx.eq_or_lt with h | h
    · subst x; exact (peak_eq hc).le
    exact (afterTwo hc h hu).le
  · constructor
    · intro h
      by_contra hn
      exact (afterTwo hc (lt_of_le_of_ne hx (Ne.symm hn)) hu).ne h
    · rintro rfl; exact peak_eq hc

end Explicit
end
