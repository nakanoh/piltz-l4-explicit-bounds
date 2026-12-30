module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Interval propagation for the sharp endpoint

The input consists of rational bounds on the three non-leading coefficients.
The logarithm and square root at two are bounded within Lean.
-/

@[expose] public section

namespace Explicit

/-- Cubic appearing in the residue of the fourth power. -/
noncomputable def poly (a b c u : ℝ) : ℝ := u^3/6 + a*u^2 + b*u + c

/-- Outward rounding to thirty decimal places of the source coefficient intervals. -/
def Coeffs (a b c : ℝ) : Prop :=
  0.654431329803065721213024180164 ≤ a ∧ a ≤ 0.654431329803065721213024180165 ∧
  0.981468265174887502926553961301 ≤ b ∧ b ≤ 0.981468265174887502926553961302 ∧
  0.272778435718839091294709053439 ≤ c ∧ c ≤ 0.272778435718839091294709053440

theorem Coeffs.rough {a b c : ℝ} (h : Coeffs a b c) :
    0.654 ≤ a ∧ a ≤ 0.655 ∧ 0.981 ≤ b ∧ b ≤ 0.982 ∧ 0.272 ≤ c ∧ c ≤ 0.273 := by
  obtain ⟨ha, ha', hb, hb', hc, hc'⟩ := h
  exact ⟨le_trans (by norm_num) ha, ha'.trans (by norm_num),
    le_trans (by norm_num) hb, hb'.trans (by norm_num),
    le_trans (by norm_num) hc, hc'.trans (by norm_num)⟩

/- The remainder at 1/2 after ninety terms is at most 2^(-90). -/
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
theorem log_two_fine :
    0.6931471805599453094172321 ≤ Real.log 2 ∧
    Real.log 2 ≤ 0.6931471805599453094172322 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1/2) (by norm_num) 90
  rw [show 1 - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor <;> linarith only [hl, hu]

theorem sqrt_two_fine :
    1.4142135623730950488016887 ≤ Real.sqrt 2 ∧
    Real.sqrt 2 ≤ 1.4142135623730950488016888 := by
  exact ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr (by norm_num)⟩

theorem sharp_interval {a b c : ℝ} (h : Coeffs a b c) :
    10.40306231324797015290 < (5 - 2 * poly a b c (Real.log 2)) /
      (Real.sqrt 2 * Real.log 2 ^ 5) ∧
    (5 - 2 * poly a b c (Real.log 2)) /
      (Real.sqrt 2 * Real.log 2 ^ 5) < 10.40306231324797015291 := by
  obtain ⟨ha, ha', hb, hb', hc, hc'⟩ := h
  obtain ⟨hl, hl'⟩ := log_two_fine
  obtain ⟨hs, hs'⟩ := sqrt_two_fine
  have hx : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) hl
  have hp : 0 < Real.sqrt 2 * Real.log 2 ^ 5 := by positivity
  have ha₀ : 0 ≤ a := le_trans (by norm_num) ha
  have hb₀ : 0 ≤ b := le_trans (by norm_num) hb
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp, lt_sub_iff_add_lt, sub_lt_iff_lt_add]
  unfold poly
  constructor
  · refine lt_of_le_of_lt (b := (10.40306231324797015290 * (1.4142135623730950488016888 *
            0.6931471805599453094172322 ^ 5) +
          2 * (0.6931471805599453094172322 ^ 3 / 6 +
            0.654431329803065721213024180165 * 0.6931471805599453094172322 ^ 2 +
            0.981468265174887502926553961302 * 0.6931471805599453094172322 +
            0.272778435718839091294709053440) : ℝ)) ?_ ?_
    · gcongr
    · norm_num
  · refine lt_of_lt_of_le (b := (10.40306231324797015291 * (1.4142135623730950488016887 *
            0.6931471805599453094172321 ^ 5) +
          2 * (0.6931471805599453094172321 ^ 3 / 6 +
            0.654431329803065721213024180164 * 0.6931471805599453094172321 ^ 2 +
            0.981468265174887502926553961301 * 0.6931471805599453094172321 +
            0.272778435718839091294709053439) : ℝ)) ?_ ?_
    · norm_num
    · gcongr

end Explicit
