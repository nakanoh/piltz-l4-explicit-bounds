module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Changing the weight of the pointwise error bound

For a global and a tail estimate at the same argument we use a direct
majorant for log x by 18.4 times exp(log x / 50).
-/

public section
namespace Explicit

theorem cutoff3000 {x : ℝ} (hx : 2 ≤ x) (h : Real.log x < 8) : x < 3000 := by
  have he : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  apply ((Real.log_lt_iff_lt_exp (by linarith : 0 < x)).mp h).trans
  have hp := pow_le_pow_left₀ (Real.exp_pos _).le he 8
  rw [← Real.exp_nat_mul, show (↑(8 : ℕ) : ℝ) * 1 = 8 by norm_num] at hp
  exact hp.trans_lt (by norm_num)

private theorem scaled_log {t : ℝ} (ht : 0 ≤ t) :
    0.05 * t^5 < 106000 * Real.exp (t/10) := by
  have he : 2.718 ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have tangent := Real.add_one_le_exp (t/50 - 1)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at tangent
  have h : t ≤ 18.4 * Real.exp (t/50) := by
    linarith only [tangent, mul_le_mul_of_nonneg_left he ht, ht]
  calc
    _ ≤ 0.05 * (18.4 * Real.exp (t/50))^5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht h 5) (by norm_num)
    _ = (0.05 * 18.4^5) * Real.exp (t/10) := by
      rw [mul_pow, ← Real.exp_nat_mul, show (↑(5 : ℕ) : ℝ) * (t/50) = t/10 by norm_num; ring]
      ring
    _ < _ := mul_lt_mul_of_pos_right (by norm_num) (Real.exp_pos _)

theorem removeLog {E : ℝ → ℝ} (x : ℝ) (hx : 2 ≤ x)
    (hs : |E x| ≤ 11 * (Real.sqrt x * Real.log x ^ 5))
    (ht : 13 ≤ x → |E x| < 0.05 * (Real.sqrt x * Real.log x ^ 5)) :
    |E x| < 106000 * x ^ (3/5 : ℝ) := by
  have hx₀ : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hroot := Real.sqrt_pos_of_pos hx₀
  have hpow : 106000 * x ^ (3/5 : ℝ) =
      Real.sqrt x * (106000 * Real.exp (Real.log x / 10)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx₀, Real.rpow_def_of_pos hx₀,
      mul_left_comm (Real.exp _) 106000, ← Real.exp_add]
    ring_nf
  rw [hpow]
  by_cases hb : 13 ≤ x
  · apply (ht hb).trans
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left (scaled_log hl) hroot
  · have he : 2.718 ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
    have h3 : 13 < Real.exp 3 := by
      have hp := pow_le_pow_left₀ (by norm_num) he 3
      rw [← Real.exp_nat_mul, show (↑(3 : ℕ) : ℝ) * 1 = 3 by norm_num] at hp
      exact lt_of_lt_of_le (by norm_num) hp
    have hu := (Real.log_lt_iff_lt_exp hx₀).mpr ((lt_of_not_ge hb).trans h3)
    have hz : 1 ≤ Real.exp (Real.log x / 10) := Real.one_le_exp_iff.mpr (by linarith)
    apply hs.trans_lt
    rw [mul_left_comm]
    apply mul_lt_mul_of_pos_left _ hroot
    linarith only [pow_le_pow_left₀ hl hu.le 5, hz]

end Explicit
