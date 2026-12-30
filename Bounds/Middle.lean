module

public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The intermediate range in section 7

A chord of the exponential on [1/2, 2] bounds exp(L/16) by 4L/17.
The fourth power then leaves a strict margin in the target estimate.
-/

public section
namespace Explicit

theorem middle {L : ℝ} (hl : 8 ≤ L) (hu : L ≤ 32) :
    (10 * L + 48) * Real.exp (L/4) < 0.05 * L^5 := by
  have hL : 0 < L := by linarith
  have h₁ : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have ha : Real.exp (1/2) ≤ 32/17 := by
    have he : Real.exp (1/2) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      norm_num
    nlinarith only [he, h₁, sq_nonneg (Real.exp (1/2) - 32/17)]
  have hb : Real.exp 2 ≤ 128/17 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    exact (mul_self_le_mul_self (Real.exp_pos _).le h₁).trans (by norm_num)
  have chord : Real.exp (L/16) ≤ 4 * L / 17 := by
    calc
      _ = Real.exp ((32-L)/24 * (1/2) + (L-8)/24 * 2) := by ring_nf
      _ ≤ (32-L)/24 * Real.exp (1/2) + (L-8)/24 * Real.exp 2 :=
        convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (by linarith) (by linarith) (by ring)
      _ ≤ (32-L)/24 * (32/17) + (L-8)/24 * (128/17) :=
        add_le_add (mul_le_mul_of_nonneg_left ha (by linarith))
          (mul_le_mul_of_nonneg_left hb (by linarith))
      _ = _ := by ring
  have fourth : Real.exp (L/4) ≤ (4*L/17)^4 := by
    have h := pow_le_pow_left₀ (Real.exp_pos _).le chord 4
    rw [← Real.exp_nat_mul, show (↑(4:ℕ):ℝ) * (L / 16) = L / 4 by norm_num; ring] at h
    exact h
  calc
    _ ≤ 16 * L * (4*L/17)^4 :=
      mul_le_mul (by linarith) fourth (Real.exp_pos _).le (by linarith)
    _ < _ := by linarith only [pow_pos hL 5]

end Explicit
