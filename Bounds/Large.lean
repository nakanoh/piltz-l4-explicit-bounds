module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical tail estimates for the fourth-order majorant

In equation (8), divide each monomial by the fifth power of the logarithm.
The resulting polynomial has nonnegative coefficients in three decreasing
variables. Only three rational square comparisons are needed.
-/

@[expose] public section
noncomputable section

namespace Explicit

def V4 (L : ℝ) : ℝ := L / 2 + 3

def F4 (V : ℝ) : ℝ :=
  0.62 ^ 2 / 5 * V ^ 5 + 4 * 0.62 * 5.4 / 9 * V ^ 4 * Real.sqrt V +
    5.4 ^ 2 / 4 * V ^ 4

def f4 (V : ℝ) : ℝ := V ^ 3 * (0.62 * Real.sqrt V + 5.4) ^ 2

/-- Right hand side of equation (8) at the logarithmic argument L. -/
def G (L : ℝ) : ℝ :=
  6.5 / L ^ 2 + 1.01 / (3.14 * L ^ 5) *
    (700000 + F4 (V4 L) / 0.693 + 1.2 * f4 (V4 L))

/-- Normalized form, evaluated at u = 1/L, v = V/L, w = sqrt(V)/L. -/
def tailPoly (u v w : ℝ) : ℝ :=
  6.5 * u ^ 2 + 1.01 / 3.14 *
    (700000 * u ^ 5 + (0.62 ^ 2 / 5 * v ^ 5 + 4 * 0.62 * 5.4 / 9 * v ^ 4 * w +
      5.4 ^ 2 / 4 * v ^ 4 * u) / 0.693 + 1.2 * v ^ 3 * (0.62 * w + 5.4 * u) ^ 2)

theorem G_normalized (L : ℝ) :
    G L = tailPoly (1 / L) (V4 L / L) (Real.sqrt (V4 L) / L) := by
  unfold G tailPoly F4 f4
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem scaledV (L : ℝ) (hL : 0 < L) :
    V4 L / L = 1/2 + 3 * (1/L) := by
  unfold V4
  field_simp

theorem G_bound {L K C : ℝ} (hK : 0 < K) (h : K ≤ L) (hC : 0 ≤ C)
    (hV : V4 K ≤ C ^ 2) :
    G L ≤ tailPoly (1 / K) (V4 K / K) (C / K) := by
  have hL := hK.trans_le h
  have hp : 0 ≤ V4 L := by unfold V4; positivity
  have hu := one_div_le_one_div_of_le hK h
  have hv : V4 L / L ≤ V4 K / K := by
    rw [scaledV L hL, scaledV K hK]
    gcongr
  have hw : Real.sqrt (V4 L) / L ≤ C / K := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      _ = V4 L / L * (1/L) := by
        rw [div_pow, Real.sq_sqrt hp, sq, div_mul_div_comm, mul_one]
      _ ≤ V4 K / K * (1/K) :=
        mul_le_mul hv hu (by positivity) ((by positivity : 0 ≤ V4 L / L).trans hv)
      _ ≤ (C / K) ^ 2 := by
        rw [div_mul_div_comm, mul_one, div_pow, sq K]
        exact div_le_div_of_nonneg_right hV (by positivity)
  rw [G_normalized]
  have hpk : 0 ≤ V4 K := by unfold V4; positivity
  unfold tailPoly
  gcongr

theorem G32 {L : ℝ} (h : 32 ≤ L) : G L < 0.046 := by
  apply (G_bound (C := 4.4) (by norm_num) h (by norm_num) (by norm_num [V4])).trans_lt
  norm_num [tailPoly, V4]

theorem G44 {L : ℝ} (h : 44 ≤ L) : G L < 0.027 := by
  apply (G_bound (C := 5) (by norm_num) h (by norm_num) (by norm_num [V4])).trans_lt
  norm_num [tailPoly, V4]

theorem G95 {L : ℝ} (h : 95 ≤ L) : G L < 0.010 := by
  apply (G_bound (C := 7.2) (by norm_num) h (by norm_num) (by norm_num [V4])).trans_lt
  norm_num [tailPoly, V4]

end Explicit
