module

public import Bounds.Middle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transferring the hyperbola remainder estimates

The input explicitly separates the identity and all three terms of (9).
The final comparison with the logarithmic weight uses the chord inequality.
-/

@[expose] public section
namespace Explicit

/-- In the application, U is the finite sum, V the twofold error at the
square root, and J the tail integral in the hyperbola remainder identity. -/
def MiddleInput (E U V J : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x → 8 ≤ Real.log x → Real.log x ≤ 32 →
    E x = 2 * U x - (V x)^2 - 2*x*J x ∧
    |2 * U x| ≤ (10 * (1 + Real.log x / 2)) * x ^ (3/4 : ℝ) ∧
    |V x|^2 ≤ 6.25 * Real.sqrt x ∧
    |2*x*J x| ≤ (5 * (Real.log x + 4 * 0.578 + 4)) * x ^ (3/4 : ℝ)

/-- Combining the three budgets gives the coefficient 47.81 before rounding. -/
theorem mediumBound {E U V J : ℝ → ℝ} {x : ℝ} (h : MiddleInput E U V J)
    (hx : 2 ≤ x) (hl : 8 ≤ Real.log x) (hu : Real.log x ≤ 32) :
    |E x| < 0.05 * (Real.sqrt x * Real.log x ^ 5) := by
  obtain ⟨he, h₁, h₂, h₃⟩ := h x hx hl hu
  have hx₀ : 0 < x := by linarith
  have hs : Real.sqrt x ≤ x ^ (3/4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hV : |(V x)^2| ≤ 6.25 * x ^ (3/4 : ℝ) := by
    rw [abs_pow]
    exact h₂.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  have hpow : x ^ (3/4 : ℝ) = Real.sqrt x * Real.exp (Real.log x / 4) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx₀, Real.rpow_def_of_pos hx₀, ← Real.exp_add]
    ring_nf
  calc
    _ ≤ |2 * U x| + |(V x)^2| + |2*x*J x| := by
      rw [he]
      exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ (10 * Real.log x + 48) * x ^ (3/4 : ℝ) := by
      linarith only [h₁, hV, h₃, Real.rpow_pos_of_pos hx₀ (3/4 : ℝ)]
    _ = Real.sqrt x * ((10 * Real.log x + 48) * Real.exp (Real.log x / 4)) := by
      rw [hpow]
      ring
    _ < Real.sqrt x * (0.05 * Real.log x ^ 5) :=
      mul_lt_mul_of_pos_left (middle hl hu) (Real.sqrt_pos_of_pos hx₀)
    _ = _ := by ring

end Explicit
