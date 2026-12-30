module

public import Bounds.Residue
public import Bounds.Reduction
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# From a local pole-factor bound to the actual main term

We change the radius of the original circle inside the regular annulus.
The required pointwise estimate involves neither the order k nor x.
-/

@[expose] public section
noncomputable section
namespace Explicit
open Complex Set Metric

/-- The elementary local estimate from the first-order summation formula. -/
def PoleBound : Prop :=
  ∀ s : ℂ, ‖s - 1‖ ≤ 1/4 →
    ‖poleProduct s‖ ≤ 1 + ‖s - 1‖ + (1 + ‖s - 1‖) * ‖s - 1‖ / (1 - ‖s - 1‖)

/-- Shrinking the upstream contour to any smaller positive radius. -/
theorem movedContour (k : ℕ) (x r : ℝ) (hx : 0 < x) (hr : 0 < r) (hr' : r ≤ 1/2) :
    piltzMainTerm k x = (2 * Real.pi * I : ℂ)⁻¹ •
      ∮ s in C(1, r), riemannZeta s ^ k * (x : ℂ) ^ s / s := by
  let f := fun s : ℂ => riemannZeta s ^ k * (x : ℂ) ^ s / s
  have hd (s : ℂ) (hs : s ∈ closedBall (1:ℂ) (1/2) \ ball (1:ℂ) r) :
      DifferentiableAt ℂ f s := by
    have hs₁ : s ≠ 1 := by
      rintro rfl
      exact hs.2 (mem_ball_self hr)
    have hs₀ : s ≠ 0 := by
      intro h
      have ha := hs.1
      rw [h] at ha
      norm_num [mem_closedBall] at ha
    have hx₀ := Complex.ofReal_ne_zero.mpr hx.ne'
    have hxpow : DifferentiableAt ℂ (fun z : ℂ => (x:ℂ)^z) s :=
      differentiableAt_id.const_cpow (Or.inl hx₀)
    exact (((differentiableAt_riemannZeta hs₁).pow k).mul hxpow).div differentiableAt_id hs₀
  have hm : ContinuousOn f (closedBall (1:ℂ) (1/2) \ ball (1:ℂ) r) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have ha := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    hr hr' countable_empty hm (fun s hs => hd s
      ⟨ball_subset_closedBall hs.1.1, fun hin => hs.1.2 (ball_subset_closedBall hin)⟩)
  unfold piltzMainTerm
  rw [show ((2 : ℕ) : ℂ) = 2 by norm_num, show ((2 : ℕ) : ℝ) = 2 by norm_num, smul_eq_mul, ha]

private theorem circlePowerBound {x r : ℝ} (hx : 2 ≤ x) (s : ℂ) (hs : ‖s - 1‖ = r) :
    ‖(x:ℂ)^s‖ ≤ x * Real.exp (r * Real.log x) := by
  have hx' : 1 ≤ x := by linarith
  have hx₀ := zero_lt_one.trans_le hx'
  have hRe := Complex.re_le_norm (s-1)
  rw [Complex.sub_re, Complex.one_re, hs] at hRe
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx₀]
  apply (Real.rpow_le_rpow_of_exponent_le hx' (by linarith : s.re ≤ 1+r)).trans_eq
  rw [Real.rpow_add hx₀, Real.rpow_one, Real.rpow_def_of_pos hx₀, mul_comm r]

private theorem circleZetaBound (hp : PoleBound) {b : ℝ} (hb : 0 < b)
    (hbr : 1/b ≤ 1/4) (s : ℂ) (hs : ‖s-1‖ = 1/b) :
    ‖riemannZeta s‖ ≤ b * (1 + 1/b + (1 + 1/b) * (1/b) / (1 - 1/b)) := by
  have hs₁ : s ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hs
    exact (one_div_pos.mpr hb).ne hs
  have h := hp s (hs.trans_le hbr)
  rw [poleProduct, Function.update_of_ne hs₁, norm_mul, hs] at h
  rw [one_div, inv_mul_le_iff₀ hb] at h
  simpa only [one_div] using h


/-- Explicit bound on the real part, for the exact circle defining the
upstream main term. The dependence on k and x enters only through the radius. -/
theorem localContour (k : ℕ) (x : ℝ) (hk : 5 ≤ k) (hx : 2 ≤ x)
    (hp : PoleBound) : LocalContour mainReal k x := by
  have hb := B_ge_four hk hx
  have hb' : 0 < B k x := by linarith
  let r := 1 / B k x
  let A := 1 + r + (1+r) * r / (1-r)
  have hr : 0 < r := one_div_pos.mpr hb'
  have hr' : r ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hb
  have hd : 0 < 1-r := by linarith
  have hx' : 0 < x := by linarith
  have hA : 0 < A := by unfold A; positivity
  have hi (s : ℂ) (hs : s ∈ sphere (1:ℂ) r) :
      ‖riemannZeta s ^ k * (x:ℂ)^s / s‖ ≤
      (B k x * A)^k * (x * Real.exp (r * Real.log x)) / (1-r) := by
    rw [mem_sphere, dist_eq] at hs
    have hnorm : 1 - r ≤ ‖s‖ := by
      have H := norm_sub_norm_le (1:ℂ) s
      rw [norm_one, norm_sub_rev, hs] at H
      linarith
    rw [norm_div, norm_mul, norm_pow]
    refine div_le_div₀ (by positivity) ?_ hd hnorm
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (circleZetaBound hp hb' hr' s hs) k)
      (circlePowerBound hx s hs) (norm_nonneg _) (by positivity)
  have hbpow : r * B k x ^ k = B k x ^ (k-1) := by
    have he : B k x ^ k = B k x ^ (k-1) * B k x := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [he]
    unfold r
    field_simp
  have hi' := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (f := fun s => riemannZeta s ^ k * (x:ℂ)^s / s) hr.le hi
  apply (Complex.abs_re_le_norm (piltzMainTerm k x)).trans
  rw [movedContour k x r hx' hr (by linarith)]
  apply hi'.trans_eq
  change _ = x * B k x ^ (k-1) * Real.exp (r * Real.log x) * A^k / (1-r)
  rw [mul_pow, ← hbpow]
  ring

/-- A uniform local bound on the regularized zeta function suffices for
the main-term size estimate at every order and abscissa in Theorem II. -/
theorem mainFromPole (k : ℕ) (x : ℝ) (hk : 5 ≤ k) (hx : 2 ≤ x)
    (hp : PoleBound) : MainSize mainReal k x :=
  contourSize mainReal k x hk hx (localContour k x hk hx hp)

end Explicit
end
