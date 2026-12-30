module

public import Bounds.Large
public import Bounds.Sharp
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourth-order smoothing drift and normalization

The two inputs separate the smoothing estimate (7) from the bound
on the integral in that estimate. The conversion to (8) checks the
cutoff, cubic polynomial, exponential factors and all rounding margins.
-/

@[expose] public section
noncomputable section
namespace Explicit

def h4 (x : ℝ) : ℝ := 24 / Real.sqrt x

/-- P + P' at the logarithmic argument. -/
def drift4 (a b c u : ℝ) : ℝ :=
  poly a b c u + (u ^ 2 / 2 + 2 * a * u + b)

theorem h4_small {x : ℝ} (hx : 2 ≤ x) (hL : 32 ≤ Real.log x) :
    0 < h4 x ∧ h4 x < 0.009 := by
  have hx0 : 0 < x := by linarith
  have hx' : (2:ℝ)^24 ≤ x := by
    apply (Real.log_le_log_iff (by norm_num) hx0).mp
    rw [Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := log_two_fine.2.trans (by norm_num)
    norm_num
    linarith
  have hs : 4096 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num at hx' ⊢; exact hx')
  unfold h4
  exact ⟨by positivity, (div_lt_iff₀ (Real.sqrt_pos.2 hx0)).2 (by linarith)⟩

theorem drift4_le {a b c L v : ℝ} (hc : Coeffs a b c)
    (hL : 32 ≤ L) (hv : |v| ≤ 0.009) :
    |drift4 a b c (L + v)| ≤ 0.26 * L ^ 3 := by
  obtain ⟨ha, ha', hb, hb', hc₀, hc'⟩ := hc.rough
  obtain ⟨hvl, hvu⟩ := abs_le.mp hv
  have hp : 0 < L := by linarith
  have hu : 0 ≤ L + v := by linarith
  have hu' : L + v ≤ 1.001 * L := by linarith
  have ha₀ : 0 ≤ a := by linarith
  have hb₀ : 0 ≤ b := by linarith
  have hc₁ : 0 ≤ c := by linarith
  unfold drift4 poly
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ (1.001 * L)^3/6 + 0.655 * (1.001 * L)^2 + 0.982 * (1.001 * L) + 0.273 +
        ((1.001 * L)^2 / 2 + 2 * 0.655 * (1.001 * L) + 0.982) := by
      gcongr
    _ ≤ _ := by
      have h2 := mul_le_mul_of_nonneg_right hL hp.le
      have h3 := mul_le_mul_of_nonneg_right hL (sq_nonneg L)
      linarith only [hL, h2, h3]

private theorem smallExp {u : ℝ} (hu : 0 ≤ u) (h : u ≤ 0.009) :
    Real.exp u ≤ 1.01 := by
  apply (Real.exp_bound_div_one_sub_of_interval hu (by linarith)).trans
  exact (div_le_iff₀ (by linarith : 0 < 1-u)).2 (by linarith)

theorem driftCost {a b c x v : ℝ} (hc : Coeffs a b c)
    (hx : 2 ≤ x) (hL : 32 ≤ Real.log x) (hv : |v| ≤ h4 x) :
    x * h4 x * Real.exp (h4 x) * |drift4 a b c (Real.log x + v)| ≤
      6.5 * Real.sqrt x * Real.log x ^ 3 := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := by linarith
  obtain ⟨hh, ht⟩ := h4_small hx hL
  have he := smallExp hh.le ht.le
  have hd := drift4_le hc hL (hv.trans ht.le)
  have hs : x * h4 x = 24 * Real.sqrt x := by
    unfold h4
    rw [← mul_div_assoc]
    apply (div_eq_iff (Real.sqrt_pos.2 hx0).ne').2
    rw [mul_assoc, Real.mul_self_sqrt hx0.le, mul_comm]
  rw [hs]
  calc
    _ ≤ 24 * Real.sqrt x * 1.01 * (0.26 * Real.log x ^ 3) := by gcongr
    _ = (24 * 1.01 * 0.26) * Real.sqrt x * Real.log x ^ 3 := by ring
    _ ≤ _ := by gcongr; norm_num

/-- The specific smoothing inequality needed from (7). The shift may depend on x. -/
def LargeInput (E J : ℝ → ℝ) (a b c : ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x → 32 ≤ Real.log x →
    ∃ v : ℝ, |v| ≤ h4 x ∧
      |E x| ≤ x * h4 x * Real.exp (h4 x) * |drift4 a b c (Real.log x + v)| +
        Real.sqrt x * Real.exp (h4 x / 2) / Real.pi * J x

/-- The integral estimate after summing the low, central and tail regions.
The denominator here is the exact logarithm of two. -/
def IntegralBudget (J : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x → 32 ≤ Real.log x →
    J x ≤ 700000 + F4 (V4 (Real.log x)) / Real.log 2 + 1.2 * f4 (V4 (Real.log x))

private theorem normalizeG {L : ℝ} (hL : 0 < L) (z : ℝ) :
    6.5 * z * L ^ 3 + z * 1.01 / 3.14 *
      (700000 + F4 (V4 L) / 0.693 + 1.2 * f4 (V4 L)) =
      G L * (z * L ^ 5) := by
  unfold G
  field_simp

/-- The conversion from smoothing and an integral budget into (8). -/
theorem largeBound {E J : ℝ → ℝ} {a b c x : ℝ}
    (hc : Coeffs a b c) (hr : LargeInput E J a b c) (hi : IntegralBudget J)
    (hx : 2 ≤ x) (hL : 32 ≤ Real.log x) :
    |E x| ≤ G (Real.log x) * (Real.sqrt x * Real.log x ^ 5) := by
  have hlog : 0 < Real.log x := by linarith
  have hp : 0 ≤ V4 (Real.log x) := by unfold V4; positivity
  have hF : 0 ≤ F4 (V4 (Real.log x)) := by unfold F4; positivity
  have hf : 0 ≤ f4 (V4 (Real.log x)) := by unfold f4; positivity
  have h2 : 0.693 ≤ Real.log 2 := le_trans (by norm_num) log_two_fine.1
  have hj : J x ≤ 700000 + F4 (V4 (Real.log x)) / 0.693 + 1.2 * f4 (V4 (Real.log x)) := by
    refine (hi x hx hL).trans ?_
    gcongr
  obtain ⟨v, hv, H⟩ := hr x hx hL
  obtain ⟨hh, ht⟩ := h4_small hx hL
  have he : Real.exp (h4 x / 2) ≤ 1.01 := smallExp (by positivity) (by linarith)
  have hpi := Real.pi_gt_d2.le
  rw [← normalizeG hlog]
  refine H.trans (add_le_add (driftCost hc hx hL hv) ?_)
  apply (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤
    Real.sqrt x * Real.exp (h4 x / 2) / Real.pi)).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  gcongr

end Explicit
