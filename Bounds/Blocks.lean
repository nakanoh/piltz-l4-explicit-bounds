module

public import Bounds.Integrals
public import Bounds.Reduction
public import Bounds.Large
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# From critical-line estimates to the truncated moment blocks

The assumptions are pointwise low-frequency control, the fourth moment
of equation (5), and the pointwise sixth-root bound of equation (11).
The integrability and weighted block comparison are proved here.
-/
@[expose] public section
noncomputable section
namespace Explicit
open MeasureTheory Set

def ZetaLow : Prop := ∀ t ∈ Ioc (0:ℝ) 32, Z t ≤ 34

def ZetaFourth : Prop :=
  ∀ T : ℝ, 32 ≤ T → (∫ t in Ioc T (2*T), Z t ^ 4) ≤ T * f4 (Real.log T + 3)

def ZetaSixth : Prop :=
  ∀ T : ℝ, 32 ≤ T → ∀ t ∈ Ioc T (2*T), Z t ≤ 1000 * T ^ (1/6:ℝ) * (Real.log T + 3)

private theorem critRe (t : ℝ) : (critical t).re = 1/2 := by
  norm_num [critical]

private theorem critIm (t : ℝ) : (critical t).im = t := by
  norm_num [critical]

theorem criticalHalf (t : ℝ) : 1/2 ≤ ‖critical t‖ :=
  (critRe t).symm.trans_le (Complex.re_le_norm _)

private theorem critContinuous : Continuous critical := by
  unfold critical
  fun_prop

theorem zetaLineContinuous : Continuous Z := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hs : critical t ≠ 1 := by
    intro h
    have hz := critRe t
    rw [h, Complex.one_re] at hz
    norm_num at hz
  exact ((differentiableAt_riemannZeta hs).continuousAt.comp
    critContinuous.continuousAt).norm

theorem weightIntegrable (k : ℕ) {r a b : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) :
    IntegrableOn (weight k r) (Ioc a b) := by
  have hden (t : ℝ) : ‖critical t‖ ≠ 0 := by linarith [criticalHalf t]
  have hu : Continuous (fun t => Z t ^ k / ‖critical t‖) :=
    (zetaLineContinuous.pow k).div critContinuous.norm hden
  have hw : Measurable (weight k r) := by
    unfold weight
    exact hu.measurable.mul (measurable_const.min ((measurable_const.div measurable_id).pow_const _))
  have hu' : IntegrableOn (fun t => Z t ^ k / ‖critical t‖) (Ioc a b) := hu.integrableOn_Ioc
  apply Integrable.mono' hu' hw.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' := ha.trans_lt ht.1
  have hz : 0 ≤ Z t := norm_nonneg _
  rw [Real.norm_eq_abs, weight, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)

theorem lowMoment (k : ℕ) (r : ℝ) (hr : 0 ≤ r) (hlo : ZetaLow) :
    J k r 32 ≤ 64 * 34^k := by
  have hi : IntegrableOn (fun _ : ℝ => (2:ℝ) * 34^k) (Ioc (0:ℝ) 32) :=
    continuous_const.integrableOn_Ioc
  unfold J
  apply le_trans (setIntegral_mono_on (weightIntegrable k hr le_rfl) hi measurableSet_Ioc ?_)
  · rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]
    ring_nf
    exact le_rfl
  intro t ht
  have hz : 0 ≤ Z t := norm_nonneg _
  unfold weight
  apply (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans
  have hp : 0 < ‖critical t‖ := by linarith [criticalHalf t]
  apply (div_le_iff₀ hp).mpr
  exact (pow_le_pow_left₀ hz (hlo t ht) k).trans
    (by linarith only [mul_le_mul_of_nonneg_left (criticalHalf t) (by positivity : (0:ℝ) ≤ 34^k)])

private theorem largeLog {T : ℝ} (ht : 32 ≤ T) : 6 ≤ Real.log T + 3 := by
  have he : Real.exp 3 ≤ T := by
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 3
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  have h₀ := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp] at h₀
  linarith

theorem f4Coarse {u : ℝ} (hu : 6 ≤ u) : f4 u ≤ 9 * u^4 := by
  have hu' : 0 < u := by linarith
  have hsq : 2.3 ≤ Real.sqrt u := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hu'.le]
    linarith
  have h : 0.62 * Real.sqrt u + 5.4 ≤ 3 * Real.sqrt u := by linarith
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
    (by positivity : 0 ≤ u^3)).trans_eq
  rw [mul_pow, Real.sq_sqrt hu'.le]
  ring


private def blockFactor (k : ℕ) (r T : ℝ) : ℝ :=
  (1000 * T^(1/6:ℝ) * (Real.log T + 3))^(k-4) / T * min 1 ((r/T)^(k+2))

private theorem blockPointwise (k : ℕ) (hk : 5 ≤ k) {r T : ℝ} (hr : 0 ≤ r)
    (hT : 32 ≤ T) (h6 : ZetaSixth) (t : ℝ) (ht : t ∈ Ioc T (2*T)) :
    weight k r t ≤ blockFactor k r T * Z t^4 := by
  have hT' : 0 < T := by linarith
  have ht' := hT'.trans ht.1
  have hu : 0 < Real.log T + 3 := by linarith [largeLog hT]
  have hz : 0 ≤ Z t := norm_nonneg _
  have hden : T ≤ ‖critical t‖ :=
    ht.1.le.trans ((critIm t).symm.trans_le (Complex.im_le_norm _))
  have hpow : Z t^k ≤ (1000 * T^(1/6:ℝ) * (Real.log T + 3))^(k-4) * Z t^4 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hz (h6 T hT t ht) (k-4)) (pow_nonneg hz 4))
    rw [← pow_add, Nat.sub_add_cancel (by omega : 4 ≤ k)]
  have hmin := min_le_min (le_refl (1:ℝ))
    (pow_le_pow_left₀ (div_nonneg hr ht'.le) (div_le_div_of_nonneg_left hr hT' ht.1.le) (k+2))
  unfold weight blockFactor
  apply (mul_le_mul (div_le_div₀ (by positivity) hpow hT' hden) hmin
    (by positivity) (by positivity)).trans_eq
  ring

private theorem blockAlgebra (k : ℕ) (hk : 5 ≤ k) {r T : ℝ} (hT : 0 < T) :
    blockFactor k r T * (T * (9 * (Real.log T + 3)^4)) =
      9 * 1000^(k-4) * T ^ gP k * (Real.log T + 3)^k * min 1 ((r/T)^(k+2)) := by
  have hp : (T ^ (1/6:ℝ))^(k-4) = T ^ gP k := by
    rw [← Real.rpow_mul_natCast hT.le, gP, Nat.cast_sub (by omega : 4 ≤ k)]
    congr 1
    push_cast
    ring
  have hu : (Real.log T + 3)^k = (Real.log T + 3)^(k-4) * (Real.log T + 3)^4 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 4 ≤ k)]
  rw [blockFactor, mul_pow, mul_pow, hp, hu]
  field_simp

theorem highMoment (k : ℕ) (hk : 5 ≤ k) (r T : ℝ) (hr : 0 ≤ r) (hT : 32 ≤ T)
    (h4 : ZetaFourth) (h6 : ZetaSixth) :
    J k r (2*T) - J k r T ≤
      9 * 1000^(k-4) * T ^ gP k * (Real.log T + 3)^k * min 1 ((r/T)^(k+2)) := by
  have hT' : 0 < T := by linarith
  have hu : 0 < Real.log T + 3 := by linarith [largeLog hT]
  have hC : 0 ≤ blockFactor k r T := by unfold blockFactor; positivity
  have hwi : IntegrableOn (weight k r) (Ioc T (2*T)) := weightIntegrable k hr hT'.le
  have hi : IntegrableOn (fun t => blockFactor k r T * Z t^4) (Ioc T (2*T)) :=
    (continuous_const.mul (zetaLineContinuous.pow 4)).integrableOn_Ioc
  have hle := setIntegral_mono_on hwi hi measurableSet_Ioc (blockPointwise k hk hr hT h6)
  rw [integral_const_mul] at hle
  have hJ : J k r (2*T) = J k r T + ∫ t in Ioc T (2*T), weight k r t := by
    unfold J
    rw [← Ioc_union_Ioc_eq_Ioc hT'.le (by linarith : T ≤ 2*T)]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (weightIntegrable k hr le_rfl) hwi
  rw [hJ, add_sub_cancel_left, ← blockAlgebra k hk hT']
  exact hle.trans (mul_le_mul_of_nonneg_left ((h4 T hT).trans
    (mul_le_mul_of_nonneg_left (f4Coarse (largeLog hT)) hT'.le)) hC)

theorem momentBlocks (k : ℕ) (x : ℝ) (hk : 5 ≤ k) (hx : 2 ≤ x)
    (hlo : ZetaLow) (h4 : ZetaFourth) (h6 : ZetaSixth) : MomentBlocks J k x := by
  have hb : 0 < B k x := by linarith [B_ge_four hk hx]
  have hx' : 0 < x := by linarith
  have hr : 0 ≤ R k x := by unfold R; positivity
  intro _
  exact ⟨lowMoment k _ hr hlo, fun T hT ↦ highMoment k hk _ _ hr hT h4 h6⟩

end Explicit
end
