module

public import Bounds.Blocks
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The order-four low interval and weighted high blocks

The two pointwise bounds on the low interval imply a coarse bound for
all orders and the sharper integrated bound needed at order four.
-/
@[expose] public section
noncomputable section
namespace Explicit
open MeasureTheory Set

def SmallZeta : Prop :=
  (∀ t ∈ Ioc (0:ℝ) 1, Z t ≤ 5) ∧ ∀ t ∈ Ioc (1:ℝ) 32, Z t ≤ 6 * Real.sqrt t

theorem SmallZeta.low (hs : SmallZeta) : ZetaLow := by
  intro t ht
  rcases le_or_gt t 1 with hle | hgt
  · exact (hs.1 t ⟨ht.1, hle⟩).trans (by norm_num)
  apply (hs.2 t ⟨hgt, ht.2⟩).trans
  apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
  rw [mul_pow, Real.sq_sqrt ht.1.le]
  linarith [ht.2]

private theorem critTime (t : ℝ) : t ≤ ‖critical t‖ := by
  have he : (critical t).im = t := by norm_num [critical]
  exact he.symm.trans_le (Complex.im_le_norm _)

private theorem lowOne (r : ℝ) (hr : 0 ≤ r) (hs : SmallZeta) :
    J 4 r 1 ≤ 1250 := by
  have hi : IntegrableOn (fun _ : ℝ => (1250:ℝ)) (Ioc (0:ℝ) 1) :=
    continuous_const.integrableOn_Ioc
  unfold J
  apply le_trans (setIntegral_mono_on (weightIntegrable 4 hr le_rfl) hi measurableSet_Ioc ?_)
  · rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]
    norm_num
  intro t ht
  have hz : 0 ≤ Z t := norm_nonneg _
  unfold weight
  apply (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans
  have hp : 0 < ‖critical t‖ := by linarith [criticalHalf t]
  apply (div_le_iff₀ hp).mpr
  have hc := pow_le_pow_left₀ hz (hs.1 t ht) 4
  linarith only [criticalHalf t, hc]

private theorem oneTo32 (r : ℝ) (hr : 0 ≤ r) (hs : SmallZeta) :
    (∫ t in Ioc (1:ℝ) 32, weight 4 r t) ≤ 1296 * ((32^2 - 1^2) / 2) := by
  have hi : IntegrableOn (fun t : ℝ => (1296:ℝ) * t) (Ioc (1:ℝ) 32) :=
    (continuous_const.mul continuous_id).integrableOn_Ioc
  apply le_trans (setIntegral_mono_on (weightIntegrable 4 hr zero_le_one) hi measurableSet_Ioc ?_)
  · rw [integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 32),
        _root_.integral_id]
  intro t ht
  have ht' := zero_lt_one.trans ht.1
  have hz : 0 ≤ Z t := norm_nonneg _
  unfold weight
  apply (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans
  apply (div_le_iff₀ (ht'.trans_le (critTime t))).mpr
  apply (pow_le_pow_left₀ hz (hs.2 t ht) 4).trans
  have hsqrt : (Real.sqrt t)^4 = t^2 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt ht'.le]
  rw [mul_pow, hsqrt]
  linarith only [mul_le_mul_of_nonneg_left (critTime t) ht'.le]

theorem smallFourth (r : ℝ) (hr : 0 ≤ r) (hs : SmallZeta) :
    J 4 r 32 ≤ 700000 := by
  have h : J 4 r 32 = J 4 r 1 + ∫ t in Ioc (1:ℝ) 32, weight 4 r t := by
    unfold J
    rw [← Ioc_union_Ioc_eq_Ioc zero_le_one (by norm_num : (1:ℝ) ≤ 32)]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (weightIntegrable 4 hr le_rfl) (weightIntegrable 4 hr zero_le_one)
  rw [h]
  exact (add_le_add (lowOne r hr hs) (oneTo32 r hr hs)).trans (by norm_num)


theorem highFourth (r T : ℝ) (hr : 0 ≤ r) (hT : 32 ≤ T) (h4 : ZetaFourth) :
    J 4 r (2*T) - J 4 r T ≤ min 1 ((r/T)^6) * f4 (Real.log T + 3) := by
  have hT' : 0 < T := by linarith
  let C := min 1 ((r/T)^6) / T
  have hC : 0 ≤ C := by unfold C; positivity
  have hwi : IntegrableOn (weight 4 r) (Ioc T (2*T)) := weightIntegrable 4 hr hT'.le
  have hi : IntegrableOn (fun t => C * Z t^4) (Ioc T (2*T)) :=
    (continuous_const.mul (zetaLineContinuous.pow 4)).integrableOn_Ioc
  have hpoint (t : ℝ) (ht : t ∈ Ioc T (2*T)) : weight 4 r t ≤ C * Z t^4 := by
    have ht' := hT'.trans ht.1
    have hz : 0 ≤ Z t := norm_nonneg _
    have hmin := min_le_min (le_refl (1:ℝ))
      (pow_le_pow_left₀ (div_nonneg hr ht'.le) (div_le_div_of_nonneg_left hr hT' ht.1.le) 6)
    have hd := div_le_div_of_nonneg_left (pow_nonneg hz 4) hT' (ht.1.le.trans (critTime t))
    unfold weight C
    apply (mul_le_mul hd hmin (by positivity) (by positivity)).trans_eq
    ring
  have hle := setIntegral_mono_on hwi hi measurableSet_Ioc hpoint
  rw [integral_const_mul] at hle
  have hJ : J 4 r (2*T) = J 4 r T + ∫ t in Ioc T (2*T), weight 4 r t := by
    unfold J
    rw [← Ioc_union_Ioc_eq_Ioc hT'.le (by linarith : T ≤ 2*T)]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (weightIntegrable 4 hr le_rfl) hwi
  rw [hJ, add_sub_cancel_left]
  apply (hle.trans (mul_le_mul_of_nonneg_left (h4 T hT) hC)).trans_eq
  unfold C
  rw [← mul_assoc, div_mul_cancel₀ _ hT'.ne']

end Explicit
end
