module
public import Bounds.PoleProof
public import Bounds.Mean
public import Bounds.Fourth
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor

/-! A small-height bound obtained by averaging the fractional part on unit intervals. -/
public section
open Complex MeasureTheory Set
noncomputable section
namespace Explicit
open scoped Classical

private def fracPartIntegral (s : ℂ) :=
  ∫ u in Ioi (1:ℝ), (u:ℂ)^(-(s+1)) * ((u - (⌊u⌋₊:ℝ) : ℝ) : ℂ)

private theorem meanBound (t : ℝ) :
    ‖fracPartIntegral (critical t)‖ ≤ 1 := by
  apply (norm_integral_le_integral_norm _).trans
  refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioi ?_)) fractMean
  intro u hu
  have hu' : 0 < u := zero_lt_one.trans hu
  dsimp only
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu', Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (Nat.floor_le hu'.le))]
  have hre : (-(critical t + 1)).re = -(3/2:ℝ) := by norm_num [critical]
  rw [hre]

private theorem criticalNorm (t : ℝ) : ‖critical t - 1‖ = ‖critical t‖ := by
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
  norm_num [critical]

private theorem lowLinear (t : ℝ) (ht : 0 < t)
    (hfm : ‖fracPartIntegral (critical t)‖ ≤ 1)
    (hp : poleProduct (critical t) = critical t - (critical t-1)*critical t*fracPartIntegral (critical t)) :
    Z t ≤ 3/2 + t := by
  have ht' : critical t ≠ 1 := by
    intro e
    have hi := congrArg Complex.im e
    simp [critical] at hi
    linarith
  have hp' : 0 < ‖critical t - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht')
  have hs : ‖critical t‖ ≤ 1/2 + t := by
    apply (norm_add_le _ _).trans
    simp [abs_of_pos ht]
  rw [poleProduct, Function.update_of_ne ht'] at hp
  apply (mul_le_mul_iff_right₀ hp').mp
  rw [Z, ← norm_mul, hp]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ‖critical t - 1‖ + ‖critical t - 1‖ * (1/2 + t) * 1 := by
      exact add_le_add (criticalNorm t).symm.le
        (mul_le_mul (mul_le_mul_of_nonneg_left hs hp'.le) hfm (norm_nonneg _) (by positivity))
    _ = _ := by ring

theorem smallHeight : SmallZeta := by
  have hs (t : ℝ) (ht : 0 < t) : Z t ≤ 3/2 + t :=
    lowLinear t ht (meanBound t) (poleFormula (by norm_num [critical]))
  constructor
  · intro t ht
    exact (hs t ht.1).trans (by linarith [ht.2])
  · intro t ht
    have ht' : 0 < t := zero_lt_one.trans ht.1
    apply (hs t ht').trans
    nlinarith [Real.sq_sqrt ht'.le, Real.sqrt_nonneg t,
      mul_nonneg (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr ht.2)]

end Explicit
end
