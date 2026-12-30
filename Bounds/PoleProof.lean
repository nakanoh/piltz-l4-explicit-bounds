module
public import Bounds.Contour
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.LSeries.SumCoeff
open Complex Set MeasureTheory Asymptotics Filter
open scoped Topology
public section
noncomputable section
namespace Explicit

private def truncFrac : ℝ → ℂ := (Ioi (1:ℝ)).indicator
  (fun t : ℝ => ((t - (⌊t⌋₊:ℝ) : ℝ) : ℂ))

private theorem truncMeas : Measurable truncFrac := by
  unfold truncFrac
  apply Measurable.indicator _ measurableSet_Ioi
  exact Complex.continuous_ofReal.measurable.comp (measurable_id.sub ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp Nat.measurable_floor))

private theorem truncLe (t : ℝ) : ‖truncFrac t‖ ≤ 1 := by
  by_cases ht : 1 < t
  · rw [truncFrac, indicator_of_mem (mem_Ioi.mpr ht), norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by linarith)))]
    linarith [Nat.lt_floor_add_one t]
  · simp [truncFrac, ht]

private theorem fracDiff {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin truncFrac) (-s) := by
  apply mellin_differentiableAt_of_isBigO_rpow (a:=0) (b:=-s.re-1)
  · exact (locallyIntegrableOn_const (1:ℝ)).mono truncMeas.aestronglyMeasurable
      (.of_forall fun t => by simpa using truncLe t)
  · exact isBigO_of_le _ fun t => by simpa using truncLe t
  · simp [hs]
  · apply IsBigO.of_bound 0
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht
    simp [truncFrac, not_lt.mpr (le_of_lt (mem_Iio.mp ht))]
  · rw [neg_re]; linarith

private theorem fracEq (s : ℂ) :
    mellin truncFrac (-s) = ∫ t in Ioi (1:ℝ), (t:ℂ)^(-(s+1)) *
      ((t - (⌊t⌋₊:ℝ) : ℝ) : ℂ) := by
  simp_rw [mellin, truncFrac, ← indicator_smul, smul_eq_mul, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi zero_le_one), neg_add]
  simp [sub_eq_add_neg]

private theorem fracLe {s : ℂ} (hs : 0 < s.re) :
    ‖mellin truncFrac (-s)‖ ≤ 1 / s.re := by
  have ha : (-(s+1)).re < -1 := by simp; linarith
  rw [fracEq]
  apply (norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt ha zero_lt_one) ?_).trans
  · rw [integral_Ioi_rpow_of_lt ha zero_lt_one, Real.one_rpow, neg_re, add_re, one_re]
    exact le_of_eq (by ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h := truncLe t
    rw [truncFrac, indicator_of_mem ht] at h
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (zero_le_one.trans (le_of_lt ht)) _) h

private theorem poleOnRight (s : ℂ) (hs : 1 < s.re) :
    poleProduct s = s - (s-1)*s*mellin truncFrac (-s) := by
  have h0 : s ≠ 0 := by intro h; norm_num [h] at hs
  have h1 : s ≠ 1 := by intro h; simp [h] at hs
  have hz : riemannZeta s = LSeries (fun _ => 1) s := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs, LSeries]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · simp [hn, Complex.zero_cpow h0]
    · rw [LSeries.term_of_ne_zero hn]
  rw [poleProduct, Function.update_of_ne h1, hz,
    LSeries_eq_mul_integral' _ zero_le_one hs (isBigO_of_le _ (fun n => by simp [Nat.card_Icc]))]
  have ha : (-s).re < -1 := by simpa using hs
  have hb : (-(s+1)).re < -1 := by simp; linarith
  have hi := integrableOn_Ioi_cpow_of_lt ha zero_lt_one
  have hj := (integrableOn_Ioi_cpow_of_lt hb zero_lt_one).mul_bdd
    truncMeas.aestronglyMeasurable (ae_of_all _ truncLe)
  have he : (∫ t : ℝ in Ioi 1, (∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1:ℂ)) *
      (t:ℂ)^(-(s+1))) = (∫ t : ℝ in Ioi 1, (t:ℂ)^(-s)) - mellin truncFrac (-s) := by
    have hh : mellin truncFrac (-s) = ∫ t : ℝ in Ioi 1, (t:ℂ)^(-(s+1)) * truncFrac t := by
      rw [fracEq]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by
        rw [truncFrac, indicator_of_mem ht]
    rw [hh, ← integral_sub hi hj]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' := zero_lt_one.trans (mem_Ioi.mp ht)
    have hpow : (t:ℂ)^(-s) = (t:ℂ) * (t:ℂ)^(-(s+1)) := by
      conv_lhs => rw [show -s = 1 + -(s+1) by ring, Complex.cpow_add _ _ (ofReal_ne_zero.mpr ht'.ne'), Complex.cpow_one]
    dsimp only
    rw [hpow,truncFrac,indicator_of_mem ht]
    simp [Nat.card_Icc]
    ring
  rw [he, integral_Ioi_cpow_of_lt ha zero_lt_one, ofReal_one, one_cpow]
  have hn : -s + 1 ≠ 0 := by intro h; apply h1; linear_combination -h
  field_simp
  ring

theorem poleFormula {s : ℂ} (hs : 0 < s.re) :
    poleProduct s = s - (s-1)*s*(∫ t in Set.Ioi (1:ℝ), (t:ℂ)^(-(s+1)) *
      ((t - (⌊t⌋₊:ℝ) : ℝ) : ℂ)) := by
  rw [← fracEq]
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ (fun z : ℂ => z - (z-1)*z*mellin truncFrac (-z))
      {z | 0 < z.re} := by
    intro z hz
    have he : DifferentiableAt ℂ (fun x : ℂ => mellin truncFrac (-x)) z :=
      (fracDiff hz).comp z differentiableAt_id.neg
    exact (differentiableAt_id.sub (((differentiableAt_id.sub_const 1).mul
      differentiableAt_id).mul he)).differentiableWithinAt
  have h2 : 1 < (2:ℂ).re := by norm_num
  have hev : poleProduct =ᶠ[𝓝 (2:ℂ)] (fun z : ℂ => z - (z-1)*z*mellin truncFrac (-z)) := by
    filter_upwards [continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds h2)] with z hz
    exact poleOnRight z hz
  exact (poleProduct_diff.differentiableOn.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (hd.analyticOnNhd ho) (convex_halfSpace_re_gt 0).isPreconnected
    (zero_lt_one.trans h2) hev hs

theorem fracBound {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Set.Ioi (1:ℝ), (t:ℂ)^(-(s+1)) * ((t - (⌊t⌋₊:ℝ) : ℝ) : ℂ)‖ ≤ 1 / s.re := by
  rw [← fracEq]
  exact fracLe hs

theorem poleEstimate : PoleBound := by
  intro s hs
  have hr : 1 - ‖s - 1‖ ≤ s.re := by
    have h := Complex.re_le_norm (1 - s)
    rw [sub_re, one_re, norm_sub_rev] at h
    linarith
  have hpos : 0 < 1 - ‖s - 1‖ := by linarith
  have hs' := hpos.trans_le hr
  have hnorm : ‖s‖ ≤ 1 + ‖s - 1‖ := by
    have h := norm_add_le (1:ℂ) (s-1)
    rw [add_sub_cancel, norm_one] at h
    exact h
  rw [poleFormula hs']
  apply (norm_sub_le _ _).trans
  refine add_le_add hnorm ?_
  rw [norm_mul, norm_mul, mul_comm ‖s-1‖, div_eq_mul_one_div]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    ((fracBound hs').trans (one_div_le_one_div_of_le hpos hr)) (norm_nonneg _) (by positivity)

end Explicit
