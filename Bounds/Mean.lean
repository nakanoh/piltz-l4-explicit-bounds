module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open Set MeasureTheory
noncomputable section
namespace Explicit

theorem fractMean_integrable :
    IntegrableOn (fun t : ℝ => t ^ (-(3/2:ℝ)) * (t - (⌊t⌋₊:ℝ))) (Ioi (1:ℝ)) volume := by
  apply (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) zero_lt_one).mono'
  · have hc : Measurable (fun n : ℕ => (n:ℝ)) := measurable_of_countable _
    exact ((measurable_id.pow_const _).mul (measurable_id.sub
      (hc.comp Nat.measurable_floor))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := zero_le_one.trans (le_of_lt ht)
    have hw : 0 ≤ t ^ (-(3/2:ℝ)) := Real.rpow_nonneg ht0 _
    rw [Real.norm_of_nonneg (mul_nonneg hw (sub_nonneg.mpr (Nat.floor_le ht0)))]
    exact mul_le_of_le_one_right hw (by linarith [Nat.lt_floor_add_one t])

private theorem fractCell (n : ℕ) :
    (∫ t in Ioc ((n:ℝ)+1) (n+1+1:ℝ),
      t ^ (-(3/2:ℝ)) * (t - (⌊t⌋₊:ℝ)) - t ^ (-(3/2:ℝ)) / 2) ≤ 0 := by
  let m := (n:ℝ)+1+1/2
  let w := m ^ (-(3/2:ℝ))
  have hi := fractMean_integrable.sub
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) zero_lt_one).div_const 2)
  have hsub : Ioc ((n:ℝ)+1) (n+1+1:ℝ) ⊆ Ioi (1:ℝ) :=
    fun t ht => lt_of_le_of_lt (by simp) ht.1
  have hg : Continuous (fun t : ℝ => w * (t - m)) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  apply (setIntegral_mono_on (hi.mono_set hsub) hg.integrableOn_Ioc measurableSet_Ioc ?_).trans
  · rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith : (n:ℝ)+1 ≤ n+1+1),
        intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun _ => m)
          (continuous_id.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _),
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
    unfold m
    exact le_of_eq (by ring)
  · intro t ht
    have ht0 : 0 < t := lt_trans zero_lt_one (hsub ht)
    have hf : (n:ℝ)+1 ≤ (⌊t⌋₊:ℝ) := by
      have h : n+1 ≤ ⌊t⌋₊ := Nat.le_floor (by push_cast; exact ht.1.le)
      exact_mod_cast h
    have hw := Real.rpow_nonneg ht0.le (-(3/2:ℝ))
    calc
      _ ≤ t ^ (-(3/2:ℝ)) * (t - m) := by
        dsimp [m]; nlinarith [mul_le_mul_of_nonneg_left hf hw]
      _ ≤ w * (t - m) := by
        rcases le_total t m with h | h
        · exact mul_le_mul_of_nonpos_right (Real.rpow_le_rpow_of_nonpos ht0 h (by norm_num))
            (sub_nonpos.mpr h)
        · exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos (by unfold m; positivity) h (by norm_num))
            (sub_nonneg.mpr h)

/-- Each unit interval contributes at most half of the integral of the
decreasing weight, by comparison with its value at the midpoint. -/
theorem fractMean :
    (∫ t in Ioi (1:ℝ), t ^ (-(3/2:ℝ)) * (t - (⌊t⌋₊:ℝ))) ≤ 1 := by
  let S (n : ℕ) := Ioc ((n:ℝ)+1) (n+1+1:ℝ)
  have hcover : (⋃ n : ℕ, S n) = Ioi 1 := by
    ext t
    rw [mem_iUnion, mem_Ioi]
    constructor
    · rintro ⟨n, hn⟩
      exact lt_of_le_of_lt (by simp) hn.1
    · intro ht
      have h : 2 ≤ ⌈t⌉₊ := by
        by_contra! hc
        have hb : ⌈t⌉₊ ≤ 1 := by omega
        exact ht.not_ge (by simpa using Nat.ceil_le.mp hb)
      refine ⟨⌈t⌉₊-2, ?_⟩
      simp only [S, mem_Ioc, Nat.cast_sub h, Nat.cast_ofNat]
      constructor <;> linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ t), Nat.le_ceil t]
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact Ioc_disjoint_Ioc_of_le (by exact_mod_cast Nat.add_le_add_right h 1)
    · exact (Ioc_disjoint_Ioc_of_le (by exact_mod_cast Nat.add_le_add_right h 1)).symm
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) zero_lt_one
  have hj := fractMean_integrable.sub (hi.div_const 2)
  have hk :
      (∫ t in Ioi (1:ℝ),
        t ^ (-(3/2:ℝ)) * (t - (⌊t⌋₊:ℝ)) - t ^ (-(3/2:ℝ)) / 2) ≤ 0 := by
    rw [← hcover, integral_iUnion (fun _ => measurableSet_Ioc) hd
      (by rw [hcover]; exact hj)]
    exact tsum_nonpos fractCell
  rw [integral_sub fractMean_integrable (hi.div_const 2), integral_div,
    integral_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) zero_lt_one,
    Real.one_rpow] at hk
  linarith

end Explicit
