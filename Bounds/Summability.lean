module

public import Bounds.Dyadic
public import Bounds.Blocks
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Convergence of the smoothed integral from the local block bounds

The low interval is compact. On the remaining intervals the sixth-power
cutoff makes the sum of the integrals of the norms finite.
-/

public section
namespace Explicit
open MeasureTheory Set

private theorem lowerHeight (i : ℕ) : 32 ≤ height4 i :=
  le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))

private theorem logHeight (i : ℕ) : Real.log (height4 i) + 3 = blockU i := by
  unfold height4 blockU
  rw [Real.log_mul (by norm_num) (by positivity), show (32:ℝ) = 2^5 by norm_num,
    Real.log_pow, Real.log_pow]
  push_cast
  ring

private theorem heightCover :
    ⋃ i : ℕ, Ioc (height4 i) (2 * height4 i) = Ioi (32:ℝ) := by
  ext t
  simp only [mem_iUnion, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨i,hi,_⟩
    exact (lowerHeight i).trans_lt hi
  · intro ht
    have hb : ∃ i : ℕ, t ≤ height4 i := by
      obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt t (by norm_num : (1:ℝ) < 2)
      exact ⟨i, hi.le.trans (le_mul_of_one_le_left (by positivity) (by norm_num))⟩
    have h := Nat.find_spec hb
    cases he : Nat.find hb with
    | zero => rw [he, height4] at h; norm_num at h; linarith
    | succ i =>
      have hl := Nat.find_min hb (show i < Nat.find hb by omega)
      rw [he, show height4 (i+1) = 2 * height4 i by unfold height4; rw [pow_succ]; ring] at h
      exact ⟨i, lt_of_not_ge hl, h⟩

theorem fourthIntegrable (r : ℝ) (hr : 0 ≤ r)
    (hb : ∀ T : ℝ, 32 ≤ T →
      J 4 r (2*T) - J 4 r T ≤ min 1 ((r/T)^6) * f4 (Real.log T + 3)) :
    IntegrableOn (weight 4 r) (Ioi 0) := by
  have hlow : IntegrableOn (weight 4 r) (Ioc 0 32) := weightIntegrable 4 hr le_rfl
  have split : Ioi (0:ℝ) = Ioc 0 32 ∪ Ioi 32 := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioc]; grind
  rw [split, ← heightCover]
  refine hlow.union (integrableOn_iUnion_of_summable_integral_norm
    (fun i => weightIntegrable _ hr (le_trans (by norm_num) (lowerHeight i))) ?_)
  apply summable_of_sum_range_le (c := (r/32)^6 * (1.2 * f4 (blockU 0)))
    (fun _ => integral_nonneg fun _ => norm_nonneg _)
  intro n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (dampedSum 0 n) (by positivity : 0 ≤ (r/32)^6))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [zero_add]
  let T := height4 i
  have hT : 32 ≤ T := lowerHeight i
  have ht : 0 < T := by linarith
  have hin : IntegrableOn (weight 4 r) (Ioc T (2*T)) := weightIntegrable _ hr ht.le
  have hJ : J 4 r (2*T) = J 4 r T + ∫ t in Ioc T (2*T), weight 4 r t := by
    unfold J
    rw [← Ioc_union_Ioc_eq_Ioc ht.le (by linarith : T ≤ 2*T)]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (weightIntegrable _ hr le_rfl) hin
  have hnorm : (∫ t in Ioc T (2*T), ‖weight 4 r t‖) = J 4 r (2*T) - J 4 r T := by
    rw [hJ, add_sub_cancel_left]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht'
    have ht0 := ht.trans ht'.1
    change ‖weight 4 r t‖ = weight 4 r t
    rw [Real.norm_eq_abs]
    apply abs_of_nonneg
    unfold weight Z
    positivity
  rw [hnorm]
  refine (hb T hT).trans ?_
  have hf : 0 ≤ f4 (Real.log T + 3) := by
    have := Real.log_nonneg (by linarith : 1 ≤ T)
    unfold f4
    positivity
  apply (mul_le_mul_of_nonneg_right (min_le_right _ _) hf).trans_eq
  rw [show Real.log T + 3 = blockU i from logHeight i]
  have he : (r/T)^6 = (r/32)^6 / 64^i := by
    unfold T height4
    rw [← div_div, div_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [he]
  ring

end Explicit
