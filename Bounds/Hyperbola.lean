module

public import Bounds.Arithmetic
public import Bounds.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The finite sum in the intermediate range

The diagonal square and the finite sum in (9) follow from the twofold
pointwise estimate. The weighted divisor bound is proved by reindexing
the divisor pairs and telescoping twice.
-/

@[expose] public section
namespace Explicit
open Finset

private theorem rootSum (m : ℕ) :
    (∑ i ∈ Icc 1 m, 1 / Real.sqrt i) ≤ 2 * Real.sqrt m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : 0 < (m : ℝ) + 1 := by positivity
    have step : 1 / Real.sqrt (m+1) ≤
        2 * Real.sqrt (m+1) - 2 * Real.sqrt m := by
      rw [div_le_iff₀ (Real.sqrt_pos_of_pos hm)]
      nlinarith only [Real.sq_sqrt hm.le, Real.sq_sqrt (Nat.cast_nonneg m),
        sq_nonneg (Real.sqrt ((m:ℝ)+1) - Real.sqrt m)]
    rw [sum_Icc_succ_top (by omega), Nat.cast_succ]
    linarith only [ih, step]

private theorem harmonicSum (m : ℕ) (hm : 1 ≤ m) :
    (∑ i ∈ Icc 1 m, 1 / (i:ℝ)) ≤ 1 + Real.log m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
    have hp' : 0 < (m:ℝ)+1 := by positivity
    have st := Real.log_le_sub_one_of_pos (div_pos hp hp')
    rw [Real.log_div hp.ne' hp'.ne',
      show (m:ℝ)/(m+1)-1 = -(1/(m+1:ℝ)) by field_simp; ring] at st
    rw [sum_Icc_succ_top (by omega), Nat.cast_succ]
    linarith only [st, ih]

private theorem weightedPairs (n : ℕ) :
    (∑ t ∈ Icc 1 n, (piltzDivisor 2 t : ℝ) / Real.sqrt t) =
      ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 (n/i),
        (piltzDivisor 1 j : ℝ) / Real.sqrt ↑(i*j) := by
  have hp (t : ℕ) : piltzDivisor 2 t =
      ∑ p ∈ t.divisorsAntidiagonal, piltzDivisor 1 p.2 := by
    rw [piltzDivisor, Nat.sum_divisorsAntidiagonal' (fun _ d => piltzDivisor 1 d)]
  simp only [hp, Nat.cast_sum, div_eq_mul_inv, sum_mul, sum_sigma']
  refine sum_nbij' (fun z ↦ ⟨z.2.1, z.2.2⟩) (fun z ↦ ⟨z.1*z.2, (z.1,z.2)⟩)
    ?_ ?_ ?_ (fun _ _ ↦ rfl) ?_
  · rintro ⟨t,a,b⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at h
    obtain ⟨⟨_, hle⟩, rfl, hne⟩ := h
    have ha := Nat.one_le_iff_ne_zero.mpr (left_ne_zero_of_mul hne)
    have hb := Nat.one_le_iff_ne_zero.mpr (right_ne_zero_of_mul hne)
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨ha,(Nat.le_mul_of_pos_right a hb).trans hle⟩,
      mem_Icc.mpr ⟨hb,(Nat.le_div_iff_mul_le ha).mpr ((Nat.mul_comm b a).trans_le hle)⟩⟩
  · rintro ⟨a,b⟩ h
    simp only [mem_sigma, mem_Icc] at h
    have hpos : 0 < a*b := Nat.mul_pos h.1.1 h.2.1
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos,(Nat.mul_comm a b).trans_le
      ((Nat.le_div_iff_mul_le h.1.1).mp h.2.2)⟩, Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hpos.ne'⟩⟩
  · rintro ⟨t,a,b⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at h
    obtain ⟨_,rfl,_⟩ := h
    rfl
  · rintro ⟨t,a,b⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at h
    obtain ⟨_,rfl,_⟩ := h
    rfl

/-- Weighted twofold divisor sum at a real cutoff, including the endpoint. -/
theorem weightedTwo (y : ℝ) (hy : 1 ≤ y) :
    (∑ t ∈ Icc 1 ⌊y⌋₊, (piltzDivisor 2 t : ℝ) / Real.sqrt t) ≤
      2 * Real.sqrt y * (1 + Real.log y) := by
  have hy' := zero_le_one.trans hy
  have hm := Nat.floor_pos.mpr hy
  have hfloor := Nat.floor_le hy'
  have hl := Real.log_le_log (Nat.cast_pos.mpr hm) hfloor
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((harmonicSum _ hm).trans (add_le_add le_rfl hl)) (by positivity))
  rw [weightedPairs, mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  have hip : 0 < (i:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hi).1
  have hd : ((⌊y⌋₊/i : ℕ) : ℝ) ≤ y / i := by
    rw [le_div_iff₀ hip, ← Nat.cast_mul]
    exact (Nat.cast_le.mpr (Nat.div_mul_le_self _ _)).trans hfloor
  calc
    _ = 1 / Real.sqrt i * ∑ j ∈ Icc 1 (⌊y⌋₊/i), 1 / Real.sqrt j := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have h1 : 1 ∈ j.divisors := Nat.one_mem_divisors.mpr
        (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hj).1)
      have hj' : piltzDivisor 1 j = 1 := by simp [piltzDivisor, h1]
      rw [hj', Nat.cast_one, Nat.cast_mul, Real.sqrt_mul hip.le, div_mul_div_comm, one_mul]
    _ ≤ 1 / Real.sqrt i * (2 * Real.sqrt (y / i)) :=
      mul_le_mul_of_nonneg_left ((rootSum _).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (by norm_num))) (by positivity)
    _ = _ := by
      rw [Real.sqrt_div hy']
      have hs := Real.sqrt_pos_of_pos hip
      field_simp
      rw [Real.sq_sqrt hip.le]

/-- The finite sum against the twofold error in (9). -/
noncomputable def smallSum (e : ℝ → ℝ) (x : ℝ) :=
  ∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, (piltzDivisor 2 n : ℝ) * e (x / n)

/-- A pointwise estimate for the twofold error gives the full finite-sum budget. -/
theorem smallSumBound {e : ℝ → ℝ} {x : ℝ} (hx : 2 ≤ x)
    (he : ∀ t : ℝ, Real.sqrt x ≤ t → |e t| ≤ 2.5 * Real.sqrt t) :
    |2 * smallSum e x| ≤ (10 * (1 + Real.log x / 2)) * x ^ (3/4 : ℝ) := by
  have hx₀ : 0 < x := by linarith
  have hy : 1 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hp : Real.sqrt x * Real.sqrt (Real.sqrt x) = x ^ (3/4 : ℝ) := by
    simp only [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hx₀.le, ← Real.rpow_add hx₀]
    norm_num
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), smallSum]
  calc
    _ ≤ 2 * (2.5 * Real.sqrt x *
        ∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, (piltzDivisor 2 n : ℝ) / Real.sqrt n) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (abs_sum_le_sum_abs _ _).trans
      rw [mul_sum]
      refine sum_le_sum fun n hn ↦ ?_
      have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hn).1
      have hnx : (n:ℝ) ≤ Real.sqrt x := (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp
        (mem_Icc.mp hn).2
      have hdiv : Real.sqrt x ≤ x / n := by
        rw [le_div_iff₀ hn']
        exact (mul_le_mul_of_nonneg_left hnx (Real.sqrt_nonneg x)).trans_eq
          (Real.mul_self_sqrt hx₀.le)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      apply (mul_le_mul_of_nonneg_left (he _ hdiv) (Nat.cast_nonneg _)).trans_eq
      rw [Real.sqrt_div hx₀.le]
      ring
    _ ≤ 2 * (2.5 * Real.sqrt x * (2 * Real.sqrt (Real.sqrt x) *
        (1 + Real.log (Real.sqrt x)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (weightedTwo _ hy) (by positivity)) (by norm_num)
    _ = _ := by rw [Real.log_sqrt hx₀.le, ← hp]; ring

/-- The three analytic inputs to the middle range are the exact identity (9),
the tail estimate and the twofold pointwise estimate on its full ray. -/
def HyperbolaInputs (E e J : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x → 8 ≤ Real.log x → Real.log x ≤ 32 →
    E x = 2 * smallSum e x - (e (Real.sqrt x))^2 - 2*x*J x ∧
    |2*x*J x| ≤ (5 * (Real.log x + 4 * 0.578 + 4)) * x ^ (3/4 : ℝ) ∧
    ∀ t : ℝ, Real.sqrt x ≤ t → |e t| ≤ 2.5 * Real.sqrt t

theorem toMiddle {E e J : ℝ → ℝ} (h : HyperbolaInputs E e J) :
    MiddleInput E (smallSum e) (fun x => e (Real.sqrt x)) J := by
  intro x hx hl hu
  obtain ⟨hid, hJ, he⟩ := h x hx hl hu
  refine ⟨hid, smallSumBound hx he, ?_, hJ⟩
  refine (pow_le_pow_left₀ (abs_nonneg _) (he _ le_rfl) 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  norm_num

end Explicit
