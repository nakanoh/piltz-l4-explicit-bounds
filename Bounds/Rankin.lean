module

public import Bounds.Arithmetic
public import Bounds.General
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An elementary Rankin estimate for the ordered divisor sum

An adjacent-power inequality gives the entire finite harmonic estimate.
An arbitrary positive tilt t then controls each stage of the recursion.
The optimized tilt (k-1)/log x supplies the counting input to Theorem II.
-/

@[expose] public section
namespace Explicit
open Finset

private theorem adjacentPower (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    1 / (a+1)^(1+t) ≤ (1 / a^t - 1 / (a+1)^t) / t := by
  have hb : 0 < a+1 := by positivity
  have hlog : 1 / (a + 1) ≤ Real.log ((a + 1)/a) := by
    have H := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne', show a / (a+1) - 1 = -(1 / (a+1)) by
      field_simp; ring] at H
    rw [Real.log_div hb.ne' ha.ne']
    linarith only [H]
  have hratio : 1 / (a+1) * t + 1 ≤ (a+1)^t / a^t := by
    rw [← Real.div_rpow hb.le ha.le, Real.rpow_def_of_pos (div_pos hb ha)]
    exact (add_le_add_left (mul_le_mul_of_nonneg_right hlog ht.le) 1).trans
      (Real.add_one_le_exp _)
  rw [Real.rpow_add hb, Real.rpow_one]
  field_simp at hratio ⊢
  linarith only [hratio]

theorem harmonicTilt (n : ℕ) (t : ℝ) (ht : 0 < t) :
    (∑ a ∈ Icc 1 n, 1 / (a : ℝ)^(1+t)) ≤ 1 + 1 / t := by
  by_cases hn : n = 0
  · subst n
    simp only [show Icc 1 0 = (∅ : Finset ℕ) by decide, sum_empty]
    positivity
  have hn' := Nat.one_le_iff_ne_zero.mpr hn
  suffices aux : (∑ a ∈ Icc 1 n, 1 / (a : ℝ)^(1+t)) ≤
      1 + (1 - 1 / (n:ℝ)^t) / t by
    exact aux.trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) ht.le))
  clear hn
  induction n, hn' using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have H := adjacentPower n t (Nat.cast_pos.mpr hn) ht
    rw [sum_Icc_succ_top (by omega), Nat.cast_succ]
    exact (add_le_add ih H).trans_eq (by ring)

private def countNat (k n : ℕ) : ℕ :=
  ∑ a ∈ Icc 1 n, piltzDivisor k a

private theorem step (k n : ℕ) :
    countNat (k+1) n = ∑ a ∈ Icc 1 n, countNat k (n/a) :=
  sumStep k n

private theorem rankinAux (k n : ℕ) (t : ℝ) (ht : 0 < t) :
    (countNat (k+1) n : ℝ) ≤ (n:ℝ)^(1+t) * (1 + 1/t)^k := by
  induction k generalizing n with
  | zero =>
    rw [step, pow_zero, mul_one]
    have base : (∑ a ∈ Icc 1 n, countNat 0 (n/a)) ≤ n := by
      calc
        _ ≤ ∑ _a ∈ Icc 1 n, 1 := by
          refine sum_le_sum fun a _ ↦ ?_
          simp [countNat, piltzDivisor]
          split <;> omega
        _ = n := by simp [Nat.card_Icc]
    apply (Nat.cast_le.mpr base).trans
    by_cases hn : n = 0
    · rw [hn, Nat.cast_zero]
      exact Real.rpow_nonneg le_rfl _
    exact Real.self_le_rpow_of_one_le (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn))
      (le_add_of_nonneg_right ht.le)
  | succ k ih =>
    rw [step (k+1), Nat.cast_sum, pow_succ, ← mul_assoc]
    have hp : 0 ≤ (n:ℝ)^(1+t) * (1 + 1/t)^k := by positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left (harmonicTilt n t ht) hp)
    rw [mul_sum]
    refine sum_le_sum fun a ha ↦ (ih (n/a)).trans ?_
    have ha' : 0 < (a:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp ha).1
    have hdiv : ((n/a:ℕ):ℝ) ≤ (n:ℝ) / a := by
      apply (le_div_iff₀ ha').mpr
      exact_mod_cast Nat.div_mul_le_self n a
    apply (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hdiv (by positivity : (0:ℝ) ≤ 1+t))
      (by positivity : 0 ≤ (1 + 1/t)^k)).trans_eq
    rw [Real.div_rpow (Nat.cast_nonneg n) ha'.le]
    ring

theorem rankinEstimate (k : ℕ) (x t : ℝ) (hx : 0 ≤ x) (ht : 0 < t) :
    piltzSummatory (k+1) x ≤ x^(1+t) * (1 + 1/t)^k := by
  rw [piltzSummatory, ← Nat.cast_sum]
  apply (rankinAux k ⌊x⌋₊ t ht).trans
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hx) (by positivity)) (by positivity)

theorem countSize (k : ℕ) (x : ℝ) (hk : 5 ≤ k) (hx : 2 ≤ x) :
    CountSize piltzSummatory k x := by
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : 1 < x := by linarith
  have hx' := zero_lt_one.trans h₁
  have hl := Real.log_pos h₁
  let t := ((k:ℝ) - 1) / Real.log x
  have ht : 0 < t := div_pos (by linarith) hl
  have hb : 1 + 1/t ≤ B k x := by
    unfold B t
    rw [one_div_div]
    linarith
  have hpow : x^(1+t) = x * Real.exp 1 ^ (k-1) := by
    rw [Real.rpow_add hx', Real.rpow_one, Real.rpow_def_of_pos hx',
      ← Real.exp_nat_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, mul_one]
    unfold t
    rw [mul_div_cancel₀ _ hl.ne']
  refine ⟨?_, ?_⟩
  · unfold piltzSummatory
    exact sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have H := rankinEstimate (k-1) x t hx'.le ht
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k), hpow] at H
  apply H.trans
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (by positivity)

end Explicit
