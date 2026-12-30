module

public import Bounds.Arithmetic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Exact counts by quotient intervals

For fixed n, every index from i to n/(n/i) gives the same floor quotient.
The recursion fuel is sufficient even if each interval is a singleton.
-/

@[expose] public section
namespace Explicit
open Finset

def chunks (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r+1, i =>
    if n < i then 0 else
    let q := n / i
    let j := n / q
    (j + 1 - i) * f q + chunks f n r (j+1)

def box : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => chunks (box k) n n 1

theorem chunk_sum (f : ℕ → ℕ) (n r i : ℕ) (hi : 0 < i) (hf : n < i+r) :
    chunks f n r i = ∑ a ∈ Icc i n, f (n/a) := by
  induction r generalizing i with
  | zero =>
    have hn : n < i := by omega
    rw [chunks, Icc_eq_empty_of_lt hn, sum_empty]
  | succ r ih =>
    rw [chunks]
    split
    · rename_i hn
      rw [Icc_eq_empty_of_lt hn, sum_empty]
    · rename_i hn
      let q := n/i
      let j := n/q
      have hq : 0 < q := Nat.div_pos (by omega) hi
      have hij : i ≤ j := (Nat.le_div_iff_mul_le hq).mpr (by
        rw [Nat.mul_comm]; exact Nat.div_mul_le_self n i)
      have hjn : j ≤ n := Nat.div_le_self _ _
      have join : Icc i n = Icc i j ∪ Icc (j+1) n := by
        ext a
        simp only [mem_union,mem_Icc]
        omega
      have dis : Disjoint (Icc i j) (Icc (j+1) n) := by
        simp only [disjoint_left,mem_Icc]
        omega
      have he : (∑ a ∈ Icc i j, f (n/a)) = (j+1-i) * f q := by
        calc
          _ = ∑ _a ∈ Icc i j, f q := by
            refine sum_congr rfl fun a ha ↦ congrArg f ?_
            obtain ⟨hai,haj⟩ := mem_Icc.mp ha
            apply le_antisymm (Nat.div_le_div_left hai hi)
            apply (Nat.le_div_iff_mul_le (hi.trans_le hai)).mpr
            rw [Nat.mul_comm]
            exact (Nat.le_div_iff_mul_le hq).mp haj
          _ = _ := by simp [Nat.card_Icc]
      rw [join, sum_union dis, he, ← ih (j+1) (by omega) (by omega)]

theorem box_eq (k n : ℕ) :
    box k n = ∑ t ∈ Icc 1 n, piltzDivisor (k+1) t := by
  induction k generalizing n with
  | zero =>
    rw [box, sumStep]
    calc
      _ = ∑ _i ∈ Icc 1 n, (1 : ℕ) := by simp [Nat.card_Icc]
      _ = _ := by
        refine sum_congr rfl fun i hi ↦ ?_
        have h1 : 1 ∈ Icc 1 (n/i) :=
          mem_Icc.mpr ⟨le_rfl,Nat.div_pos (mem_Icc.mp hi).2 (mem_Icc.mp hi).1⟩
        simp only [piltzDivisor, sum_ite_eq', ite_eq_left h1]
  | succ k ih =>
    rw [box, chunk_sum _ _ _ _ (by decide) (by omega), sumStep]
    exact sum_congr rfl (fun _ _ => ih _)

theorem floorCount (x : ℝ) : piltzSummatory 4 x = (box 3 ⌊x⌋₊ : ℝ) := by
  rw [piltzSummatory, box_eq, Nat.cast_sum]

theorem box_mono (k : ℕ) : Monotone (box k) := by
  intro m n h
  rw [box_eq, box_eq]
  exact sum_le_sum_of_subset (Icc_subset_Icc_right h)

end Explicit
