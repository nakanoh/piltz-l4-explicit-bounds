module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
Ordered divisor recursion and the inclusive summatory function.
Definitions adapted from The Formal Conjectures Authors (2026), Apache-2.0.
-/

@[expose] public section
namespace Explicit

def piltzDivisor : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | k + 1, n => ∑ d ∈ n.divisors, piltzDivisor k d

noncomputable def piltzSummatory (k : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (piltzDivisor k n : ℝ)

open Finset

/-- Reindex the divisor pairs by their first coordinate. -/
theorem sumStep (k n : ℕ) :
    (∑ t ∈ Icc 1 n, piltzDivisor (k+1) t) =
      ∑ i ∈ Icc 1 n, ∑ t ∈ Icc 1 (n/i), piltzDivisor k t := by
  have hpair (t : ℕ) : piltzDivisor (k+1) t =
      ∑ p ∈ t.divisorsAntidiagonal, piltzDivisor k p.2 := by
    rw [piltzDivisor, Nat.sum_divisorsAntidiagonal' (fun _ d => piltzDivisor k d)]
  simp only [hpair, sum_sigma']
  refine sum_nbij' (fun z ↦ ⟨z.2.1, z.2.2⟩) (fun z ↦ ⟨z.1*z.2, (z.1,z.2)⟩)
    ?_ ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · rintro ⟨t,a,b⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at h
    obtain ⟨⟨_, hle⟩, rfl, hne⟩ := h
    have ha := Nat.one_le_iff_ne_zero.mpr (left_ne_zero_of_mul hne)
    have hb := Nat.one_le_iff_ne_zero.mpr (right_ne_zero_of_mul hne)
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨ha,(Nat.le_mul_of_pos_right a hb).trans hle⟩,
      mem_Icc.mpr ⟨hb,(Nat.le_div_iff_mul_le ha).mpr ((Nat.mul_comm b a).trans_le hle)⟩⟩
  · rintro ⟨a,b⟩ h
    simp only [mem_sigma, mem_Icc] at h
    have hp : 0 < a*b := Nat.mul_pos h.1.1 h.2.1
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp,(Nat.mul_comm a b).trans_le
      ((Nat.le_div_iff_mul_le h.1.1).mp h.2.2)⟩, Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hp.ne'⟩⟩
  · rintro ⟨t,a,b⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at h
    obtain ⟨_,rfl,_⟩ := h
    rfl

/-- Sum whole intervals on which the floor quotient is constant.
The three natural recursions live together so the kernel comparison
sees the same generated match declarations in both developments. -/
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

end Explicit
