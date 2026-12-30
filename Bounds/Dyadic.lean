module

public import Bounds.Drift
public import Bounds.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summation of the fourth-order dyadic block estimates

The blocks start at T = 32, with U = log T + 3. The damping factor is
(R/T)^6 for R = sqrt x / 2. Its logarithmic expression is used below.
A polynomial identity proves the required left sum estimate. Beyond the
cutoff a ratio of at most eight for f4 suffices against damping by 64.
-/

@[expose] public section
noncomputable section
namespace Explicit
open Finset

def blockU (i : ℕ) : ℝ := 3 + (5 + (i : ℝ)) * Real.log 2

/-- The local estimates and approximation of the full integral from finite
blocks. No global comparison with F4 or f4 at the cutoff is assumed. -/
def BlockInput (J : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x → 32 ≤ Real.log x →
    ∃ A : ℕ → ℝ,
      (∀ i, A i ≤ f4 (blockU i)) ∧
      (∀ i, A i ≤ Real.exp (6 * (V4 (Real.log x) - Real.log 2 - blockU i)) *
        f4 (blockU i)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ∃ m : ℕ,
        J x ≤ 700000 + (∑ i ∈ range (n+m), A i) + ε)

private theorem log2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
private theorem log2one : Real.log 2 ≤ 1 := log_two_fine.2.trans (by norm_num)

private theorem block_ge (i : ℕ) : 3 ≤ blockU i := by
  have h := log2pos
  unfold blockU
  exact le_add_of_nonneg_right (by positivity)

private theorem block_succ (i : ℕ) : blockU (i+1) = blockU i + Real.log 2 := by
  unfold blockU
  push_cast
  ring

private theorem f_mono {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) :
    f4 u ≤ f4 v := by
  have hv := hu.trans h
  unfold f4
  gcongr

set_option maxHeartbeats 900000 in
private theorem algebraStep {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    f4 (s^2) * ((s+t)^2 - s^2) ≤ F4 ((s+t)^2) - F4 (s^2) := by
  unfold f4 F4
  rw [Real.sqrt_sq hs, Real.sqrt_sq (add_nonneg hs ht)]
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem F4_step {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) :
    f4 u * (v-u) ≤ F4 v - F4 u := by
  have H := algebraStep (Real.sqrt_nonneg u) (sub_nonneg.mpr (Real.sqrt_le_sqrt h))
  rw [add_sub_cancel, Real.sq_sqrt hu, Real.sq_sqrt (hu.trans h)] at H
  exact H

theorem centralSum (n : ℕ) :
    (∑ i ∈ range n, f4 (blockU i)) * Real.log 2 ≤ F4 (blockU n) := by
  induction n with
  | zero =>
    have h : 0 ≤ blockU 0 := (by norm_num : (0:ℝ) ≤ 3).trans (block_ge _)
    simp only [range_zero, sum_empty, zero_mul]
    unfold F4
    positivity
  | succ n ih =>
    have h := (by norm_num : (0:ℝ) ≤ 3).trans (block_ge n)
    have H := F4_step h (le_add_of_nonneg_right log2pos.le)
    rw [add_sub_cancel_left] at H
    rw [sum_range_succ, block_succ, add_mul]
    linarith only [H, ih]

theorem f4_growth {v : ℝ} (hv : 3 ≤ v) :
    f4 (v + Real.log 2) ≤ 8 * f4 v := by
  have hp : 0 ≤ v := by linarith
  have hd := log2one
  have hu : v + Real.log 2 ≤ 1.5 * v := by linarith
  have hs : Real.sqrt (v + Real.log 2) ≤ 1.5 * Real.sqrt v := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, Real.sq_sqrt hp]
    exact ⟨by positivity, by linarith⟩
  have h2 : 0 ≤ v + Real.log 2 := add_nonneg hp log2pos.le
  unfold f4
  calc
    _ ≤ (1.5 * v)^3 * (1.5 * (0.62 * Real.sqrt v + 5.4))^2 := by
      apply mul_le_mul (pow_le_pow_left₀ h2 hu _) _ (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hs]) _
    _ = 1.5^5 * (v^3 * (0.62 * Real.sqrt v + 5.4)^2) := by ring
    _ ≤ _ := by gcongr; norm_num

theorem dampedSum (n m : ℕ) :
    (∑ j ∈ range m, f4 (blockU (n+j)) / 64^j) ≤ 1.2 * f4 (blockU n) := by
  have hp : 0 ≤ f4 (blockU n) := by
    have h := (by norm_num : (0:ℝ) ≤ 3).trans (block_ge n)
    unfold f4
    positivity
  induction m generalizing n with
  | zero => simpa using (show 0 ≤ 1.2 * f4 (blockU n) by positivity)
  | succ m ih =>
    have hg := f4_growth (block_ge n)
    rw [← block_succ] at hg
    have hi := ih (n+1) (by
      have h := (by norm_num : (0:ℝ) ≤ 3).trans (block_ge (n+1))
      unfold f4
      positivity)
    rw [sum_range_succ', pow_zero, div_one, Nat.add_zero]
    have eq : (∑ j ∈ range m, f4 (blockU (n+(j+1))) / 64^(j+1)) =
        (∑ j ∈ range m, f4 (blockU (n+1+j)) / 64^j) * (1/64) := by
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [show n+(j+1) = n+1+j by omega, pow_succ, ← div_div, div_eq_mul_one_div _ (64:ℝ)]
    rw [eq]
    linarith only [hi, hg, hp]

private theorem cutoff {V : ℝ} (hV : 19 ≤ V) :
    ∃ n : ℕ, blockU n ≤ V ∧ V ≤ blockU (n+1) := by
  have h : blockU 0 ≤ V := by
    unfold blockU
    push_cast
    linarith [log2one]
  have hu := div_nonneg (sub_nonneg.mpr h) log2pos.le
  let n := ⌊(V - blockU 0) / Real.log 2⌋₊
  have hlo : (n : ℝ) * Real.log 2 ≤ V - blockU 0 := (le_div_iff₀ log2pos).mp (Nat.floor_le hu)
  have hhi : V - blockU 0 < ((n : ℝ)+1) * Real.log 2 :=
    (div_lt_iff₀ log2pos).mp (Nat.lt_floor_add_one _)
  refine ⟨n, ?_, ?_⟩ <;> unfold blockU at * <;> push_cast at * <;> linarith

private theorem damping {V : ℝ} {n : ℕ} (hn : V ≤ blockU (n+1)) (j : ℕ) :
    Real.exp (6 * (V - Real.log 2 - blockU (n+j))) ≤ (64^j : ℝ)⁻¹ := by
  calc
    _ ≤ Real.exp (-((j : ℝ) * (6 * Real.log 2))) := by
      apply Real.exp_le_exp.mpr
      unfold blockU at *
      push_cast at *
      linarith
    _ = _ := by
      have h : Real.exp (6 * Real.log 2) = 64 := by
        rw [show (6:ℝ) = ((6:ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        norm_num
      rw [Real.exp_neg, Real.exp_nat_mul, h]

/-- All finite collections of blocks extending up to or beyond the cutoff. -/
theorem blockSum {V : ℝ} {n : ℕ} {A : ℕ → ℝ} (hl : blockU n ≤ V)
    (hu : V ≤ blockU (n+1)) (h₁ : ∀ i, A i ≤ f4 (blockU i))
    (h₂ : ∀ i, A i ≤ Real.exp (6 * (V - Real.log 2 - blockU i)) * f4 (blockU i))
    (m : ℕ) :
    ∑ i ∈ range (n+m), A i ≤ F4 V / Real.log 2 + 1.2 * f4 V := by
  have hn := (by norm_num : (0:ℝ) ≤ 3).trans (block_ge n)
  have hV := hn.trans hl
  rw [sum_range_add]
  apply add_le_add
  · refine (sum_le_sum fun i _ => h₁ i).trans ?_
    apply (le_div_iff₀ log2pos).2
    refine (centralSum n).trans ?_
    unfold F4
    gcongr
  · calc
      _ ≤ ∑ j ∈ range m, f4 (blockU (n+j)) / (64:ℝ)^j := by
        refine sum_le_sum fun j _ => (h₂ (n+j)).trans ?_
        have hp := (by norm_num : (0:ℝ) ≤ 3).trans (block_ge (n+j))
        have hf : 0 ≤ f4 (blockU (n+j)) := by unfold f4; positivity
        rw [div_eq_mul_inv, mul_comm (f4 _)]
        exact mul_le_mul_of_nonneg_right (damping hu j) hf
      _ ≤ 1.2 * f4 (blockU n) := dampedSum n m
      _ ≤ _ := mul_le_mul_of_nonneg_left (f_mono hn hl) (by norm_num)

/-- The global budget follows from local bounds on individual dyadic blocks. -/
theorem integralBudget {J : ℝ → ℝ} (h : BlockInput J) : IntegralBudget J := by
  intro x hx hL
  obtain ⟨A, h₁, h₂, happ⟩ := h x hx hL
  have hV : 19 ≤ V4 (Real.log x) := by unfold V4; linarith
  obtain ⟨n, hl, hu⟩ := cutoff hV
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m, hm⟩ := happ ε hε n
  linarith only [hm, blockSum hl hu h₁ h₂ m]


open MeasureTheory Filter
open scoped Topology

/-- Dyadic heights T = 32, 64, 128, ... -/
def height4 (i : ℕ) : ℝ := 32 * 2^i

private theorem height4_ge (i : ℕ) : 32 ≤ height4 i := by
  exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))

private theorem height4_double (i : ℕ) : height4 (i+1) = 2 * height4 i := by
  unfold height4
  rw [pow_succ]
  ring

private theorem block_log (i : ℕ) : Real.log (height4 i) + 3 = blockU i := by
  unfold height4 blockU
  rw [Real.log_mul (by norm_num) (by positivity), show (32:ℝ) = 2^5 by norm_num,
    Real.log_pow, Real.log_pow]
  push_cast
  ring

private theorem block_exp {x : ℝ} (hx : 0 < x) (i : ℕ) :
    (Real.sqrt x / 2 / height4 i)^6 =
      Real.exp (6 * (V4 (Real.log x) - Real.log 2 - blockU i)) := by
  have ht : 0 < height4 i := lt_of_lt_of_le (by norm_num) (height4_ge i)
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [Real.log_pow, Real.log_div (by positivity) ht.ne',
    Real.log_div (by positivity) (by norm_num), Real.log_sqrt hx.le, Real.log_exp,
    ← block_log]
  unfold V4
  push_cast
  ring

/-- Sufficient local hypotheses stated directly for the actual zeta integrals. -/
def FourthBlocks : Prop :=
  ∀ x : ℝ, 2 ≤ x → 32 ≤ Real.log x →
    let r := Real.sqrt x / 2
    IntegrableOn (weight 4 r) (Set.Ioi 0) ∧
    J 4 r 32 ≤ 700000 ∧
    ∀ T : ℝ, 32 ≤ T →
      J 4 r (2*T) - J 4 r T ≤ min 1 ((r/T)^6) * f4 (Real.log T + 3)

theorem fourthLimit (x : ℝ)
    (hi : IntegrableOn (weight 4 (Real.sqrt x / 2)) (Set.Ioi 0)) :
    Tendsto (fun i => J 4 (Real.sqrt x / 2) (height4 i)) atTop (𝓝 (fourthIntegral x)) := by
  have hu : (⋃ i, Set.Ioc 0 (height4 i)) = Set.Ioi (0:ℝ) := by
    apply Set.iUnion_Ioc_eq_Ioi_self_iff.mpr
    intro y _
    obtain ⟨i, hi'⟩ := pow_unbounded_of_one_lt y (by norm_num : (1:ℝ) < 2)
    exact ⟨i, hi'.le.trans (le_mul_of_one_le_left (by positivity) (by norm_num))⟩
  have hm : Monotone fun i => Set.Ioc (0:ℝ) (height4 i) := by
    intro i j hij
    exact Set.Ioc_subset_Ioc_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) (by norm_num))
  rw [← hu] at hi
  have h := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioc) hm hi
  rw [hu] at h
  exact h

theorem blockInput (h : FourthBlocks) : BlockInput fourthIntegral := by
  intro x hx hL
  obtain ⟨hi, hlo, hlocal⟩ := h x hx hL
  let g (i : ℕ) := J 4 (Real.sqrt x / 2) (height4 i)
  refine ⟨fun i => g (i+1) - g i, ?_, ?_, ?_⟩
  · intro i
    simp only [g, height4_double]
    apply (hlocal _ (height4_ge i)).trans
    rw [block_log]
    have hp := (by norm_num : (0:ℝ) ≤ 3).trans (block_ge i)
    exact mul_le_of_le_one_left (by unfold f4; positivity) (min_le_left _ _)
  · intro i
    simp only [g, height4_double]
    apply (hlocal _ (height4_ge i)).trans
    rw [block_log, block_exp (by linarith : 0 < x)]
    have hp := (by norm_num : (0:ℝ) ≤ 3).trans (block_ge i)
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by unfold f4; positivity)
  · intro ε hε n
    have hg : Tendsto g atTop (𝓝 (fourthIntegral x)) := fourthLimit x hi
    have he : ∀ᶠ i in atTop, fourthIntegral x - ε < g i :=
      hg.eventually (Ioi_mem_nhds (sub_lt_self _ hε))
    obtain ⟨i, hgt, hle⟩ := (he.and (eventually_ge_atTop n)).exists
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    refine ⟨m, ?_⟩
    rw [sum_range_sub g]
    have h0 : g 0 ≤ 700000 := by simpa [g, height4] using hlo
    linarith only [h0, hgt]


/-- The three remaining analytic inputs can be stated before any dyadic
weight is introduced. The last inequality is exactly the fourth moment (5). -/
def FourthAnalytic : Prop :=
  (∀ x : ℝ, 2 ≤ x → 32 ≤ Real.log x →
    IntegrableOn (weight 4 (Real.sqrt x / 2)) (Set.Ioi 0) ∧
    J 4 (Real.sqrt x / 2) 32 ≤ 700000) ∧
  ∀ T : ℝ, 32 ≤ T →
    IntegrableOn (fun t => Z t ^ 4) (Set.Ioc T (2*T)) ∧
    (∫ t in Set.Ioc T (2*T), Z t ^ 4) ≤ T * f4 (Real.log T + 3)

private theorem local_weight {r T t : ℝ} (hr : 0 ≤ r) (hT : 0 < T) (ht : T < t) :
    weight 4 r t ≤ min 1 ((r/T)^6) / T * Z t ^ 4 := by
  have ht0 := hT.trans ht
  have hcrit : t ≤ ‖critical t‖ := by
    simpa [critical] using Complex.im_le_norm (critical t)
  have hc := ht0.trans_le hcrit
  unfold weight
  calc
    _ ≤ Z t ^ 4 / T * min 1 ((r/T)^6) := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_left (by positivity) hT (ht.le.trans hcrit)
      · exact min_le_min le_rfl (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left hr hT ht.le) 6)
      · positivity
      · positivity
    _ = _ := by ring

theorem fourthBlocks (h : FourthAnalytic) : FourthBlocks := by
  intro x hx hL
  let r := Real.sqrt x / 2
  have hr : 0 ≤ r := by unfold r; positivity
  obtain ⟨hi, hlo⟩ := h.1 x hx hL
  refine ⟨hi, hlo, ?_⟩
  intro T hT
  have hp : 0 < T := by linarith
  obtain ⟨hz, hm⟩ := h.2 T hT
  have hw : IntegrableOn (weight 4 r) (Set.Ioc T (2*T)) :=
    hi.mono_set (fun _ ht => hp.trans ht.1)
  have Hd : Disjoint (Set.Ioc 0 T) (Set.Ioc T (2*T)) :=
    Set.disjoint_left.mpr fun _ a b => (not_lt.mpr a.2) b.1
  have Hj := setIntegral_union Hd measurableSet_Ioc (hi.mono_set Set.Ioc_subset_Ioi_self) hw
  rw [Set.Ioc_union_Ioc_eq_Ioc hp.le (by linarith)] at Hj
  change J 4 r (2*T) - J 4 r T ≤ min 1 ((r/T)^6) * f4 (Real.log T + 3)
  unfold J
  rw [Hj, add_sub_cancel_left]
  let c := min 1 ((r/T)^6) / T
  have hc : 0 ≤ c := by unfold c; positivity
  have hg : IntegrableOn (fun t => c * Z t ^ 4) (Set.Ioc T (2*T)) :=
    Integrable.const_mul hz c
  refine (setIntegral_mono_on hw hg measurableSet_Ioc (fun _ ht => local_weight hr hp ht.1)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hm hc).trans_eq ?_
  unfold c
  rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']

theorem fourthBudget (h : FourthAnalytic) : IntegralBudget fourthIntegral :=
  integralBudget (blockInput (fourthBlocks h))

end Explicit
