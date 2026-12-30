module

public import Bounds.General
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Local analytic inputs and finite dyadic summation in Theorem II

J k r T denotes a truncated critical-line integral up to height T.
Every estimate in this module is finite. The smoothing input allows an
arbitrarily small additive loss and a cutoff depending on that loss.
-/
@[expose] public section
noncomputable section
namespace Explicit

/-- The direct circle bound, before simplifying the elementary factors. -/
def LocalContour (M : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) : Prop :=
  let r := 1 / B k x
  |M k x| ≤ x * B k x^(k-1) * Real.exp (r * Real.log x) *
    (1 + r + (1+r) * r / (1-r))^k / (1-r)

/-- Smoothed inversion at an arbitrarily accurate finite cutoff. -/
def FinitePerron (D M : ℕ → ℝ → ℝ) (J : ℕ → ℝ → ℝ → ℝ) (k : ℕ) (x : ℝ) : Prop :=
  h k x < 1 → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    |D k x - M k x| ≤ Real.exp 1 * x * h k x * (Real.exp 1 * B k x)^(k-1) +
      Real.sqrt x * J k (R k x) (32 * 2^N) + ε

/-- Local bounds for the low interval and individual dyadic blocks only. -/
def MomentBlocks (J : ℕ → ℝ → ℝ → ℝ) (k : ℕ) (x : ℝ) : Prop :=
  h k x < 1 → J k (R k x) 32 ≤ 64 * 34^k ∧ ∀ T : ℝ, 32 ≤ T →
    J k (R k x) (2*T) - J k (R k x) T ≤
      9 * 1000^(k-4) * T ^ gP k * (Real.log T + 3)^k * min 1 ((R k x / T)^(k+2))

theorem contourSize (M : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) (hk : 5 ≤ k) (hx : 2 ≤ x)
    (hc : LocalContour M k x) : MainSize M k x := by
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  have hb := B_ge_four hk hx
  have hb' : 0 < B k x := by linarith
  have hx' : 0 < x := by linarith
  let r := 1 / B k x
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hb
  have hd : 0 < 1-r := by linarith
  have hden : 1/(1-r) ≤ 4/3 := (div_le_iff₀ hd).mpr (by linarith)
  have hg : 1 + r + (1+r)*r/(1-r) ≤ Real.exp (3*r) := by
    have h₁ : (1+r)*r/(1-r) ≤ 2*r := by
      apply (div_le_iff₀ hd).mpr
      nlinarith [mul_le_mul_of_nonneg_right hr' hr.le]
    linarith only [h₁, Real.add_one_le_exp (3*r)]
  have hex : r * Real.log x + k * (3*r) ≤ ((k-1:ℕ):ℝ) * 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, mul_one]
    rw [show r * Real.log x + k * (3*r) = (Real.log x + 3*k) / B k x by
      unfold r; ring]
    apply (div_le_iff₀ hb').mpr
    have hm : (k:ℝ) - 1 ≠ 0 := by linarith
    rw [B, mul_add, mul_div_cancel₀ _ hm]
    linarith
  have hproduct : Real.exp (r * Real.log x) * (1 + r + (1+r)*r/(1-r))^k ≤
      Real.exp 1 ^ (k-1) := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hg k)
      (Real.exp_pos (r * Real.log x)).le).trans
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr hex
  unfold MainSize
  apply le_trans hc
  change x * B k x^(k-1) * Real.exp (r * Real.log x) *
    (1+r+(1+r)*r/(1-r))^k / (1-r) ≤ _
  rw [div_eq_mul_one_div, mul_assoc (x * _)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hproduct
    (by positivity : 0 ≤ x * B k x^(k-1))) hden (by positivity) (by positivity)).trans_eq
  rw [mul_pow]
  ring

private def spent (k : ℕ) (r T : ℝ) : ℝ :=
  if T ≤ r then 9 * (T/r)^gP k else 12 - 2 * (r/T)

private theorem geoFactor (k : ℕ) (hk : 5 ≤ k) :
    10 ≤ 9 * (2:ℝ) ^ gP k := by
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  have ht : (1:ℝ)/6 ≤ gP k := by unfold gP; linarith
  have hpow : (10:ℝ)/9 ≤ (2:ℝ)^(1/6:ℝ) := by
    apply (Real.rpow_le_rpow_iff (by norm_num) (by positivity)
      (by norm_num : (0:ℝ) < 6)).mp
    rw [← Real.rpow_mul (by norm_num), show ((1:ℝ)/6)*6 = 1 by norm_num, Real.rpow_one]
    norm_num
  linarith only [hpow.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht)]

private theorem spentBounds (k : ℕ) (hk : 5 ≤ k) {r T : ℝ} (hr : 0 < r) (ht : 0 < T) :
    0 ≤ spent k r T ∧ spent k r T ≤ 12 := by
  unfold spent
  split
  · next hle =>
      have hp : 0 ≤ gP k := by unfold gP; linarith [show (5:ℝ) ≤ k by exact_mod_cast hk]
      have h₁ := Real.rpow_le_one (div_nonneg ht.le hr.le) ((div_le_one hr).mpr hle) hp
      exact ⟨by positivity, by linarith⟩
  · next hgt =>
      have h₁ := (div_le_one ht).mpr (le_of_not_ge hgt)
      constructor <;> linarith [div_pos hr ht]


private theorem lowStep (k : ℕ) (hk : 5 ≤ k) {r T : ℝ}
    (hr : 0 < r) (ht : 0 < T) (hle : T ≤ r) :
    (T/r)^gP k ≤ spent k r (2*T) - spent k r T := by
  have hp : 0 ≤ gP k := by unfold gP; linarith [show (5:ℝ) ≤ k by exact_mod_cast hk]
  unfold spent
  rw [ite_eq_left hle]
  by_cases hd : 2*T ≤ r
  · rw [ite_eq_left hd, mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (geoFactor k hk)
      (Real.rpow_nonneg (div_nonneg ht.le hr.le) (gP k))]
  · rw [ite_eq_right hd]
    have h₁ := Real.rpow_le_one (div_nonneg ht.le hr.le) ((div_le_one hr).mpr hle) hp
    have h₂ : r/(2*T) ≤ 1 := (div_le_one (by positivity)).mpr (le_of_not_ge hd)
    linarith

private theorem highStep (k : ℕ) {r T : ℝ} (ht : 0 < T) (hlt : r < T) :
    r/T = spent k r (2*T) - spent k r T := by
  unfold spent
  rw [ite_eq_right (by linarith : ¬2*T ≤ r), ite_eq_right (not_le.mpr hlt)]
  field_simp
  ring

private theorem logScaleBound (k : ℕ) (x : ℝ) (hk : 5 ≤ k) (hx : 2 ≤ x)
    (hr : 0 < R k x) : Real.log (R k x) + 3 ≤ 3 * B k x := by
  have hb : 1 ≤ B k x := by linarith [B_ge_four hk hx]
  have hq : 0 ≤ gQ k := by unfold gQ; positivity
  have hx' : 0 < x := by linarith
  have hR : R k x ≤ x ^ gT k := by
    exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le
      (by norm_num) (Real.one_le_rpow hb hq))
  have h₁ := Real.log_le_log hr hR
  rw [Real.log_rpow hx'] at h₁
  have hm : 0 < (k:ℝ) - 1 := by linarith [show (5:ℝ) ≤ k by exact_mod_cast hk]
  have hl : Real.log x / ((k:ℝ)+2) ≤ Real.log x / ((k:ℝ)-1) :=
    div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hm (by linarith)
  unfold gT at h₁
  unfold B
  rw [div_mul_eq_mul_div, mul_div_assoc] at h₁
  linarith only [h₁, hl]


private theorem logGrowth {B T r : ℝ} (hr : 0 < r) (hT : r < T)
    (hb : 4 ≤ B) (hl : Real.log r + 3 ≤ 3 * B) :
    Real.log T + 3 ≤ 3 * B * (T/r)^((1:ℝ)/3) := by
  have h₀ := hr.trans hT
  have hlog := Real.log_nonneg ((one_le_div hr).mpr hT.le)
  have hv := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log (T/r) * (1/3)))
    (show 0 ≤ 3 * B by linarith)
  rw [Real.rpow_def_of_pos (div_pos h₀ hr)]
  apply le_trans _ hv
  have hm := mul_le_mul_of_nonneg_right (show 1 ≤ B by linarith) hlog
  rw [Real.log_div h₀.ne' hr.ne'] at hm ⊢
  linarith only [hl, hm]

private theorem highPower (k : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    z ^ gP k * (z ^ ((1:ℝ)/3))^k * (z⁻¹)^(k+2) ≤ z⁻¹ := by
  have hz' := zero_lt_one.trans_le hz
  rw [← Real.rpow_mul_natCast hz'.le, inv_pow, ← Real.rpow_natCast z (k+2),
    ← Real.rpow_neg hz'.le, ← Real.rpow_add hz', ← Real.rpow_add hz',
    ← Real.rpow_neg_one]
  apply Real.rpow_le_rpow_of_exponent_le hz
  unfold gP
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem highBlock (k : ℕ) {b T r : ℝ} (hr : 0 < r) (hT : r < T)
    (ht : 32 ≤ T) (hb : 4 ≤ b) (hl : Real.log r + 3 ≤ 3*b) :
    T ^ gP k * (Real.log T + 3)^k * min 1 ((r/T)^(k+2)) ≤
      (3*b)^k * r ^ gP k * (r/T) := by
  have ht' := hr.trans hT
  have hb' : 0 < b := by linarith
  have hg : 0 ≤ Real.log T + 3 := by linarith [Real.log_nonneg (by linarith : 1 ≤ T)]
  have hz := (one_le_div hr).mpr hT.le
  have hpow : T ^ gP k = r ^ gP k * (T/r)^gP k := by
    rw [← Real.mul_rpow hr.le (by positivity), mul_div_cancel₀ _ hr.ne']
  apply (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hg (logGrowth hr hT hb hl) k) (Real.rpow_nonneg ht'.le (gP k)))
    (min_le_right 1 ((r/T)^(k+2))) (by positivity) (by positivity)).trans
  rw [hpow, mul_pow, ← inv_div (a := T) (b := r)]
  calc
    _ = (3*b)^k * r ^ gP k *
        ((T/r)^gP k * ((T/r)^((1:ℝ)/3))^k * ((T/r)⁻¹)^(k+2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (highPower k hz) (by positivity)

private theorem generalBlock (k : ℕ) (hk : 5 ≤ k) {b T r : ℝ} (hr : 0 < r)
    (ht : 32 ≤ T) (hb : 4 ≤ b) (hl : Real.log r + 3 ≤ 3*b) :
    T ^ gP k * (Real.log T + 3)^k * min 1 ((r/T)^(k+2)) ≤
      (3*b)^k * r ^ gP k * (spent k r (2*T) - spent k r T) := by
  have ht' : 0 < T := by linarith
  have hb' : 0 < b := by linarith
  rcases le_or_gt T r with hle | hgt
  · have hg := Real.log_nonneg (by linarith : 1 ≤ T)
    have h₀ : Real.log T + 3 ≤ 3*b := by linarith [Real.log_le_log ht' hle]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h₀ k) (Real.rpow_nonneg ht'.le (gP k)))
      (min_le_left 1 ((r/T)^(k+2))) (by positivity) (by positivity)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (lowStep k hk hr ht' hle) (by positivity))
    rw [mul_one, mul_assoc, ← Real.mul_rpow hr.le (by positivity), mul_div_cancel₀ _ hr.ne',
      mul_comm]
  · rw [← highStep k ht' hgt]
    exact highBlock k hr hgt ht hb hl


private theorem lowConstant (k : ℕ) (hk : 5 ≤ k) {b r : ℝ} (hb : 4 ≤ b) (hr : 1 ≤ r) :
    64 * (34:ℝ)^k ≤ 16 * (1000:ℝ)^(k-4) * (3*b)^k * r ^ gP k := by
  have hb' : 0 < b := by linarith
  have hp : 0 ≤ gP k := by unfold gP; linarith [show (5:ℝ) ≤ k by exact_mod_cast hk]
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hr hp))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 12) (by linarith : 12 ≤ 3*b) k) (by positivity))
  clear hp
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show k+1-4 = (k-4)+1 by omega, pow_succ, pow_succ (1000:ℝ), pow_succ (12:ℝ)]
    linarith only [ih, show 0 ≤ (1000:ℝ)^(k-4) * 12^k by positivity]

theorem finiteMomentBound (J : ℕ → ℝ → ℝ → ℝ) (k : ℕ) (x : ℝ)
    (hk : 5 ≤ k) (hx : 2 ≤ x) (hw : MomentBlocks J k x) (hh : h k x < 1) (N : ℕ) :
    J k (R k x) (32 * 2^N) ≤ 124 * 1000^(k-4) * (3 * B k x)^k * R k x ^ gP k := by
  have hx' : 0 < x := by linarith
  have hb := B_ge_four hk hx
  have hb' : 0 < B k x := by linarith
  have hr : 0 < R k x := by unfold R; positivity
  have hr₁ : 1 ≤ R k x := by
    have hr₂ := (div_lt_iff₀ hr).mp hh
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hl := logScaleBound k x hk hx hr
  obtain ⟨hfirst, hblock⟩ := hw hh
  let W := 1000^(k-4) * (3 * B k x)^k * R k x ^ gP k
  have hw' : 0 ≤ W := by unfold W; positivity
  have aux (n : ℕ) : J k (R k x) (32 * 2^n) ≤
      64 * 34^k + 9 * W * spent k (R k x) (32 * 2^n) := by
    induction n with
    | zero =>
      rw [pow_zero, mul_one]
      exact hfirst.trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (spentBounds k hk hr (by norm_num : (0:ℝ) < 32)).1))
    | succ n ih =>
      let T : ℝ := 32 * 2^n
      have ht : 32 ≤ T := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
      have hΔ : J k (R k x) (2*T) - J k (R k x) T ≤
          9 * W * (spent k (R k x) (2*T) - spent k (R k x) T) := by
        apply (hblock T ht).trans
        have hd := mul_le_mul_of_nonneg_left (generalBlock k hk hr ht hb hl)
          (by positivity : (0:ℝ) ≤ 9 * 1000^(k-4))
        unfold W
        convert hd using 1 <;> ring
      rw [show (32:ℝ) * 2^(n+1) = 2*T by unfold T; ring]
      change J k (R k x) T ≤ 64 * 34^k + 9 * W * spent k (R k x) T at ih
      linarith only [ih, hΔ]
  have h₁ : 64 * (34:ℝ)^k ≤ 16 * W := by
    apply (lowConstant k hk hb hr₁).trans_eq
    unfold W
    ring
  have h₂ := mul_le_mul_of_nonneg_left
    (spentBounds k hk hr (by positivity : (0:ℝ) < 32 * 2^N)).2
    (by positivity : 0 ≤ 9 * W)
  apply (aux N).trans
  apply (add_le_add h₁ h₂).trans_eq
  unfold W
  ring


theorem finiteWindowBound (D M : ℕ → ℝ → ℝ) (J : ℕ → ℝ → ℝ → ℝ) (k : ℕ) (x : ℝ)
    (hk : 5 ≤ k) (hx : 2 ≤ x) (hp : FinitePerron D M J k x) (hw : MomentBlocks J k x) :
    SmallWindow D M k x := by
  intro hh
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N, hn⟩ := hp hh ε hε
  apply hn.trans
  apply add_le_add_left
  apply add_le_add_right
  apply (mul_le_mul_of_nonneg_left (finiteMomentBound J k x hk hx hw hh N)
    (Real.sqrt_nonneg x)).trans_eq
  ring

/-- The complete real-variable reduction. The counting hypothesis for the
actual divisor sum is supplied separately by the elementary Rankin estimate. -/
theorem reducedGeneral (D M : ℕ → ℝ → ℝ) (J : ℕ → ℝ → ℝ → ℝ) (k : ℕ) (x : ℝ)
    (hk : 5 ≤ k) (hx : 2 ≤ x) (hd : CountSize D k x) (hc : LocalContour M k x)
    (hp : FinitePerron D M J k x) (hw : MomentBlocks J k x) :
    |D k x - M k x| ≤ 8 * ((k:ℝ)+2) * 3000^6 * x ^ (((k:ℝ)-1)/((k:ℝ)+2)) *
      (Real.exp 1 * B k x)^(k-1) * B k x ^ (6/((k:ℝ)+2)) :=
  generalBound D M k x hk hx hd (contourSize M k x hk hx hc)
    (finiteWindowBound D M J k x hk hx hp hw)

end Explicit
end
