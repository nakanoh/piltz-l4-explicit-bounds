module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Theorem II: balancing the smoothing scale for every order at least five

The two size estimates and the small-window estimate are explicit inputs.
The choice of scale, its powers, both branches, and all constants in the
last conversion are verified uniformly, without a finite cutoff on the order.
-/

@[expose] public section
noncomputable section

namespace Explicit

def B (k : ℕ) (x : ℝ) : ℝ := 4 + Real.log x / ((k : ℝ) - 1)
def gP (k : ℕ) : ℝ := ((k : ℝ) - 4) / 6
def gQ (k : ℕ) : ℝ := 6 / ((k : ℝ) + 2)
def gT (k : ℕ) : ℝ := 3 / ((k : ℝ) + 2)
def gTheta (k : ℕ) : ℝ := ((k : ℝ) - 1) / ((k : ℝ) + 2)
def R (k : ℕ) (x : ℝ) : ℝ := x ^ gT k / (3000^6 * B k x ^ gQ k)
def h (k : ℕ) (x : ℝ) : ℝ := 2 * ((k : ℝ) + 2) / R k x

def CountSize (D : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) : Prop :=
  0 ≤ D k x ∧ D k x ≤ x * (Real.exp 1 * B k x)^(k-1)

def MainSize (M : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) : Prop :=
  |M k x| ≤ 4/3 * x * (Real.exp 1 * B k x)^(k-1)

def SmallWindow (D M : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) : Prop :=
  h k x < 1 →
    |D k x - M k x| ≤ Real.exp 1 * x * h k x * (Real.exp 1 * B k x)^(k-1) +
      124 * Real.sqrt x * 1000^(k-4) * (3 * B k x)^k * R k x ^ gP k

theorem B_ge_four {k : ℕ} {x : ℝ} (hk : 5 ≤ k) (hx : 2 ≤ x) : 4 ≤ B k x := by
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg (by linarith)) (by linarith))

private theorem genExponents (k : ℕ) :
    1 - gT k = gTheta k ∧ 1/2 + gT k * gP k = gTheta k ∧ gQ k * gP k = 1 - gQ k := by
  have hp : (0:ℝ) < k + 2 := by positivity
  unfold gT gQ gP gTheta
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

private theorem powerScale (k : ℕ) (hk : 5 ≤ k) :
    ((3000:ℝ)^6) ^ gP k = 3000^(k-4) := by
  rw [← Real.rpow_natCast (3000:ℝ) 6, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (3000:ℝ) (k-4)]
  congr 1
  rw [gP, Nat.cast_sub (by omega : 4 ≤ k)]
  push_cast
  ring

private theorem factorScale (k : ℕ) (hk : 5 ≤ k) (b : ℝ) :
    (1000:ℝ)^(k-4) * (3*b)^k = 81 * 3000^(k-4) * b^k := by
  have h₃ : (3:ℝ)^k = 3^(k-4) * 3^4 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 4 ≤ k)]
  rw [mul_pow, h₃, show (3000:ℝ) = 1000 * 3 by norm_num, mul_pow]
  ring

private theorem bScale (k : ℕ) (hk : 5 ≤ k) {b : ℝ} (hb : 0 < b) :
    b^k / b ^ (1 - gQ k) = b^(k-1) * b ^ gQ k := by
  rw [← Real.rpow_natCast b k, ← Real.rpow_sub hb,
      ← Real.rpow_natCast b (k-1), ← Real.rpow_add hb]
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  ring

theorem smoothingIdentity (k : ℕ) {x : ℝ} (hx : 0 < x) :
    x * h k x = 2 * ((k:ℝ)+2) * 3000^6 * x ^ gTheta k * B k x ^ gQ k := by
  rw [← (genExponents k).1, Real.rpow_sub hx, Real.rpow_one, h, R, div_div_eq_mul_div]
  ring

theorem momentIdentity (k : ℕ) {x : ℝ} (hk : 5 ≤ k) (hx : 2 ≤ x) :
    Real.sqrt x * 1000^(k-4) * (3 * B k x)^k * R k x ^ gP k =
      81 * x ^ gTheta k * B k x^(k-1) * B k x ^ gQ k := by
  have hx' : 0 < x := by linarith
  have hb : 0 < B k x := by linarith [B_ge_four hk hx]
  have ax : Real.sqrt x * (x ^ gT k) ^ gP k = x ^ gTheta k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx'.le, ← Real.rpow_add hx',
        (genExponents k).2.1]
  have ar : R k x ^ gP k =
      (x ^ gT k) ^ gP k / (3000^(k-4) * B k x ^ (1 - gQ k)) := by
    rw [R, Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), powerScale k hk,
        ← Real.rpow_mul hb.le, (genExponents k).2.2]
  rw [ar, mul_assoc (Real.sqrt x) (1000^(k-4)), factorScale k hk]
  calc
    _ = 81 * (Real.sqrt x * (x ^ gT k) ^ gP k) *
        (B k x ^ k / B k x ^ (1 - gQ k)) := by
          field_simp
    _ = _ := by rw [ax, bScale k hk hb]; ring

private theorem balancedMoment (k : ℕ) {x : ℝ} (hk : 5 ≤ k) (hx : 2 ≤ x) :
    124 * Real.sqrt x * 1000^(k-4) * (3 * B k x)^k * R k x ^ gP k ≤
      x * h k x * (Real.exp 1 * B k x)^(k-1) := by
  have hx' : 0 < x := by linarith
  have hb : 0 < B k x := by linarith [B_ge_four hk hx]
  have he : B k x ≤ Real.exp 1 * B k x :=
    le_mul_of_one_le_left hb.le (Real.one_le_exp (by norm_num))
  have hc : (124:ℝ) * 81 ≤ 2 * ((k:ℝ)+2) * 3000^6 := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have ha := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx'.le (gTheta k)))
    (Real.rpow_nonneg hb.le (gQ k))
  rw [smoothingIdentity k hx']
  calc
    _ = 124 * (Real.sqrt x * 1000^(k-4) * (3 * B k x)^k * R k x ^ gP k) := by ring
    _ = 124 * 81 * x ^ gTheta k * B k x ^ gQ k * B k x^(k-1) := by
      rw [momentIdentity k hk hx]
      ring
    _ ≤ _ := mul_le_mul ha (pow_le_pow_left₀ hb.le he _) (by positivity) (by positivity)

/-- Theorem II, with the three analytic inputs displayed. In the large-window
branch only the two size estimates are used. -/
theorem generalBound (D M : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ)
    (hk : 5 ≤ k) (hx : 2 ≤ x) (hd : CountSize D k x) (hm : MainSize M k x)
    (hs : SmallWindow D M k x) :
    |D k x - M k x| ≤ 8 * ((k:ℝ)+2) * 3000^6 * x ^ (((k:ℝ)-1)/((k:ℝ)+2)) *
      (Real.exp 1 * B k x)^(k-1) * B k x ^ (6/((k:ℝ)+2)) := by
  have hx' : 0 < x := by linarith
  have hb : 0 < B k x := by linarith [B_ge_four hk hx]
  have hr : 0 < R k x := by unfold R; positivity
  have hh : 0 < h k x := by unfold h; positivity
  let w := (Real.exp 1 * B k x)^(k-1)
  have hw : 0 ≤ w := by unfold w; positivity
  suffices bound : |D k x - M k x| ≤ 4 * (x * h k x) * w by
    apply bound.trans_eq
    rw [smoothingIdentity k hx']
    unfold w gTheta gQ
    ring
  rcases le_or_gt 1 (h k x) with hbig | hsmall
  · have ha := abs_sub_le (D k x) 0 (M k x)
    rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hd.1] at ha
    have hbase : |D k x - M k x| ≤ 3 * x * w := by
      have ht := ha.trans (add_le_add hd.2 hm)
      change |D k x - M k x| ≤ x * w + 4/3 * x * w at ht
      linarith only [ht, mul_nonneg hx'.le hw]
    exact hbase.trans (mul_le_mul_of_nonneg_right (by
      linarith only [hx', mul_le_mul_of_nonneg_left hbig hx'.le]) hw)
  · have hsum := (hs hsmall).trans (add_le_add le_rfl (balancedMoment k hk hx))
    have hdil : Real.exp 1 * x * h k x * w ≤ 3 * x * h k x * w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hx'.le) hh.le) hw
    apply hsum.trans
    exact (add_le_add hdil le_rfl).trans_eq (by unfold w; ring)

end Explicit
end
