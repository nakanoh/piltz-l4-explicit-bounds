module

public import Bounds.Sharp
public import Bounds.Quotients
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Enclosures for real intervals by integer powers and monotone counts
-/

@[expose] public section
noncomputable section
namespace Explicit

def W (x : ℝ) := Real.sqrt x * Real.log x ^ 5

def model (a b c x : ℝ) := piltzSummatory 4 x - x * poly a b c (Real.log x)

theorem W_pos {x : ℝ} (hx : 2 ≤ x) : 0 < W x :=
  mul_pos (Real.sqrt_pos_of_pos (by linarith)) (pow_pos (Real.log_pos (by linarith)) _)

theorem W_strict {x y : ℝ} (hx : 2 ≤ x) (h : x < y) : W x < W y := by
  have hl := Real.log_pos (show 1 < x by linarith)
  have hp : 0 < x := by linarith
  exact (mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt hp.le h) (pow_pos hl 5)).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le (Real.log_le_log hp h.le) _)
      (Real.sqrt_nonneg _))

theorem poly_mono {a b c A B C l u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 ≤ l) (h1 : a ≤ A) (h2 : b ≤ B) (h3 : c ≤ C) (h4 : l ≤ u) :
    poly a b c l ≤ poly A B C u := by
  have hA := ha.trans h1
  have hB := hb.trans h2
  have hu := hl.trans h4
  unfold poly
  gcongr

def lo (m : ℕ) : ℝ := m * 0.693147 / 128
def hi (p : ℕ) : ℝ := p * 0.693148 / 128

theorem logLower (i m : ℕ) (hi : 1 ≤ i) (hm : 2^m ≤ i^128) :
    lo m ≤ Real.log i := by
  have hip : 0 < (i : ℝ) := Nat.cast_pos.mpr hi
  have H := Real.log_le_log (by positivity : (0:ℝ) < 2^m)
    (show (2:ℝ)^m ≤ (i:ℝ)^128 by exact_mod_cast hm)
  rw [Real.log_pow, Real.log_pow] at H
  norm_num at H
  unfold lo
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 128)).mpr
  rw [mul_comm (Real.log _)]
  exact (mul_le_mul_of_nonneg_left (le_trans (by norm_num) Real.log_two_gt_d9.le)
    (Nat.cast_nonneg m)).trans H

theorem logUpper (j p : ℕ) (hj : 1 ≤ j) (hp : j^128 ≤ 2^p) :
    Real.log j ≤ hi p := by
  have hjp : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have H := Real.log_le_log (by positivity : (0:ℝ) < (j:ℝ)^128)
    (show (j:ℝ)^128 ≤ 2^p by exact_mod_cast hp)
  rw [Real.log_pow, Real.log_pow] at H
  norm_num at H
  unfold hi
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 128)).mpr
  rw [mul_comm (Real.log _)]
  exact H.trans (mul_le_mul_of_nonneg_left (Real.log_two_lt_d9.le.trans (by norm_num))
    (Nat.cast_nonneg p))

def Band (r : ℝ) (i j : ℕ) : Prop :=
  ∀ {a b c x : ℝ}, Coeffs a b c → (i:ℝ) ≤ x → x < (j:ℝ) → |model a b c x| < r * W x

theorem joinBands {r : ℝ} {i j k : ℕ} (h : Band r i j) (g : Band r j k) :
    Band r i k := by
  intro a b c x hc hi hk
  rcases lt_or_ge x (j:ℝ) with h' | h'
  · exact h hc hi h'
  · exact g hc h' hk


set_option maxHeartbeats 1000000 in
theorem band (r : ℝ) (i j m p t v w : ℕ)
    (hr : 0 ≤ r) (h1 : 1 ≤ i) (h2 : i < j)
    (hm : 2^m ≤ i^128) (hp : j^128 ≤ 2^p) (ht : t^2 ≤ i*1000000)
    (hv : box 3 i = v) (hw : box 3 (j-1) = w)
    (hu : (w:ℝ) - i * poly 0.654 0.981 0.272 (lo m) <
      r * ((t:ℝ) / 1000 * (lo m)^5))
    (hl : j * poly 0.655 0.982 0.273 (hi p) - (v:ℝ) <
      r * ((t:ℝ) / 1000 * (lo m)^5)) : Band r i j := by
  intro a b c x hc hx hy
  have hi' : 0 < (i:ℝ) := Nat.cast_pos.mpr h1
  have hx' := hi'.trans_le hx
  have l := (logLower i m h1 hm).trans (Real.log_le_log hi' hx)
  have u := (Real.log_le_log hx' hy.le).trans (logUpper j p (h1.trans h2.le) hp)
  have z : 0 ≤ lo m := by unfold lo; positivity
  have hs : (t:ℝ) / 1000 ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le
    have ht' : (t:ℝ)^2 ≤ (i:ℝ)*1000000 := by exact_mod_cast ht
    linarith
  have hy' : ⌊x⌋₊ ≤ j-1 := by
    have h := (Nat.floor_lt hx'.le).mpr hy
    omega
  have v' : (v:ℝ) ≤ piltzSummatory 4 x := by
    rw [floorCount, ← hv]; exact Nat.cast_le.mpr (box_mono 3 (Nat.le_floor hx))
  have w' : piltzSummatory 4 x ≤ (w:ℝ) := by
    rw [floorCount, ← hw]; exact Nat.cast_le.mpr (box_mono 3 hy')
  obtain ⟨ha,ha',hb,hb',hc,hc'⟩ := hc.rough
  have ml := poly_mono (by norm_num) (by norm_num) z ha hb hc l
  have mu := poly_mono (by linarith) (by linarith) (z.trans l) ha' hb' hc' u
  have mp : 0 ≤ poly 0.654 0.981 0.272 (lo m) := by unfold poly; positivity
  have xp := mul_le_mul hx ml mp hx'.le
  have xq := mul_le_mul hy.le mu (mp.trans ml) (hx'.trans hy).le
  have hw' : r * ((t:ℝ)/1000 * lo m ^ 5) ≤ r * W x := by
    unfold W
    gcongr
  unfold model
  exact abs_lt.mpr ⟨by linarith only [hl,v',xq,hw'], by linarith only [hu,w',xp,hw']⟩

end Explicit
end
