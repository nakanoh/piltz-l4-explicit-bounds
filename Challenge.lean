module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
/-!
# Piltz bounds on finite intervals and the all-order residue identity
This standalone reference contains checked proofs and imports only Mathlib.
The count and contour definitions are adapted from The Formal Conjectures Authors
(2026), Apache-2.0. See NOTICE for the pinned source.
-/
@[expose] public section

namespace Explicit
def piltzDivisor : ℕ → ℕ → ℕ
  | 0, n => if n = 1 then 1 else 0
  | k + 1, n => ∑ d ∈ n.divisors, piltzDivisor k d
noncomputable def piltzSummatory (k : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (piltzDivisor k n : ℝ)
open Finset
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
end Explicit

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

namespace Explicit
noncomputable def poly (a b c u : ℝ) : ℝ := u^3/6 + a*u^2 + b*u + c
def Coeffs (a b c : ℝ) : Prop :=
  0.654431329803065721213024180164 ≤ a ∧ a ≤ 0.654431329803065721213024180165 ∧
  0.981468265174887502926553961301 ≤ b ∧ b ≤ 0.981468265174887502926553961302 ∧
  0.272778435718839091294709053439 ≤ c ∧ c ≤ 0.272778435718839091294709053440
theorem Coeffs.rough {a b c : ℝ} (h : Coeffs a b c) :
    0.654 ≤ a ∧ a ≤ 0.655 ∧ 0.981 ≤ b ∧ b ≤ 0.982 ∧ 0.272 ≤ c ∧ c ≤ 0.273 := by
  obtain ⟨ha, ha', hb, hb', hc, hc'⟩ := h
  exact ⟨le_trans (by norm_num) ha, ha'.trans (by norm_num),
    le_trans (by norm_num) hb, hb'.trans (by norm_num),
    le_trans (by norm_num) hc, hc'.trans (by norm_num)⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
theorem log_two_fine :
    0.6931471805599453094172321 ≤ Real.log 2 ∧
    Real.log 2 ≤ 0.6931471805599453094172322 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1/2) (by norm_num) 90
  rw [show 1 - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor <;> linarith only [hl, hu]
theorem sqrt_two_fine :
    1.4142135623730950488016887 ≤ Real.sqrt 2 ∧
    Real.sqrt 2 ≤ 1.4142135623730950488016888 := by
  exact ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr (by norm_num)⟩
theorem sharp_interval {a b c : ℝ} (h : Coeffs a b c) :
    10.40306231324797015290 < (5 - 2 * poly a b c (Real.log 2)) /
      (Real.sqrt 2 * Real.log 2 ^ 5) ∧
    (5 - 2 * poly a b c (Real.log 2)) /
      (Real.sqrt 2 * Real.log 2 ^ 5) < 10.40306231324797015291 := by
  obtain ⟨ha, ha', hb, hb', hc, hc'⟩ := h
  obtain ⟨hl, hl'⟩ := log_two_fine
  obtain ⟨hs, hs'⟩ := sqrt_two_fine
  have hx : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) hl
  have hp : 0 < Real.sqrt 2 * Real.log 2 ^ 5 := by positivity
  have ha₀ : 0 ≤ a := le_trans (by norm_num) ha
  have hb₀ : 0 ≤ b := le_trans (by norm_num) hb
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp, lt_sub_iff_add_lt, sub_lt_iff_lt_add]
  unfold poly
  constructor
  · refine lt_of_le_of_lt (b := (10.40306231324797015290 * (1.4142135623730950488016888 *
            0.6931471805599453094172322 ^ 5) +
          2 * (0.6931471805599453094172322 ^ 3 / 6 +
            0.654431329803065721213024180165 * 0.6931471805599453094172322 ^ 2 +
            0.981468265174887502926553961302 * 0.6931471805599453094172322 +
            0.272778435718839091294709053440) : ℝ)) ?_ ?_
    · gcongr
    · norm_num
  · refine lt_of_lt_of_le (b := (10.40306231324797015291 * (1.4142135623730950488016887 *
            0.6931471805599453094172321 ^ 5) +
          2 * (0.6931471805599453094172321 ^ 3 / 6 +
            0.654431329803065721213024180164 * 0.6931471805599453094172321 ^ 2 +
            0.981468265174887502926553961301 * 0.6931471805599453094172321 +
            0.272778435718839091294709053439) : ℝ)) ?_ ?_
    · norm_num
    · gcongr
end Explicit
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

namespace Explicit
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
theorem cnt2999 : box 3 2999 = 405767 := by decide +kernel
theorem cnt2956 : box 3 2956 = 398895 := by decide +kernel
theorem cnt2955 : box 3 2955 = 398855 := by decide +kernel
theorem cnt2535 : box 3 2535 = 325959 := by decide +kernel
theorem cnt2534 : box 3 2534 = 325799 := by decide +kernel
theorem cnt2170 : box 3 2170 = 265250 := by decide +kernel
theorem cnt2169 : box 3 2169 = 264994 := by decide +kernel
theorem cnt1850 : box 3 1850 = 214486 := by decide +kernel
theorem cnt1849 : box 3 1849 = 214326 := by decide +kernel
theorem cnt1573 : box 3 1573 = 172158 := by decide +kernel
theorem cnt1572 : box 3 1572 = 172118 := by decide +kernel
theorem cnt1332 : box 3 1332 = 137824 := by decide +kernel
theorem cnt1331 : box 3 1331 = 137424 := by decide +kernel
theorem cnt1125 : box 3 1125 = 109647 := by decide +kernel
theorem cnt1124 : box 3 1124 = 109447 := by decide +kernel
theorem cnt948 : box 3 948 = 86603 := by decide +kernel
theorem cnt947 : box 3 947 = 86443 := by decide +kernel
theorem cnt797 : box 3 797 = 68261 := by decide +kernel
theorem cnt796 : box 3 796 = 68257 := by decide +kernel
theorem cnt671 : box 3 671 = 53547 := by decide +kernel
theorem cnt670 : box 3 670 = 53531 := by decide +kernel
theorem cnt560 : box 3 560 = 42228 := by decide +kernel
theorem cnt559 : box 3 559 = 41668 := by decide +kernel
theorem cnt468 : box 3 468 = 32842 := by decide +kernel
theorem cnt467 : box 3 467 = 32442 := by decide +kernel
theorem cnt390 : box 3 390 = 25372 := by decide +kernel
theorem cnt389 : box 3 389 = 25116 := by decide +kernel
theorem cnt324 : box 3 324 = 19662 := by decide +kernel
theorem cnt323 : box 3 323 = 19312 := by decide +kernel
theorem cnt270 : box 3 270 = 15122 := by decide +kernel
theorem cnt269 : box 3 269 = 14802 := by decide +kernel
theorem cnt224 : box 3 224 = 11581 := by decide +kernel
theorem cnt223 : box 3 223 = 11357 := by decide +kernel
theorem cnt188 : box 3 188 = 8845 := by decide +kernel
theorem cnt187 : box 3 187 = 8805 := by decide +kernel
theorem cnt158 : box 3 158 = 6863 := by decide +kernel
theorem cnt157 : box 3 157 = 6847 := by decide +kernel
theorem cnt132 : box 3 132 = 5381 := by decide +kernel
theorem cnt131 : box 3 131 = 5221 := by decide +kernel
theorem cnt112 : box 3 112 = 4235 := by decide +kernel
theorem cnt111 : box 3 111 = 4095 := by decide +kernel
theorem cnt96 : box 3 96 = 3391 := by decide +kernel
theorem cnt95 : box 3 95 = 3167 := by decide +kernel
theorem cnt82 : box 3 82 = 2607 := by decide +kernel
theorem cnt81 : box 3 81 = 2591 := by decide +kernel
theorem cnt71 : box 3 71 = 2032 := by decide +kernel
theorem cnt70 : box 3 70 = 2028 := by decide +kernel
theorem cnt60 : box 3 60 = 1680 := by decide +kernel
theorem cnt59 : box 3 59 = 1520 := by decide +kernel
theorem cnt53 : box 3 53 = 1308 := by decide +kernel
theorem cnt52 : box 3 52 = 1304 := by decide +kernel
theorem cnt47 : box 3 47 = 1058 := by decide +kernel
theorem cnt46 : box 3 46 = 1054 := by decide +kernel
theorem cnt41 : box 3 41 = 890 := by decide +kernel
theorem cnt40 : box 3 40 = 886 := by decide +kernel
theorem cnt36 : box 3 36 = 770 := by decide +kernel
theorem cnt35 : box 3 35 = 670 := by decide +kernel
theorem cnt32 : box 3 32 = 622 := by decide +kernel
theorem cnt31 : box 3 31 = 566 := by decide +kernel
theorem cnt28 : box 3 28 = 494 := by decide +kernel
theorem cnt27 : box 3 27 = 454 := by decide +kernel
theorem cnt25 : box 3 25 = 418 := by decide +kernel
theorem cnt24 : box 3 24 = 408 := by decide +kernel
theorem cnt23 : box 3 23 = 328 := by decide +kernel
theorem cnt22 : box 3 22 = 324 := by decide +kernel
theorem cnt20 : box 3 20 = 292 := by decide +kernel
theorem cnt19 : box 3 19 = 252 := by decide +kernel
theorem cnt18 : box 3 18 = 248 := by decide +kernel
theorem cnt17 : box 3 17 = 208 := by decide +kernel
theorem cnt16 : box 3 16 = 204 := by decide +kernel
theorem cnt15 : box 3 15 = 169 := by decide +kernel
theorem cnt14 : box 3 14 = 153 := by decide +kernel
theorem cnt13 : box 3 13 = 137 := by decide +kernel
theorem cnt12 : box 3 12 = 133 := by decide +kernel
theorem cnt11 : box 3 11 = 93 := by decide +kernel
theorem cnt6 : box 3 6 = 39 := by decide +kernel
theorem cnt5 : box 3 5 = 23 := by decide +kernel
theorem cnt4 : box 3 4 = 19 := by decide +kernel
theorem cnt3 : box 3 3 = 9 := by decide +kernel
end Explicit

namespace Explicit
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
private theorem cell3 : Band 2 3 4 :=
  band 2 3 4 202 257 1732 9 9 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt3 cnt3
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell4 : Band 2 4 6 :=
  band 2 4 6 256 331 2000 19 23 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt4 cnt5
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell6 : Band 2 6 12 :=
  band 2 6 12 330 459 2449 39 93 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt6 cnt11
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell12 : Band 2 12 13 :=
  band 2 12 13 458 474 3464 133 133 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt12 cnt12
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
theorem headCells : Band 2 3 13 :=
  (joinBands (joinBands cell3 cell4)
    (joinBands cell6 cell12))
private theorem cell13 : Band 0.05 13 14 :=
  band 0.05 13 14 473 488 3605 137 137 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt13 cnt13
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell14 : Band 0.05 14 15 :=
  band 0.05 14 15 487 501 3741 153 153 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt14 cnt14
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell15 : Band 0.05 15 16 :=
  band 0.05 15 16 500 513 3872 169 169 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt15 cnt15
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell16 : Band 0.05 16 18 :=
  band 0.05 16 18 512 534 4000 204 208 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt16 cnt17
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell18 : Band 0.05 18 20 :=
  band 0.05 18 20 533 554 4242 248 252 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt18 cnt19
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell20 : Band 0.05 20 23 :=
  band 0.05 20 23 553 580 4472 292 324 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt20 cnt22
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell23 : Band 0.05 23 25 :=
  band 0.05 23 25 579 595 4795 328 408 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt23 cnt24
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell25 : Band 0.05 25 28 :=
  band 0.05 25 28 594 616 5000 418 454 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt25 cnt27
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell28 : Band 0.05 28 32 :=
  band 0.05 28 32 615 641 5291 494 566 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt28 cnt31
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell32 : Band 0.05 32 36 :=
  band 0.05 32 36 640 662 5656 622 670 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt32 cnt35
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell36 : Band 0.05 36 41 :=
  band 0.05 36 41 661 686 6000 770 886 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt36 cnt40
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell41 : Band 0.05 41 47 :=
  band 0.05 41 47 685 711 6403 890 1054 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt41 cnt46
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell47 : Band 0.05 47 53 :=
  band 0.05 47 53 710 734 6855 1058 1304 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt47 cnt52
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell53 : Band 0.05 53 60 :=
  band 0.05 53 60 733 757 7280 1308 1520 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt53 cnt59
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell60 : Band 0.05 60 71 :=
  band 0.05 60 71 756 788 7745 1680 2028 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt60 cnt70
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell71 : Band 0.05 71 82 :=
  band 0.05 71 82 787 814 8426 2032 2591 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt71 cnt81
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell82 : Band 0.05 82 96 :=
  band 0.05 82 96 813 843 9055 2607 3167 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt82 cnt95
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell96 : Band 0.05 96 112 :=
  band 0.05 96 112 842 872 9797 3391 4095 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt96 cnt111
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell112 : Band 0.05 112 132 :=
  band 0.05 112 132 871 902 10583 4235 5221 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt112 cnt131
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell132 : Band 0.05 132 158 :=
  band 0.05 132 158 901 935 11489 5381 6847 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt132 cnt157
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell158 : Band 0.05 158 188 :=
  band 0.05 158 188 934 967 12569 6863 8805 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt158 cnt187
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell188 : Band 0.05 188 224 :=
  band 0.05 188 224 966 1000 13711 8845 11357 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt188 cnt223
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell224 : Band 0.05 224 270 :=
  band 0.05 224 270 999 1034 14966 11581 14802 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt224 cnt269
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell270 : Band 0.05 270 324 :=
  band 0.05 270 324 1033 1068 16431 15122 19312 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt270 cnt323
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell324 : Band 0.05 324 390 :=
  band 0.05 324 390 1067 1102 18000 19662 25116 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt324 cnt389
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell390 : Band 0.05 390 468 :=
  band 0.05 390 468 1101 1136 19748 25372 32442 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt390 cnt467
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell468 : Band 0.05 468 560 :=
  band 0.05 468 560 1135 1169 21633 32842 41668 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt468 cnt559
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell560 : Band 0.05 560 671 :=
  band 0.05 560 671 1168 1202 23664 42228 53531 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt560 cnt670
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell671 : Band 0.05 671 797 :=
  band 0.05 671 797 1201 1234 25903 53547 68257 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt671 cnt796
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell797 : Band 0.05 797 948 :=
  band 0.05 797 948 1233 1266 28231 68261 86443 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt797 cnt947
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell948 : Band 0.05 948 1125 :=
  band 0.05 948 1125 1265 1298 30789 86603 109447 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt948 cnt1124
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell1125 : Band 0.05 1125 1332 :=
  band 0.05 1125 1332 1297 1329 33541 109647 137424 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt1125 cnt1331
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell1332 : Band 0.05 1332 1573 :=
  band 0.05 1332 1573 1328 1360 36496 137824 172118 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt1332 cnt1572
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell1573 : Band 0.05 1573 1850 :=
  band 0.05 1573 1850 1359 1390 39661 172158 214326 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt1573 cnt1849
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell1850 : Band 0.05 1850 2170 :=
  band 0.05 1850 2170 1389 1419 43011 214486 264994 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt1850 cnt2169
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell2170 : Band 0.05 2170 2535 :=
  band 0.05 2170 2535 1418 1448 46583 265250 325799 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt2170 cnt2534
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell2535 : Band 0.05 2535 2956 :=
  band 0.05 2535 2956 1447 1476 50348 325959 398855 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt2535 cnt2955
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
private theorem cell2956 : Band 0.05 2956 3000 :=
  band 0.05 2956 3000 1475 1479 54369 398895 405767 (by norm_num) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) cnt2956 cnt2999
    (by norm_num [lo, poly]) (by norm_num [hi, lo, poly])
theorem tailCells : Band 0.05 13 3000 :=
  (joinBands (joinBands (joinBands (joinBands (joinBands cell13 cell14)
    (joinBands cell15 cell16))
    (joinBands (joinBands cell18 cell20)
    (joinBands cell23 (joinBands cell25 cell28))))
    (joinBands (joinBands (joinBands cell32 cell36)
    (joinBands cell41 (joinBands cell47 cell53)))
    (joinBands (joinBands cell60 cell71)
    (joinBands cell82 (joinBands cell96 cell112)))))
    (joinBands (joinBands (joinBands (joinBands cell132 cell158)
    (joinBands cell188 cell224))
    (joinBands (joinBands cell270 cell324)
    (joinBands cell390 (joinBands cell468 cell560))))
    (joinBands (joinBands (joinBands cell671 cell797)
    (joinBands cell948 (joinBands cell1125 cell1332)))
    (joinBands (joinBands cell1573 cell1850)
    (joinBands cell2170 (joinBands cell2535 cell2956))))))
end Explicit
noncomputable section

namespace Explicit
def peak (a b c : ℝ) := (5 - 2 * poly a b c (Real.log 2)) / W 2
theorem peak_range {a b c : ℝ} (hc : Coeffs a b c) :
    10.40306231324797015290 < peak a b c ∧ peak a b c < 10.40306231324797015291 :=
  sharp_interval hc
theorem peak_gt {a b c : ℝ} (hc : Coeffs a b c) : 10 < peak a b c :=
  lt_trans (by norm_num) (peak_range hc).1
theorem peak_mul (a b c : ℝ) :
    peak a b c * W 2 = 5 - 2 * poly a b c (Real.log 2) :=
  div_mul_cancel₀ _ (W_pos le_rfl).ne'
theorem twoCell {x : ℝ} (hx : 2 ≤ x) (hx3 : x < 3) : piltzSummatory 4 x = 5 := by
  have hf : ⌊x⌋₊ = 2 := (Nat.floor_eq_iff (by linarith)).mpr (by norm_num; exact ⟨hx,hx3⟩)
  rw [floorCount, hf, show box 3 2 = 5 by decide +kernel]
  norm_num
theorem peak_eq {a b c : ℝ} (hc : Coeffs a b c) :
    |model a b c 2| = peak a b c * W 2 := by
  unfold model
  rw [twoCell le_rfl (by norm_num), ← peak_mul]
  exact abs_of_pos (mul_pos (lt_trans (by norm_num) (peak_gt hc)) (W_pos le_rfl))
theorem firstCell {a b c x : ℝ} (hc : Coeffs a b c) (hx : 2 < x) (h3 : x < 3) :
    |model a b c x| < peak a b c * W x := by
  have hk : 0 < peak a b c := lt_trans (by norm_num) (peak_gt hc)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l := Real.log_le_log (by norm_num) hx.le
  have u : Real.log x ≤ 1.11 := by
    have he := logUpper 3 204 (by decide) (by decide +kernel)
    exact (Real.log_le_log (by linarith) (show x ≤ (↑(3:ℕ) : ℝ) by simpa using h3.le)).trans
      (he.trans (by norm_num [hi]))
  have z := l2.le.trans l
  have p := (mul_lt_mul_of_pos_left (W_strict le_rfl hx) hk)
  rw [peak_mul] at p
  obtain ⟨ha,ha',hb,hb',hc,hc'⟩ := hc.rough
  have pa : 0 ≤ a := by linarith
  have pb : 0 ≤ b := by linarith
  have pc : 0 ≤ c := by linarith
  have m := poly_mono (c := c) pa pb l2.le le_rfl le_rfl le_rfl l
  have g := mul_le_mul hx.le m (by unfold poly; positivity) (by linarith)
  have m' := poly_mono pa pb z ha' hb' hc' u
  have g' := mul_le_mul h3.le m' (by unfold poly; positivity) (by norm_num)
  have v : 2 * poly a b c (Real.log 2) ≤ 2 * poly 0.655 0.982 0.273 0.694 := by
    have t : Real.log 2 ≤ 0.694 := Real.log_two_lt_d9.le.trans (by norm_num)
    exact mul_le_mul_of_nonneg_left (poly_mono pa pb l2.le ha' hb' hc' t) (by norm_num)
  have num : 3 * poly 0.655 0.982 0.273 1.11 + 2 * poly 0.655 0.982 0.273 0.694 < 10 := by
    norm_num [poly]
  rw [model, twoCell hx.le h3]
  exact abs_lt.mpr ⟨by linarith only [p,g',v,num], by linarith only [p,g]⟩
theorem afterTwo {a b c x : ℝ} (hc : Coeffs a b c) (hx : 2 < x) (hu : x < 3000) :
    |model a b c x| < peak a b c * W x := by
  rcases lt_or_ge x 3 with h3|h3
  · exact firstCell hc hx h3
  have hp := W_pos hx.le
  rcases lt_or_ge x 13 with h13|h13
  · apply (headCells hc (by simpa using h3) (by simpa using h13)).trans
    exact mul_lt_mul_of_pos_right (lt_trans (by norm_num) (peak_gt hc)) hp
  · apply (tailCells hc (by simpa using h13) (by simpa using hu)).trans
    exact mul_lt_mul_of_pos_right (lt_trans (by norm_num) (peak_gt hc)) hp
theorem finiteSharp {a b c x : ℝ} (hc : Coeffs a b c) (hx : 2 ≤ x) (hu : x < 3000) :
    |model a b c x| ≤ peak a b c * W x ∧
    (|model a b c x| = peak a b c * W x ↔ x = 2) ∧
    (13 ≤ x → |model a b c x| < 0.05 * W x) := by
  refine ⟨?_, ?_, fun h => tailCells hc (by simpa using h) (by simpa using hu)⟩
  · rcases hx.eq_or_lt with h | h
    · subst x; exact (peak_eq hc).le
    exact (afterTwo hc h hu).le
  · constructor
    · intro h
      by_contra hn
      exact (afterTwo hc (lt_of_le_of_ne hx (Ne.symm hn)) hu).ne h
    · rintro rfl; exact peak_eq hc
end Explicit
end
noncomputable section

namespace Explicit
open Complex MeasureTheory
noncomputable def piltzMainTerm (k : ℕ) (x : ℝ) : ℂ :=
  ((2 : ℕ) * (Real.pi : ℂ) * I)⁻¹ *
    ∮ s in C(1, 1 / (2 : ℕ)), riemannZeta s ^ k * (x : ℂ) ^ s / s
noncomputable def piltzError (k : ℕ) (x : ℝ) : ℝ :=
  piltzSummatory k x - (piltzMainTerm k x).re
def mainReal (k : ℕ) (x : ℝ) := (piltzMainTerm k x).re
end Explicit
end
noncomputable section

namespace Explicit
open Complex Set Metric
open scoped Topology Classical
def poleProduct : ℂ → ℂ := Function.update (fun s => (s-1) * riemannZeta s) 1 1
theorem poleProduct_diff : Differentiable ℂ poleProduct := by
  rw [← differentiableOn_univ, ← differentiableOn_compl_singleton_and_continuousAt_iff
    (Filter.univ_mem : _ ∈ 𝓝 (1 : ℂ)), ← compl_eq_univ_sdiff]
  constructor
  · refine DifferentiableOn.congr (f := fun s ↦ (s-1) * riemannZeta s) ?_ ?_
    · exact ((differentiableOn_id.sub_const _).mul differentiableOn_riemannZeta)
    · intro s hs
      exact Function.update_of_ne (show s ≠ 1 from hs) _ _
  · simpa only [poleProduct, continuousAt_update_same] using riemannZeta_residue_one
def fourthCore (s : ℂ) := (poleProduct s)^4 / s
theorem core_one : fourthCore 1 = 1 := by simp [fourthCore, poleProduct]
private theorem core_diff :
    DifferentiableOn ℂ fourthCore (closedBall 1 (1/2)) := by
  have hn : ∀ s ∈ closedBall (1:ℂ) (1/2), s ≠ 0 := by
    intro s hs h
    subst s
    norm_num [mem_closedBall] at hs
  exact (poleProduct_diff.differentiableOn.pow 4).div differentiableOn_id hn
def pa : ℝ := (iteratedDeriv 1 fourthCore 1).re / (2 : ℕ)
def pb : ℝ := (iteratedDeriv 2 fourthCore 1).re / (2 : ℕ)
def pc : ℝ := (iteratedDeriv 3 fourthCore 1).re / (6 : ℕ)
private theorem fourthCauchy (x : ℝ) (hx : 0 < x) :
    piltzMainTerm 4 x =
      iteratedDeriv 3 (fun s : ℂ => fourthCore s * Complex.exp ((Real.log x : ℂ) * s)) 1 / 6 := by
  let f := fun s : ℂ => fourthCore s * Complex.exp ((Real.log x : ℂ) * s)
  have hf : DifferentiableOn ℂ f (closedBall 1 (1/2)) :=
    core_diff.mul ((differentiableOn_const _).mul differentiableOn_id).cexp
  have hi :
      (∮ s in C(1, 1/2), riemannZeta s ^ 4 * (x:ℂ) ^ s / s) =
      ∮ s in C(1, 1/2), (1 / (s - 1) ^ (3+1)) • f s := by
    refine circleIntegral.integral_congr (by norm_num) ?_
    intro s hs
    have hn : s ≠ 1 := by
      intro h
      subst s
      norm_num [mem_sphere] at hs
    have hxn : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hm := sub_ne_zero.mpr hn
    dsimp only [f, fourthCore, poleProduct]
    rw [Complex.cpow_def_of_ne_zero hxn, Complex.ofReal_log hx.le,
      Function.update_of_ne hn, smul_eq_mul]
    field_simp
  rw [piltzMainTerm, show ((2 : ℕ) : ℂ) = 2 by norm_num,
    show ((2 : ℕ) : ℝ) = 2 by norm_num, hi,
    hf.circleIntegral_one_div_sub_center_pow_smul (by norm_num) 3, smul_eq_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  change _ * (_ * iteratedDeriv 3 f 1) = iteratedDeriv 3 f 1 / 6
  rw [show (↑(Nat.factorial 3) : ℂ) = 6 by norm_num [Nat.factorial]]
  field_simp
private theorem expandedFourth (x : ℝ) (hx : 0 < x) :
    piltzMainTerm 4 x =
      (x:ℂ) * (((Real.log x ^ 3 / 6 : ℝ) : ℂ)
        + iteratedDeriv 1 fourthCore 1 * ((Real.log x ^ 2 / 2 : ℝ) : ℂ)
        + iteratedDeriv 2 fourthCore 1 * ((Real.log x / 2 : ℝ) : ℂ)
        + iteratedDeriv 3 fourthCore 1 * ((1/6 : ℝ) : ℂ)) := by
  have hm : ContDiffAt ℂ (↑(3 : ℕ)) fourthCore 1 :=
    (core_diff.analyticAt (closedBall_mem_nhds _ (by norm_num))).contDiffAt
  have he : ContDiffAt ℂ (↑(3 : ℕ)) (fun s : ℂ => Complex.exp ((Real.log x : ℂ) * s)) 1 :=
    (contDiffAt_const.mul contDiffAt_id).cexp
  have hlog : Complex.exp (Real.log x) = x := by
    rw [Complex.ofReal_log hx.le, Complex.exp_log (Complex.ofReal_ne_zero.mpr hx.ne')]
  rw [fourthCauchy x hx, iteratedDeriv_fun_mul (n := 3) hm he]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_cexp_const_mul,
    mul_one, hlog, iteratedDeriv_zero (f := fourthCore), core_one]
  norm_num [Nat.choose]
  ring
theorem residue4 (x : ℝ) (hx : 2 ≤ x) :
    mainReal 4 x = x * poly pa pb pc (Real.log x) := by
  rw [mainReal, expandedFourth x (by linarith)]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    zero_mul, mul_zero, sub_zero, poly, pa, pb, pc]
  ring
end Explicit
end
noncomputable section

namespace Explicit
open Complex Set Metric
def residueCore (k : ℕ) (s : ℂ) : ℂ := poleProduct s ^ k / s
private theorem residueCore_diff (k : ℕ) :
    DifferentiableOn ℂ (residueCore k) (closedBall 1 (1/2)) := by
  have hn : ∀ s ∈ closedBall (1:ℂ) (1/2), s ≠ 0 := by
    intro s hs h
    subst s
    norm_num [mem_closedBall] at hs
  exact (poleProduct_diff.differentiableOn.pow k).div differentiableOn_id hn
def residueCoeff (n j : ℕ) : ℝ :=
  (n.choose j : ℝ) * (iteratedDeriv j (residueCore (n+1)) 1).re / n.factorial
theorem residueCoeff_zero (n : ℕ) : residueCoeff n 0 = 1 / (n.factorial : ℝ) := by
  simp [residueCoeff, residueCore, poleProduct]
theorem residueCauchy (n : ℕ) (x : ℝ) (hx : 0 < x) :
    piltzMainTerm (n+1) x =
      iteratedDeriv n (fun s : ℂ =>
        residueCore (n+1) s * Complex.exp ((Real.log x : ℂ) * s)) 1 / n.factorial := by
  let f := fun s : ℂ => residueCore (n+1) s * Complex.exp ((Real.log x : ℂ) * s)
  have hf : DifferentiableOn ℂ f (closedBall 1 (1/2)) :=
    (residueCore_diff (n+1)).mul ((differentiableOn_const _).mul differentiableOn_id).cexp
  have hi :
      (∮ s in C(1, 1/2), riemannZeta s ^ (n+1) * (x:ℂ) ^ s / s) =
      ∮ s in C(1, 1/2), (1 / (s - 1) ^ (n+1)) • f s := by
    refine circleIntegral.integral_congr (by norm_num) ?_
    intro s hs
    have hn : s ≠ 1 := by
      intro h
      subst s
      norm_num [mem_sphere] at hs
    have hxn := Complex.ofReal_ne_zero.mpr hx.ne'
    have hpow := pow_ne_zero (n+1) (sub_ne_zero.mpr hn)
    dsimp only [f, residueCore, poleProduct]
    rw [Complex.cpow_def_of_ne_zero hxn, Complex.ofReal_log hx.le,
      Function.update_of_ne hn, smul_eq_mul, mul_pow, one_div]
    refine (inv_mul_cancel_left₀ hpow _).symm.trans ?_
    exact congrArg (fun z : ℂ => ((s - 1) ^ (n+1))⁻¹ * z) (by ring)
  rw [piltzMainTerm, show ((2 : ℕ) : ℂ) = 2 by norm_num,
    show ((2 : ℕ) : ℝ) = 2 by norm_num, hi,
    hf.circleIntegral_one_div_sub_center_pow_smul (by norm_num) n, smul_eq_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hp : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hpi) I_ne_zero
  change _ * (_ * iteratedDeriv n f 1) = iteratedDeriv n f 1 / (n.factorial : ℂ)
  rw [div_eq_mul_inv (2 * Real.pi * I : ℂ), mul_assoc (2 * Real.pi * I : ℂ),
    inv_mul_cancel_left₀ hp, div_eq_mul_inv, mul_comm]
theorem residueAll (n : ℕ) (x : ℝ) (hx : 0 < x) :
    mainReal (n+1) x = x * ∑ j ∈ Finset.range (n+1),
      residueCoeff n j * Real.log x ^ (n-j) := by
  have hm : ContDiffAt ℂ (↑n) (residueCore (n+1)) 1 :=
    ((residueCore_diff (n+1)).analyticAt (closedBall_mem_nhds _ (by norm_num))).contDiffAt
  have he : ContDiffAt ℂ (↑n) (fun s : ℂ => Complex.exp ((Real.log x : ℂ) * s)) 1 :=
    (contDiffAt_const.mul contDiffAt_id).cexp
  have hlog : Complex.exp (Real.log x) = x := by
    rw [Complex.ofReal_log hx.le, Complex.exp_log (Complex.ofReal_ne_zero.mpr hx.ne')]
  rw [mainReal, residueCauchy n x hx, iteratedDeriv_fun_mul (n := n) hm he,
    Complex.div_natCast_re, Complex.re_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [iteratedDeriv_cexp_const_mul, mul_one, hlog, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, mul_zero, sub_zero, residueCoeff]
  ring
end Explicit
end
noncomputable section

namespace Explicit
def Cstar : ℝ := ((5 : ℕ) - mainReal 4 (2 : ℕ)) / W (2 : ℕ)
def g0 : ℝ := (pa + 1/2)/2
theorem Cstar_eq : Cstar = peak pa pb pc := by
  rw [Cstar, show ((2 : ℕ) : ℝ) = 2 by norm_num,
    show ((5 : ℕ) : ℝ) = 5 by norm_num, residue4 2 le_rfl, peak]
theorem actual_model {x : ℝ} (hx : 2 ≤ x) :
    piltzError 4 x = model pa pb pc x := by
  change piltzSummatory 4 x - mainReal 4 x = _
  rw [residue4 x hx, model]
theorem necessary (K : ℝ) (bound : ∀ x : ℝ, 2 ≤ x → |piltzError 4 x| ≤ K * W x) :
    Cstar ≤ K := by
  apply (div_le_iff₀ (W_pos (x := 2) le_rfl)).mpr
  have h := (le_abs_self _).trans (bound 2 le_rfl)
  rw [piltzError, twoCell le_rfl (by norm_num)] at h
  exact h
theorem actual_range (hc : Coeffs pa pb pc) :
    10.40306231324797015290 < Cstar ∧ Cstar < 10.40306231324797015291 :=
  Cstar_eq.symm ▸ peak_range hc
theorem initialActual (hc : Coeffs pa pb pc) (x : ℝ) (hx : 2 ≤ x) (hu : x < 3000) :
    |piltzError 4 x| ≤ Cstar * W x ∧ (|piltzError 4 x| = Cstar * W x ↔ x = 2) ∧
      (13 ≤ x → |piltzError 4 x| < 0.05 * W x) := by
  rw [actual_model hx, Cstar_eq]
  exact finiteSharp hc hx hu
end Explicit
end

open Explicit
namespace PiltzL4
/-- At every positive order, the main term is x times a polynomial in log x
with the displayed coefficients and leading coefficient 1 / n!. -/
theorem allOrderResidues (n : ℕ) (x : ℝ) (hx : 0 < x) :
    residueCoeff n 0 = 1 / (n.factorial : ℝ) ∧
    (piltzMainTerm (n+1) x).re = x * ∑ j ∈ Finset.range (n+1),
      residueCoeff n j * Real.log x ^ (n-j) :=
  ⟨residueCoeff_zero n, residueAll n x hx⟩
/-- Rational enclosures for the logarithm and square root at the peak
and for their product in the normalizing weight. -/
theorem endpointPrecision :
    0.6931471805599453094172321 ≤ Real.log 2 ∧
    Real.log 2 ≤ 0.6931471805599453094172322 ∧
    1.4142135623730950488016887 ≤ Real.sqrt 2 ∧
    Real.sqrt 2 ≤ 1.4142135623730950488016888 ∧
    0.22627798518443245295137 < W 2 ∧ W 2 < 0.22627798518443245295138 := by
  obtain ⟨ll, lu⟩ := log_two_fine
  obtain ⟨sl, su⟩ := sqrt_two_fine
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨ll, lu, sl, su, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_
      (mul_le_mul sl (pow_le_pow_left₀ (by norm_num) ll 5)
        (by norm_num) (Real.sqrt_nonneg _))
    norm_num
  · exact lt_of_le_of_lt (mul_le_mul su (pow_le_pow_left₀ hl lu 5)
      (pow_nonneg hl _) (by norm_num)) (by norm_num)
/-- Exact quotient-block reduction in every positive order, including the
last integer count used in the fourth-order finite cover. -/
theorem integerReduction :
    (∀ (k : ℕ) (x : ℝ), piltzSummatory (k + 1) x = (box k ⌊x⌋₊ : ℝ)) ∧
    piltzSummatory 4 2999 = 405767 := by
  constructor
  · intro k x
    rw [piltzSummatory, box_eq, Nat.cast_sum]
  · norm_num [floorCount, Nat.floor_ofNat, cnt2999]
/-- Integer power checks and two rational endpoint tests certify every
real argument in the half-open interval, including its interior jumps. -/
theorem finiteCertificate (r : ℝ) (i j m p t : ℕ)
    (hr : 0 ≤ r) (hi₀ : 1 ≤ i) (hij : i < j)
    (hm : 2 ^ m ≤ i ^ 128) (hp : j ^ 128 ≤ 2 ^ p) (ht : t ^ 2 ≤ i * 1000000)
    (hu : (box 3 (j - 1) : ℝ) - i * poly 0.654 0.981 0.272 (lo m) <
      r * ((t : ℝ) / 1000 * (lo m) ^ 5))
    (hl : j * poly 0.655 0.982 0.273 (hi p) - (box 3 i : ℝ) <
      r * ((t : ℝ) / 1000 * (lo m) ^ 5))
    (a b c x : ℝ) (hc : Coeffs a b c) (hx : (i : ℝ) ≤ x) (hy : x < (j : ℝ)) :
    |piltzSummatory 4 x - x * poly a b c (Real.log x)| < r * (Real.sqrt x * Real.log x ^ 5) :=
  band r i j m p t (box 3 i) (box 3 (j - 1)) hr hi₀ hij hm hp ht rfl rfl hu hl hc hx hy
/-- Recover the cubic from the pinned complex circle integral. -/
theorem cubic (x : ℝ) (hx : 2 ≤ x) :
    (piltzMainTerm 4 x).re = x * poly pa pb pc (Real.log x) :=
  residue4 x hx
/-- Every admissible constant is at least the signed ratio at two. -/
theorem lower (K : ℝ)
    (hK : ∀ x : ℝ, 2 ≤ x → |piltzError 4 x| ≤ K * W x) : Cstar ≤ K :=
  necessary K hK
/-- Explicit witness that the coefficient box is nonempty. -/
theorem rationalWitness :
    Coeffs 0.654431329803065721213024180164 0.981468265174887502926553961301
      0.272778435718839091294709053439 := by
  norm_num [Coeffs]
/-- A universal statement on a rational box of cubic polynomials.
The sharp ratio and all real arguments below 3000 are checked in Lean. -/
theorem cubicFamily (a b c : ℝ) (hc : Coeffs a b c) :
    10.40306231324797015290 < peak a b c ∧ peak a b c < 10.40306231324797015291 ∧
    ∀ x : ℝ, 2 ≤ x → x < 3000 →
      |model a b c x| ≤ peak a b c * W x ∧
      (|model a b c x| = peak a b c * W x ↔ x = 2) ∧
      (13 ≤ x → |model a b c x| < 0.05 * W x) :=
  ⟨(peak_range hc).1, (peak_range hc).2, fun _ hl hu => finiteSharp hc hl hu⟩
/-- The finite part for the true error needs just the coefficient enclosure. -/
theorem initialError (hc : Coeffs pa pb pc) :
    10.40306231324797015290 < Cstar ∧ Cstar < 10.40306231324797015291 ∧
    ∀ x : ℝ, 2 ≤ x → x < 3000 →
      |piltzError 4 x| ≤ Cstar * W x ∧ (|piltzError 4 x| = Cstar * W x ↔ x = 2) ∧
      (13 ≤ x → |piltzError 4 x| < 0.05 * W x) :=
  ⟨(actual_range hc).1, (actual_range hc).2, initialActual hc⟩
end PiltzL4
