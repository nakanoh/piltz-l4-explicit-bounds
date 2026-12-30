module

public import Bounds.Integrals
public import Bounds.Sharp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The fourth-order residue on the upstream circle

Complete the product of zeta with its pole factor continuously at one.
Cauchy's formula reduces the contour to the third derivative of an
analytic function. Leibniz's formula gives the cubic explicitly.
-/

@[expose] public section
noncomputable section
namespace Explicit
open Complex Set Metric
open scoped Topology Classical

/-- The pole factor times zeta, with its limiting value inserted at one. -/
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

/-- The analytic part of the integrand after removal of the pole and of x^s. -/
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

/-- Exact identification of the real part on the fixed contour. -/
theorem residue4 (x : ℝ) (hx : 2 ≤ x) :
    mainReal 4 x = x * poly pa pb pc (Real.log x) := by
  rw [mainReal, expandedFourth x (by linarith)]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    zero_mul, mul_zero, sub_zero, poly, pa, pb, pc]
  ring

end Explicit
end
