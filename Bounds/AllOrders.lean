module

public import Bounds.Residue
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The main term at every positive order

For order n + 1 the index j counts derivatives of the regular factor.
The corresponding power of log x is n - j. In particular the term j = 0
has coefficient 1 / n! for every n, including n = 0.
-/

@[expose] public section
noncomputable section
namespace Explicit
open Complex Set Metric

/-- Removing the pole before differentiating leaves a function regular
on the full closed disk of integration. -/
def residueCore (k : ℕ) (s : ℂ) : ℂ := poleProduct s ^ k / s

private theorem residueCore_diff (k : ℕ) :
    DifferentiableOn ℂ (residueCore k) (closedBall 1 (1/2)) := by
  have hn : ∀ s ∈ closedBall (1:ℂ) (1/2), s ≠ 0 := by
    intro s hs h
    subst s
    norm_num [mem_closedBall] at hs
  exact (poleProduct_diff.differentiableOn.pow k).div differentiableOn_id hn

/-- Coefficients of the residue polynomial in descending order. -/
def residueCoeff (n j : ℕ) : ℝ :=
  (n.choose j : ℝ) * (iteratedDeriv j (residueCore (n+1)) 1).re / n.factorial

theorem residueCoeff_zero (n : ℕ) : residueCoeff n 0 = 1 / (n.factorial : ℝ) := by
  simp [residueCoeff, residueCore, poleProduct]

/-- Cauchy's formula on the original circle of radius one half. -/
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

/-- An explicit finite expansion for the real main term at every x > 0. -/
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
