module

public import Bounds.Arithmetic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# The fixed upstream main term and the critical-line integrals
Main term and error definitions adapted from The Formal Conjectures Authors
(2026), Apache-2.0. The radius, inclusivity and real part are unchanged.
-/

@[expose] public section
noncomputable section
namespace Explicit
open Complex MeasureTheory

noncomputable def piltzMainTerm (k : ℕ) (x : ℝ) : ℂ :=
  ((2 : ℕ) * (Real.pi : ℂ) * I)⁻¹ *
    ∮ s in C(1, 1 / (2 : ℕ)), riemannZeta s ^ k * (x : ℂ) ^ s / s

noncomputable def piltzError (k : ℕ) (x : ℝ) : ℝ :=
  piltzSummatory k x - (piltzMainTerm k x).re

def mainReal (k : ℕ) (x : ℝ) := (piltzMainTerm k x).re

def critical (t : ℝ) : ℂ := (1:ℂ)/2 + (t:ℂ) * Complex.I
def Z (t : ℝ) : ℝ := ‖riemannZeta (critical t)‖
def weight (k : ℕ) (r t : ℝ) : ℝ :=
  Z t ^ k / ‖critical t‖ * min 1 ((r/t)^(k+2))
def J (k : ℕ) (r T : ℝ) : ℝ := ∫ t in Set.Ioc (0:ℝ) T, weight k r t

def fourthIntegral (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0:ℝ), weight 4 (Real.sqrt x / 2) t

def doubleRemainder (g t : ℝ) :=
  piltzSummatory 2 t - t * (Real.log t + 2*g - 1)

def correction (g x : ℝ) :=
  ∫ t in Set.Ioi (Real.sqrt x), doubleRemainder g t * (Real.log (x/t) + 2*g) / t^2

end Explicit
end
