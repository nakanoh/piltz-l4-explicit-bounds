module

public import Bounds.Assembly
public import Bounds.Small
public import Bounds.Window
import Mathlib.Tactic.NormNum

/-!
# Explicit Piltz bounds: proved reductions and the exact analytic inputs

The first eleven results require no unproved research estimate. The final
four results list their open analytic inputs in the statement.
-/

public section
open Explicit
namespace PiltzL4

/-- Recover the cubic from the pinned complex circle integral. -/
theorem cubic (x : ℝ) (hx : 2 ≤ x) :
    (piltzMainTerm 4 x).re = x * poly pa pb pc (Real.log x) :=
  residue4 x hx

/-- Every admissible constant is at least the signed ratio at two. -/
theorem lower (K : ℝ)
    (hK : ∀ x : ℝ, 2 ≤ x → |piltzError 4 x| ≤ K * W x) : Cstar ≤ K :=
  necessary K hK

/-- Direct bounds for the summatory function without an error estimate. -/
theorem rankin (k : ℕ) (x t : ℝ) (hx : 0 ≤ x) (ht : 0 < t) :
    piltzSummatory (k+1) x ≤ x^(1+t) * (1 + 1/t)^k :=
  rankinEstimate k x t hx ht

theorem counting (k : ℕ) (x : ℝ) (hk : 5 ≤ k) (hx : 2 ≤ x) :
    0 ≤ piltzSummatory k x ∧ piltzSummatory k x ≤ x * (Real.exp 1 * B k x)^(k-1) :=
  countSize k x hk hx

/-- Both identities at the selected smoothing scale. -/
theorem balance (k : ℕ) (x : ℝ) (hk : 5 ≤ k) (hx : 2 ≤ x) :
    x * h k x = 2 * ((k:ℝ)+2) * 3000^6 * x ^ gTheta k * B k x ^ gQ k ∧
    Real.sqrt x * 1000^(k-4) * (3 * B k x)^k * R k x ^ gP k =
      81 * x ^ gTheta k * B k x^(k-1) * B k x ^ gQ k :=
  ⟨smoothingIdentity k (lt_of_lt_of_le (by norm_num) hx), momentIdentity k hk hx⟩

theorem tailMajorant (L : ℝ) :
    (32 ≤ L → G L < 0.046) ∧ (44 ≤ L → G L < 0.027) ∧ (95 ≤ L → G L < 0.010) :=
  ⟨G32,G44,G95⟩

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

/-- Elementary height and local pole estimates via the fractional part. -/
theorem poleAndLow : PoleBound ∧ SmallZeta :=
  ⟨poleEstimate, smallHeight⟩

/-- An unconditional portion of Theorem II, uniform in the order. -/
theorem theoremIIWide (k : ℕ) (x : ℝ) (hk : 5 ≤ k) (hx : 2 ≤ x)
    (hw : 1 ≤ h k x) :
    |piltzError k x| ≤ 8 * ((k:ℝ)+2) * 3000^6 * x ^ (((k:ℝ)-1)/((k:ℝ)+2)) *
      (Real.exp 1 * B k x)^(k-1) * B k x ^ (6/((k:ℝ)+2)) :=
  wideBound k x hk hx hw

/-- Concrete range contained in the large-window region. -/
theorem theoremIIInitial (k : ℕ) (x : ℝ) (hk : 5 ≤ k) (hx : 2 ≤ x)
    (hu : x ≤ (3000:ℝ)^(2*(k+2))) :
    |piltzError k x| ≤ 8 * ((k:ℝ)+2) * 3000^6 * x ^ (((k:ℝ)-1)/((k:ℝ)+2)) *
      (Real.exp 1 * B k x)^(k-1) * B k x ^ (6/((k:ℝ)+2)) :=
  wideBound k x hk hx (wideWindow k x hk hx hu)

/-- The finite part for the true error needs just the coefficient enclosure. -/
theorem initialError (hc : Coeffs pa pb pc) :
    10.40306231324797015290 < Cstar ∧ Cstar < 10.40306231324797015291 ∧
    ∀ x : ℝ, 2 ≤ x → x < 3000 →
      |piltzError 4 x| ≤ Cstar * W x ∧ (|piltzError 4 x| = Cstar * W x ↔ x = 2) ∧
      (13 ≤ x → |piltzError 4 x| < 0.05 * W x) :=
  ⟨(actual_range hc).1, (actual_range hc).2, initialActual hc⟩

/-- The fourth-moment hypothesis suffices for the entire integral budget. -/
theorem fourthBudgetFromMoments (hm : ZetaFourth) :
    ∀ x : ℝ, 2 ≤ x → 32 ≤ Real.log x →
      fourthIntegral x ≤ 700000 + F4 (V4 (Real.log x)) / Real.log 2 +
        1.2 * f4 (V4 (Real.log x)) :=
  fromZeta smallHeight hm

/-- Theorem I, conditional on the four displayed analytic inputs. -/
theorem theoremI (hc : Coeffs pa pb pc) (hm : ZetaFourth)
    (hp : LargeInput (piltzError 4) fourthIntegral pa pb pc)
    (ht : HyperbolaInputs (piltzError 4) (doubleRemainder g0) (correction g0)) :
    10.40306231324797015290 < Cstar ∧ Cstar < 10.40306231324797015291 ∧
    IsLeast {K : ℝ | ∀ x : ℝ, 2 ≤ x → |piltzError 4 x| ≤ K * W x} Cstar ∧
    ∀ x : ℝ, 2 ≤ x →
      |piltzError 4 x| ≤ Cstar * W x ∧ (|piltzError 4 x| = Cstar * W x ↔ x = 2) ∧
      (13 ≤ x → |piltzError 4 x| < 0.05 * W x) ∧
      (44 ≤ Real.log x → |piltzError 4 x| < 0.027 * W x) ∧
      (95 ≤ Real.log x → |piltzError 4 x| < 0.010 * W x) ∧
      |piltzError 4 x| < 106000 * x ^ (3/5 : ℝ) :=
  ⟨(actual_range hc).1, (actual_range hc).2, bestFour hc smallHeight hm hp ht,
    globalFour hc smallHeight hm hp ht⟩

/-- Theorem II, uniform in the order and conditional on the listed inputs. -/
theorem theoremII (k : ℕ) (x : ℝ) (hk : 5 ≤ k) (hx : 2 ≤ x)
    (hsm : FinitePerron piltzSummatory mainReal J k x)
    (h4 : ZetaFourth) (h6 : ZetaSixth) :
    |piltzError k x| ≤ 8 * ((k:ℝ)+2) * 3000^6 * x ^ (((k:ℝ)-1)/((k:ℝ)+2)) *
      (Real.exp 1 * B k x)^(k-1) * B k x ^ (6/((k:ℝ)+2)) :=
  reducedGeneral piltzSummatory mainReal J k x hk hx (countSize k x hk hx)
    (localContour k x hk hx poleEstimate) hsm (momentBlocks k x hk hx smallHeight.low h4 h6)

end PiltzL4
