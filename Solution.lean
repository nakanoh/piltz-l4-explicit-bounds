module

public import Bounds.AllOrders
public import Bounds.Assembly
public import Bounds.Small
public import Bounds.Window
import Mathlib.Tactic.NormNum

/-!
# Explicit Piltz bounds: proved reductions and the exact analytic inputs

The first fifteen results require no unproved research estimate. The final
four results list their open analytic inputs in the statement.
-/

public section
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
