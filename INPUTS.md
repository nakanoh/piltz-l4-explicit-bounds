# Analytic inputs in the public theorem statements

Each definition below is transcribed from the indicated Lean source.
Arguments in the first two sections list every open analytic premise.
The exact types and domains can also be printed with the command in the README.

## Theorem I

| Binder | Proposition | Mathematical content |
| --- | --- | --- |
| hc | `Coeffs pa pb pc` | Three rational enclosures for the actual derivatives of the regularized zeta expression. This is the only analytic premise of `initialError`. |
| hm | `ZetaFourth` | Integral estimate (5) for every real dyadic starting height at least 32. Shared with Theorem II. It is the sole input of `fourthBudgetFromMoments`. |
| hp | `LargeInput (piltzError 4) fourthIntegral pa pb pc` | Inversion and main-term drift at a logarithmic shift for log x at least 32, as in (7). |
| ht | `HyperbolaInputs (piltzError 4) (doubleRemainder g0) (correction g0)` | On the closed logarithmic interval from 8 to 32, the identity (9), its integral-tail bound and a pointwise twofold error bound. |

## Theorem II

For each natural k at least 5 and each real x at least 2 the remaining inputs are

| Binder | Proposition | Mathematical content |
| --- | --- | --- |
| hsm | `FinitePerron piltzSummatory mainReal J k x` | For h less than 1, smoothed inversion with a main-term bound and arbitrary positive loss at a finite cutoff. |
| h4 | `ZetaFourth` | The fourth-moment bound above. |
| h6 | `ZetaSixth` | A pointwise one-sixth-power bound, with no sixth moment assumption. |

## Exact definitions


### Six remaining propositions

[`Coeffs`](Bounds/Sharp.lean)

```lean
def Coeffs (a b c : ℝ) : Prop :=
  0.654431329803065721213024180164 ≤ a ∧ a ≤ 0.654431329803065721213024180165 ∧
  0.981468265174887502926553961301 ≤ b ∧ b ≤ 0.981468265174887502926553961302 ∧
  0.272778435718839091294709053439 ≤ c ∧ c ≤ 0.272778435718839091294709053440
```

[`ZetaFourth`](Bounds/Blocks.lean)

```lean
def ZetaFourth : Prop :=
  ∀ T : ℝ, 32 ≤ T → (∫ t in Ioc T (2*T), Z t ^ 4) ≤ T * f4 (Real.log T + 3)
```

[`LargeInput`](Bounds/Drift.lean)

```lean
def LargeInput (E J : ℝ → ℝ) (a b c : ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x → 32 ≤ Real.log x →
    ∃ v : ℝ, |v| ≤ h4 x ∧
      |E x| ≤ x * h4 x * Real.exp (h4 x) * |drift4 a b c (Real.log x + v)| +
        Real.sqrt x * Real.exp (h4 x / 2) / Real.pi * J x
```

[`HyperbolaInputs`](Bounds/Hyperbola.lean)

```lean
def HyperbolaInputs (E e J : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x → 8 ≤ Real.log x → Real.log x ≤ 32 →
    E x = 2 * smallSum e x - (e (Real.sqrt x))^2 - 2*x*J x ∧
    |2*x*J x| ≤ (5 * (Real.log x + 4 * 0.578 + 4)) * x ^ (3/4 : ℝ) ∧
    ∀ t : ℝ, Real.sqrt x ≤ t → |e t| ≤ 2.5 * Real.sqrt t
```

[`FinitePerron`](Bounds/Reduction.lean)

```lean
def FinitePerron (D M : ℕ → ℝ → ℝ) (J : ℕ → ℝ → ℝ → ℝ) (k : ℕ) (x : ℝ) : Prop :=
  h k x < 1 → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    |D k x - M k x| ≤ Real.exp 1 * x * h k x * (Real.exp 1 * B k x)^(k-1) +
      Real.sqrt x * J k (R k x) (32 * 2^N) + ε
```

[`ZetaSixth`](Bounds/Blocks.lean)

```lean
def ZetaSixth : Prop :=
  ∀ T : ℝ, 32 ≤ T → ∀ t ∈ Ioc T (2*T), Z t ≤ 1000 * T ^ (1/6:ℝ) * (Real.log T + 3)
```

### Supporting quantities

[`poleProduct`](Bounds/Residue.lean)

```lean
def poleProduct : ℂ → ℂ := Function.update (fun s => (s-1) * riemannZeta s) 1 1
```

[`fourthCore`](Bounds/Residue.lean)

```lean
def fourthCore (s : ℂ) := (poleProduct s)^4 / s
```

[`pa`](Bounds/Residue.lean)

```lean
def pa : ℝ := (iteratedDeriv 1 fourthCore 1).re / (2 : ℕ)
```

[`pb`](Bounds/Residue.lean)

```lean
def pb : ℝ := (iteratedDeriv 2 fourthCore 1).re / (2 : ℕ)
```

[`pc`](Bounds/Residue.lean)

```lean
def pc : ℝ := (iteratedDeriv 3 fourthCore 1).re / (6 : ℕ)
```

[`poly`](Bounds/Sharp.lean)

```lean
noncomputable def poly (a b c u : ℝ) : ℝ := u^3/6 + a*u^2 + b*u + c
```

[`g0`](Bounds/Assembly.lean)

```lean
def g0 : ℝ := (pa + 1/2)/2
```

[`critical`](Bounds/Integrals.lean)

```lean
def critical (t : ℝ) : ℂ := (1:ℂ)/2 + (t:ℂ) * Complex.I
```

[`Z`](Bounds/Integrals.lean)

```lean
def Z (t : ℝ) : ℝ := ‖riemannZeta (critical t)‖
```

[`weight`](Bounds/Integrals.lean)

```lean
def weight (k : ℕ) (r t : ℝ) : ℝ :=
  Z t ^ k / ‖critical t‖ * min 1 ((r/t)^(k+2))
```

[`J`](Bounds/Integrals.lean)

```lean
def J (k : ℕ) (r T : ℝ) : ℝ := ∫ t in Set.Ioc (0:ℝ) T, weight k r t
```

[`fourthIntegral`](Bounds/Integrals.lean)

```lean
def fourthIntegral (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0:ℝ), weight 4 (Real.sqrt x / 2) t
```

[`f4`](Bounds/Large.lean)

```lean
def f4 (V : ℝ) : ℝ := V ^ 3 * (0.62 * Real.sqrt V + 5.4) ^ 2
```

[`h4`](Bounds/Drift.lean)

```lean
def h4 (x : ℝ) : ℝ := 24 / Real.sqrt x
```

[`drift4`](Bounds/Drift.lean)

```lean
def drift4 (a b c u : ℝ) : ℝ :=
  poly a b c u + (u ^ 2 / 2 + 2 * a * u + b)
```

[`doubleRemainder`](Bounds/Integrals.lean)

```lean
def doubleRemainder (g t : ℝ) :=
  piltzSummatory 2 t - t * (Real.log t + 2*g - 1)
```

[`smallSum`](Bounds/Hyperbola.lean)

```lean
noncomputable def smallSum (e : ℝ → ℝ) (x : ℝ) :=
  ∑ n ∈ Icc 1 ⌊Real.sqrt x⌋₊, (piltzDivisor 2 n : ℝ) * e (x / n)
```

[`correction`](Bounds/Integrals.lean)

```lean
def correction (g x : ℝ) :=
  ∫ t in Set.Ioi (Real.sqrt x), doubleRemainder g t * (Real.log (x/t) + 2*g) / t^2
```

[`B`](Bounds/General.lean)

```lean
def B (k : ℕ) (x : ℝ) : ℝ := 4 + Real.log x / ((k : ℝ) - 1)
```

[`gT`](Bounds/General.lean)

```lean
def gT (k : ℕ) : ℝ := 3 / ((k : ℝ) + 2)
```

[`gQ`](Bounds/General.lean)

```lean
def gQ (k : ℕ) : ℝ := 6 / ((k : ℝ) + 2)
```

[`R`](Bounds/General.lean)

```lean
def R (k : ℕ) (x : ℝ) : ℝ := x ^ gT k / (3000^6 * B k x ^ gQ k)
```

[`h`](Bounds/General.lean)

```lean
def h (k : ℕ) (x : ℝ) : ℝ := 2 * ((k : ℝ) + 2) / R k x
```

### Propositions proved in poleAndLow

[`PoleBound`](Bounds/Contour.lean)

```lean
def PoleBound : Prop :=
  ∀ s : ℂ, ‖s - 1‖ ≤ 1/4 →
    ‖poleProduct s‖ ≤ 1 + ‖s - 1‖ + (1 + ‖s - 1‖) * ‖s - 1‖ / (1 - ‖s - 1‖)
```

[`SmallZeta`](Bounds/Fourth.lean)

```lean
def SmallZeta : Prop :=
  (∀ t ∈ Ioc (0:ℝ) 1, Z t ≤ 5) ∧ ∀ t ∈ Ioc (1:ℝ) 32, Z t ≤ 6 * Real.sqrt t
```
