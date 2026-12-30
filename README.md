**SELF-CONTAINED / EXPLICIT** for the core results. **CONDITIONAL / EXPLICIT** for the two all-range theorems.

# Explicit bounds for Piltz divisor errors in Lean 4

| Declaration in `PiltzL4` | Proof status | Constants | Scope | Comparator |
| --- | --- | --- | --- | --- |
| `allOrderResidues` | SELF-CONTAINED | EXPLICIT | Residue polynomial and leading coefficient at every positive order | Yes |
| `endpointPrecision` | SELF-CONTAINED | EXPLICIT | Rational enclosures for log 2, the square root of 2 and W(2) | Yes |
| `integerReduction` | SELF-CONTAINED | EXPLICIT | Quotient-block counts at every order and the last grid count | Yes |
| `finiteCertificate` | SELF-CONTAINED | EXPLICIT | Integer certificates for a whole real interval | Yes |
| `cubic` | SELF-CONTAINED | EXPLICIT | Exact cubic main term for order four | Yes |
| `lower` | SELF-CONTAINED | EXPLICIT | Necessary lower bound from the value at two | Yes |
| `rankin` | SELF-CONTAINED | EXPLICIT | Rankin bound for the summatory function | No |
| `counting` | SELF-CONTAINED | EXPLICIT | Uniform count estimate | No |
| `balance` | SELF-CONTAINED | EXPLICIT | Identities for the two smoothing scales | No |
| `tailMajorant` | SELF-CONTAINED | EXPLICIT | Three explicit bounds for the analytic majorant | No |
| `rationalWitness` | SELF-CONTAINED | EXPLICIT | A rational example in the coefficient box | Yes |
| `cubicFamily` | SELF-CONTAINED | EXPLICIT | Sharp finite bounds for the entire family of cubics | Yes |
| `poleAndLow` | SELF-CONTAINED | EXPLICIT | Local pole and low-height zeta bounds | No |
| `theoremIIWide` | SELF-CONTAINED | EXPLICIT | Theorem II where the smoothing width is at least one | No |
| `theoremIIInitial` | SELF-CONTAINED | EXPLICIT | Theorem II up to the explicit power cutoff | No |
| `initialError` | CONDITIONAL | EXPLICIT | True fourth error below 3000 under the coefficient enclosure | Yes |
| `fourthBudgetFromMoments` | CONDITIONAL | EXPLICIT | Integral budget under the fourth-moment estimate | No |
| `theoremI` | CONDITIONAL | EXPLICIT | Theorem I on the full ray under four hypotheses | No |
| `theoremII` | CONDITIONAL | EXPLICIT | Theorem II on the full ray under three hypotheses | No |

The core contains no unproved research inputs. The finite polynomial-family result quantifies over a specified coefficient box. Applying it to the derivatives of the actual zeta function requires a separate enclosure.

## Global estimates and current limits

The main **unconditional** error estimate is uniform in every integer order
$k\ge5$. It proves the requested bound for every real $2\le x\le 3000^{2(k+2)}$,
and more generally wherever the smoothing width $h$ below is at least one.
Both **all-range** results are **conditional with explicit constants**.
Four analytic inputs remain for Theorem I and three for Theorem II, with one
in common. Their [exact statements](INPUTS.md) are part of the Lean types.

## Definitions and scope

We follow the [pinned Formal Conjectures definitions](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/PiltzDivisorProblem.lean).
The ordered divisor count is summed inclusively through $\lfloor x\rfloor$.
The error $\Delta_k(x)$ subtracts the real part of the main term $M_k(x)$
defined by the positively oriented circle of radius $1/2$ about one.
See [Arithmetic](Bounds/Arithmetic.lean), [Integrals](Bounds/Integrals.lean) and
[the public statements](Solution.lean). All result names below are in
`PiltzL4`. Definitions are in `Explicit`.

Write $L=\log x$, $B=4+L/(k-1)$,
$R=x^{3/(k+2)}/(3000^6 B^{6/(k+2)})$ and $h=2(k+2)/R$.
The estimate in Theorem II is

$$
|\Delta_k(x)|\le 8(k+2)\,3000^6\,x^{(k-1)/(k+2)}(eB)^{k-1}B^{6/(k+2)}.
$$

| Result | Domain and proof status |
| --- | --- |
| `theoremIIInitial` | Unconditional for every $k\ge5$ and $2\le x\le 3000^{2(k+2)}$. |
| `theoremIIWide` | Unconditional for $k\ge5$, $x\ge2$ and $h\ge1$. |
| `theoremII` | All $k\ge5$ and $x\ge2$, given `FinitePerron`, `ZetaFourth` and `ZetaSixth`. |

The first two estimates can be much larger than the summatory function.
They give no asymptotic saving for a fixed order on the unbounded ray.
The proof uses a Rankin estimate for the count, analytic continuation of the
fractional-part Mellin transform, removal of the pole and a smaller contour.
The all-range proof also bounds the sum of the weighted dyadic blocks,
eliminates the finite cutoff loss and balances the powers in $x$ and $B$.

For order four put $W(x)=\sqrt{x}(\log x)^5$ and
$C_*=(5-\operatorname{Re} M_4(2))/W(2)$. Under the four hypotheses
`Coeffs pa pb pc`, `ZetaFourth`, `LargeInput` and `HyperbolaInputs`,
`theoremI` proves for every real $x\ge2$

$$
|\Delta_4(x)|\le C_* W(x),\qquad
10.40306231324797015290<C_*<10.40306231324797015291 .
$$

It proves leastness, equality exactly at 2, strict ratio bounds 0.05 for
$x\ge13$, 0.027 for $L\ge44$ and 0.010 for $L\ge95$, and the strict
bound $106000\,x^{3/5}$ throughout the domain.

## Which parts are closed?

| Declaration | Lean result |
| --- | --- |
| `cubic` | The real fourth main term equals $xP(L)$ for $x\ge2$. The coefficients come from derivatives at the removable pole. |
| `lower` | Evaluating any proposed global bound at 2 forces its coefficient to be at least $C_*$. This implication establishes necessity only. |
| `rankin`, `counting`, `balance` | Elementary order-uniform counting bounds and both smoothing-scale identities. |
| `poleAndLow` | The local pole bound and both low-height zeta estimates. Unit-interval averaging proves the weighted fractional-part integral is at most one. |
| `tailMajorant` | The numerical majorant $G(L)$ from equation (8) is strictly below 0.046, 0.027 and 0.010 at and beyond 32, 44 and 95 respectively. |
| `rationalWitness`, `cubicFamily` | The box of cubic coefficients is nonempty. For every member, the sharp ratio interval, equality condition and tail from 13 hold on $2\le x<3000$. |

For `cubicFamily` the coefficient box is the domain of a universal theorem.
The corresponding theorem `initialError` for the **actual** error needs
the unproved enclosure `Coeffs pa pb pc`. The proof treats $[2,3)$ separately
and joins 42 intervals using 79 kernel-checked summatory counts.
All assertions cover real arguments, including jumps. Decimal literals are
exact rationals. The kernel checks the grid independently of any script
used to select the intervals.

The fourth-moment assumption alone yields `fourthBudgetFromMoments`,
including convergence of the weighted integral in the large range.
The remaining analytic work includes the coefficient enclosure, the
hyperbola identity and estimates, the moment and pointwise estimates above
height 32, and smoothed inversion with drift control. The supplied
numerical checks do not discharge these obligations. The initial supremum
table for other starting points and the separate parameter-obstruction
results are outside this project.

This is a partial formalization of L4-Pilot-02. The conjectured exponent
$3/8$ for order four and the general conjecture remain open in this work.

## UNVERIFIED analytic inputs and future work

The enclosure of the actual derivatives at the pole, including the equivalent
Stieltjes-constant enclosures, remains UNVERIFIED in Lean. So do the global
statements of Theorem I and Theorem II without their hypotheses. See
[INPUTS.md](INPUTS.md) for the six distinct propositions. Independent numerical
computations supply evidence for the input intervals. They do not enter the
Lean proofs. The full supremum table at other starting points is also outside
the formalization.

## Verification

Use the Lean release in `lean-toolchain`, the locked Mathlib dependencies,
Python 3 with PyYAML, and Linux with Bubblewrap user namespaces enabled.
The [workflow](.github/workflows/verify.yml) loads the dedicated AppArmor
profile on Ubuntu 24.04.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
python3 scripts/verify.py
mapfile -t mods < <(sed -nE 's/^(public )?import (Mathlib[.].*)$/\2/p' Bounds/*.lean Challenge.lean Solution.lean | sort -u)
lake exe cache get "${mods[@]}"
ulimit -s 262144
lake --wfail build
lake env bash scripts/replay.sh
python3 scripts/query.py | lake env lean --stdin
lake comparator
```

The reference file imports only Mathlib and contains complete proofs.
The implementation is split across the Bounds modules. Both use the same
mathematical approach. The comparator checks the nine interfaces marked Yes,
including all four core requirements. The other ten results are additional
Solution declarations. All nineteen are queried for kernel dependencies and
all local Lean modules undergo replay. Proof checking validates each implication
with its written premises.

Licensed under Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
