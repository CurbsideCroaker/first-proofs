# first-proofs

[![Lean Action CI](https://github.com/CurbsideCroaker/first-proofs/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/CurbsideCroaker/first-proofs/actions/workflows/lean_action_ci.yml)

Classical theorems proved in Lean 4 with Mathlib. A passing build means the computer has checked every step of every proof.

## Theorems not yet in Mathlib

Mathlib's own trackers (`docs/100.yaml` and `docs/1000.yaml`) list these as not yet formalized in Mathlib.

### Ramsey's theorem — [`FirstProofs/Ramsey.lean`](FirstProofs/Ramsey.lean)

| Theorem | Statement | Lean name |
| :--- | :--- | :--- |
| Ramsey's theorem for graphs | Every graph on at least C(s + t, s) vertices has a clique of size s + 1 or an independent set of size t + 1, i.e. R(s + 1, t + 1) ≤ C(s + t, s) | `FirstProofs.ramsey` |
| Friends and strangers | Among any six people there are three mutual friends or three mutual strangers | `FirstProofs.friends_and_strangers` |
| Six is optimal | The 5-cycle has neither, so R(3, 3) = 6 | `FirstProofs.pentagon_no_mono_triangle` |

### Schur's theorem — [`FirstProofs/Schur.lean`](FirstProofs/Schur.lean)

| Theorem | Statement | Lean name |
| :--- | :--- | :--- |
| Multicolour Ramsey for triangles | With r colours, 2, 3, 6, 17, … vertices force a monochromatic triangle | `FirstProofs.mono_triangle` |
| Schur's theorem | For every r there is N such that any r-colouring of 1, …, N has x, y, x + y of one colour | `FirstProofs.schur` |

The `1000.yaml` entry "Schur's theorem" points at a Wikidata item that covers several theorems named after Schur; this is the one in Ramsey theory.

### Mirsky–Newman theorem — [`FirstProofs/MirskyNewman.lean`](FirstProofs/MirskyNewman.lean)

| Theorem | Statement | Lean name |
| :--- | :--- | :--- |
| Mirsky–Newman | If finitely many arithmetic progressions split the integers into disjoint pieces, the largest modulus occurs at least twice (unless there is only one progression) | `FirstProofs.mirsky_newman` |

The proof sums a primitive root of unity over one full period.

### Kőnig's theorem — [`FirstProofs/Konig.lean`](FirstProofs/Konig.lean)

| Theorem | Statement | Lean name |
| :--- | :--- | :--- |
| Weak duality | No matching in a bipartite graph is larger than any vertex cover | `FirstProofs.matching_card_le_cover_card` |
| Kőnig's theorem | In a bipartite graph, the largest matching and the smallest vertex cover have the same size | `FirstProofs.konig_max_matching_eq_min_cover` |

Derived from Hall's marriage theorem (in Mathlib) by adding dummy vertices.

### Euler's theorem in geometry — [`FirstProofs/EulerTriangle.lean`](FirstProofs/EulerTriangle.lean)

| Theorem | Statement | Lean name |
| :--- | :--- | :--- |
| Euler's theorem | For any triangle, the distance d between circumcenter and incenter satisfies d² = R(R − 2r) | `FirstProofs.dist_incenter_circumcenter_sq` |
| Euler's inequality | R ≥ 2r | `FirstProofs.two_mul_inradius_le_circumradius` |

Stated with Mathlib's own `incenter`, `inradius`, `circumcenter` and `circumradius`, for a triangle in any Euclidean affine space.

## Warm-up classics

| Theorem | Statement | Lean name |
| :--- | :--- | :--- |
| Sum of odd numbers | 1 + 3 + ⋯ + (2n − 1) = n² | `FirstProofs.sum_odd` |
| Euclid | There are infinitely many primes (smallest prime factor of n! + 1) | `FirstProofs.primes_infinite` |
| √2 | If a² = 2b², then b = 0 (infinite descent) | `FirstProofs.sq_eq_two_mul_sq` |
| Sums of two squares | a² + b² never leaves remainder 3 mod 4 | `FirstProofs.sum_two_sq_mod_four_ne_three` |

Proofs: [`FirstProofs/Classics.lean`](FirstProofs/Classics.lean).

## How to check

The Lean version follows `lean-toolchain` (leanprover/lean4:v4.37.0-rc2).

```bash
lake exe cache get   # download precompiled Mathlib
lake build           # build everything
```

[`FirstProofs/AxiomAudit.lean`](FirstProofs/AxiomAudit.lean) prints the axioms of each theorem on every build.
Every theorem depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`.
