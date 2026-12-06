# first-proofs

[![Lean Action CI](https://github.com/CurbsideCroaker/first-proofs/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/CurbsideCroaker/first-proofs/actions/workflows/lean_action_ci.yml)

Classical theorems proved in Lean 4 with Mathlib. A passing build means the computer has checked every step of every proof.

## Ramsey's theorem (not yet in Mathlib)

Mathlib's own trackers list both of these as not yet formalized in Mathlib
(`docs/100.yaml` entry 31, and "Theorem on friends and strangers" in `docs/1000.yaml`).

| Theorem | Statement | Lean name |
| :--- | :--- | :--- |
| Ramsey's theorem for graphs | Every graph on at least C(s + t, s) vertices has a clique of size s + 1 or an independent set of size t + 1, i.e. R(s + 1, t + 1) ≤ C(s + t, s) | `FirstProofs.ramsey` |
| Friends and strangers | Among any six people there are three mutual friends or three mutual strangers | `FirstProofs.friends_and_strangers` |
| Six is optimal | The 5-cycle has neither, so R(3, 3) = 6 | `FirstProofs.pentagon_no_mono_triangle` |

Proofs: [`FirstProofs/Ramsey.lean`](FirstProofs/Ramsey.lean).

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
