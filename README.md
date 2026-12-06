# first-proofs

**English** | [한국어](README.ko.md)

[![Lean Action CI](https://github.com/CurbsideCroaker/first-proofs/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/CurbsideCroaker/first-proofs/actions/workflows/lean_action_ci.yml)

Four classical theorems, proved in Lean 4 with Mathlib. A passing build means the computer has checked every step of every proof.

| Theorem | Statement | Lean name |
| :--- | :--- | :--- |
| Sum of odd numbers | 1 + 3 + ⋯ + (2n − 1) = n² | `FirstProofs.sum_odd` |
| Euclid | There are infinitely many primes (smallest prime factor of n! + 1) | `FirstProofs.primes_infinite` |
| √2 | If a² = 2b², then b = 0 (infinite descent) | `FirstProofs.sq_eq_two_mul_sq` |
| Sums of two squares | a² + b² never leaves remainder 3 mod 4 | `FirstProofs.sum_two_sq_mod_four_ne_three` |

The proofs are in [`FirstProofs/Classics.lean`](FirstProofs/Classics.lean).

## How to check

The Lean version follows `lean-toolchain` (leanprover/lean4:v4.37.0-rc2).

```bash
lake exe cache get   # download precompiled Mathlib
lake build           # build everything
```

[`FirstProofs/AxiomAudit.lean`](FirstProofs/AxiomAudit.lean) prints the axioms of each theorem on every build.
All of them are only `[propext, Classical.choice, Quot.sound]`, with no `sorry`.
