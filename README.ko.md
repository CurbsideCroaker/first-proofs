# first-proofs

[English](README.md) | **한국어**

[![Lean Action CI](https://github.com/CurbsideCroaker/first-proofs/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/CurbsideCroaker/first-proofs/actions/workflows/lean_action_ci.yml)

Lean 4 + Mathlib으로 쓴 고전 정리 네 개. 빌드가 통과하면 컴퓨터가 증명을 한 줄도 빠짐없이 검사했다는 뜻이다.

| 정리 | 뜻 | Lean 이름 |
| :--- | :--- | :--- |
| 홀수의 합 | 1 + 3 + ⋯ + (2n − 1) = n² | `FirstProofs.sum_odd` |
| 유클리드 | 소수는 끝없이 많다 (n! + 1의 가장 작은 소인수) | `FirstProofs.primes_infinite` |
| √2 | a² = 2b² 이면 b = 0 (무한 강하법) | `FirstProofs.sq_eq_two_mul_sq` |
| 두 제곱수의 합 | a² + b² 를 4로 나눈 나머지는 3이 아니다 | `FirstProofs.sum_two_sq_mod_four_ne_three` |

증명은 [`FirstProofs/Classics.lean`](FirstProofs/Classics.lean)에 있다.

## 확인하는 법

Lean 버전은 `lean-toolchain`(leanprover/lean4:v4.37.0-rc2)을 따른다.

```bash
lake exe cache get   # Mathlib 미리 컴파일된 파일 받기
lake build           # 전체 빌드
```

[`FirstProofs/AxiomAudit.lean`](FirstProofs/AxiomAudit.lean)이 빌드할 때마다 각 정리의 공리를 출력한다.
모두 `[propext, Classical.choice, Quot.sound]` 뿐이고, `sorry`는 없다.
