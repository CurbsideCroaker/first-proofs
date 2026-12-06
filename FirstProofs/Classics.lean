import Mathlib

/-!
# 고전 정리 네 개

Mathlib에 이미 있는 결론을 그대로 가져다 쓰지 않고, 증명의 뼈대를 직접 세웠다.
-/

namespace FirstProofs

/-! ## 1. 홀수의 합은 제곱수 -/

/-- 1 + 3 + 5 + ⋯ + (2n − 1) = n². -/
theorem sum_odd (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-! ## 2. 소수는 끝없이 많다 (유클리드) -/

/-- 어떤 수 n을 잡아도 그보다 큰 소수가 있다. n! + 1의 가장 작은 소인수가 그 소수다. -/
theorem exists_prime_gt (n : ℕ) : ∃ p, n < p ∧ p.Prime := by
  have hm : n.factorial + 1 ≠ 1 := by
    have := Nat.factorial_pos n
    omega
  have pp : (n.factorial + 1).minFac.Prime := Nat.minFac_prime hm
  refine ⟨(n.factorial + 1).minFac, ?_, pp⟩
  by_contra h
  rw [not_lt] at h
  -- p ≤ n 이면 p는 n!을 나누고, n! + 1도 나누니 1을 나눈다
  have h1 : (n.factorial + 1).minFac ∣ n.factorial := Nat.dvd_factorial pp.pos h
  have h2 : (n.factorial + 1).minFac ∣ n.factorial + 1 := Nat.minFac_dvd _
  have h3 : (n.factorial + 1).minFac ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact pp.one_lt.ne' (Nat.dvd_one.mp h3)

/-- 소수의 집합은 무한집합이다. -/
theorem primes_infinite : {p : ℕ | p.Prime}.Infinite :=
  Set.infinite_of_forall_exists_gt fun n => by
    obtain ⟨p, hnp, hp⟩ := exists_prime_gt n
    exact ⟨p, hp, hnp⟩

/-! ## 3. √2는 분수가 아니다 -/

/-- a² = 2b² 를 만족하는 자연수는 b = 0 뿐이다. 곧 (a / b)² = 2 인 분수는 없다.
무한 강하법: a가 짝수라서 a = 2c 로 쓰면 b² = 2c² 이 되고, 더 작은 해가 또 생긴다. -/
theorem sq_eq_two_mul_sq {a b : ℕ} (h : a ^ 2 = 2 * b ^ 2) : b = 0 := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    have ha : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow ⟨b ^ 2, h⟩
    obtain ⟨c, rfl⟩ := ha
    have hb : b ^ 2 = 2 * c ^ 2 := by nlinarith
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc
      simpa using hb
    · have hlt : b < 2 * c := by
        by_contra hh
        rw [not_lt] at hh
        nlinarith [Nat.mul_le_mul hh hh]
      have := ih b hlt hb
      omega

/-! ## 4. 4k + 3 꼴의 수는 두 제곱수의 합이 될 수 없다 -/

/-- 정수의 제곱을 4로 나눈 나머지는 0 아니면 1이다. -/
theorem sq_mod_four (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases this with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

/-- 그래서 a² + b² 를 4로 나눈 나머지는 3이 될 수 없다. 3, 7, 11, 19, …는 두 제곱수의 합이 아니다. -/
theorem sum_two_sq_mod_four_ne_three (a b : ℤ) : (a ^ 2 + b ^ 2) % 4 ≠ 3 := by
  intro h
  rw [Int.add_emod] at h
  rcases sq_mod_four a with ha | ha <;> rcases sq_mod_four b with hb | hb <;>
    simp [ha, hb] at h

end FirstProofs
