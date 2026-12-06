import Mathlib

/-!
# Four classical theorems

Each proof builds its own argument instead of quoting the finished result from Mathlib.
-/

namespace FirstProofs

/-! ## 1. The sum of the first n odd numbers is a square -/

/-- 1 + 3 + 5 + ⋯ + (2n − 1) = n². -/
theorem sum_odd (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-! ## 2. There are infinitely many primes (Euclid) -/

/-- For every n there is a prime greater than n: the smallest prime factor of n! + 1. -/
theorem exists_prime_gt (n : ℕ) : ∃ p, n < p ∧ p.Prime := by
  have hm : n.factorial + 1 ≠ 1 := by
    have := Nat.factorial_pos n
    omega
  have pp : (n.factorial + 1).minFac.Prime := Nat.minFac_prime hm
  refine ⟨(n.factorial + 1).minFac, ?_, pp⟩
  by_contra h
  rw [not_lt] at h
  -- If p ≤ n, then p divides n! and also n! + 1, hence it divides 1.
  have h1 : (n.factorial + 1).minFac ∣ n.factorial := Nat.dvd_factorial pp.pos h
  have h2 : (n.factorial + 1).minFac ∣ n.factorial + 1 := Nat.minFac_dvd _
  have h3 : (n.factorial + 1).minFac ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact pp.one_lt.ne' (Nat.dvd_one.mp h3)

/-- The set of primes is infinite. -/
theorem primes_infinite : {p : ℕ | p.Prime}.Infinite :=
  Set.infinite_of_forall_exists_gt fun n => by
    obtain ⟨p, hnp, hp⟩ := exists_prime_gt n
    exact ⟨p, hp, hnp⟩

/-! ## 3. √2 is not a fraction -/

/-- If a² = 2b² in the natural numbers, then b = 0; so no fraction a / b squares to 2.
Infinite descent: a must be even, and writing a = 2c gives b² = 2c², a smaller solution. -/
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

/-! ## 4. No number of the form 4k + 3 is a sum of two squares -/

/-- A square leaves remainder 0 or 1 when divided by 4. -/
theorem sq_mod_four (n : ℤ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases this with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

/-- Hence a² + b² never leaves remainder 3 mod 4: 3, 7, 11, 19, … are not sums of two squares. -/
theorem sum_two_sq_mod_four_ne_three (a b : ℤ) : (a ^ 2 + b ^ 2) % 4 ≠ 3 := by
  intro h
  rw [Int.add_emod] at h
  rcases sq_mod_four a with ha | ha <;> rcases sq_mod_four b with hb | hb <;>
    simp [ha, hb] at h

end FirstProofs
