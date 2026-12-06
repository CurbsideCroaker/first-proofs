import Mathlib

/-!
# The Mirsky–Newman theorem

If finitely many arithmetic progressions `a i (mod n i)` split the natural numbers into
disjoint pieces (every number lies in exactly one of them), then the largest modulus occurs
at least twice — unless there is just one progression, the whole of `ℕ` (modulus `1`).

Because the progressions are periodic, covering `ℕ` exactly once is the same as covering `ℤ`
exactly once, so this is the usual statement about exact covering systems of the integers.

Proof (Mirsky, Newman; the finite root-of-unity version). Let `N = n k` be the largest modulus,
assumed to occur only once, `L` the product of all moduli and `ζ` a primitive `N`-th root of
unity. Summing `ζ ^ x` over `x < L` gives `0`. Splitting the sum by progressions, every
progression with `n i < N` contributes a geometric sum of the root of unity `ζ ^ n i ≠ 1`,
which is `0`, while progression `k` contributes `(L / N) * ζ ^ a k ≠ 0`. Contradiction.

Mathlib's `docs/1000.yaml` lists the Mirsky–Newman theorem without a formalization.
-/

namespace FirstProofs

open Finset

/-- **Mirsky–Newman.** If the progressions `a i (mod n i)` cover every natural number exactly
once and the largest modulus `n k` is not repeated, then `k` is the only progression. -/
theorem mirsky_newman {ι : Type*} [Fintype ι] [DecidableEq ι] (a n : ι → ℕ)
    (hn : ∀ i, 0 < n i) (hcover : ∀ x : ℕ, ∃! i, x ≡ a i [MOD n i])
    (k : ι) (hk : ∀ i ≠ k, n i < n k) : ∀ i, i = k := by
  by_cases hk1 : n k = 1
  · intro i
    by_contra hi
    have := hk i hi
    have := hn i
    omega
  exfalso
  -- for each `x`, the progression containing it
  choose g hg hguniq using hcover
  set L := ∏ i, n i with hL
  have hdvd : ∀ i, n i ∣ L := fun i => dvd_prod_of_mem n (mem_univ i)
  have hLpos : 0 < L := prod_pos fun i _ => hn i
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (n k) :=
    ⟨_, Complex.isPrimitiveRoot_exp (n k) (by have := hn k; omega)⟩
  have hζL : ζ ^ L = 1 := (hζ.pow_eq_one_iff_dvd L).mpr (hdvd k)
  -- a geometric sum of a root of unity other than `1` over a full period vanishes
  have geom0 : ∀ w : ℂ, w ≠ 1 → ∀ m, w ^ m = 1 → ∑ j ∈ range m, w ^ j = 0 := by
    intro w hw m hm
    rw [geom_sum_eq hw, hm, sub_self, zero_div]
  -- the numbers below `L` in progression `i` are `a i % n i + n i * j` for `j < L / n i`
  have fiber : ∀ i, (range L).filter (fun x => g x = i) =
      (range (L / n i)).image (fun j => a i % n i + n i * j) := by
    intro i
    ext x
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hx, rfl⟩
      refine ⟨x / n (g x), Nat.div_lt_div_of_lt_of_dvd (hdvd _) hx, ?_⟩
      have hx' : x % n (g x) = a (g x) % n (g x) := hg x
      rw [← hx']
      exact Nat.mod_add_div x (n (g x))
    · rintro ⟨j, hj, rfl⟩
      constructor
      · have h1 : a i % n i < n i := Nat.mod_lt _ (hn i)
        have h2 : n i * (j + 1) ≤ n i * (L / n i) := Nat.mul_le_mul_left _ hj
        rw [Nat.mul_div_cancel' (hdvd i), Nat.mul_succ] at h2
        linarith
      · symm
        apply hguniq
        show (a i % n i + n i * j) % n i = a i % n i
        rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  have hsum_i : ∀ i, ∑ x ∈ (range L).filter (fun x => g x = i), ζ ^ x =
      ζ ^ (a i % n i) * ∑ j ∈ range (L / n i), (ζ ^ n i) ^ j := by
    intro i
    rw [fiber i, sum_image]
    · rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [pow_add, pow_mul]
    · intro j₁ _ j₂ _ h
      exact Nat.eq_of_mul_eq_mul_left (hn i) (Nat.add_left_cancel h)
  -- the whole sum is `0` ...
  have htotal : ∑ x ∈ range L, ζ ^ x = 0 := by
    refine geom0 ζ (fun h1 => hk1 ?_) L hζL
    exact Nat.dvd_one.mp ((hζ.pow_eq_one_iff_dvd 1).mp (by rw [pow_one]; exact h1))
  -- ... but split by progressions only progression `k` survives
  rw [← sum_fiberwise (range L) g (fun x => ζ ^ x)] at htotal
  simp only [hsum_i] at htotal
  rw [sum_eq_single k] at htotal
  · rw [hζ.pow_eq_one] at htotal
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at htotal
    rcases mul_eq_zero.mp htotal with h | h
    · exact pow_ne_zero _ (hζ.ne_zero (by have := hn k; omega)) h
    · have := Nat.div_pos (Nat.le_of_dvd hLpos (hdvd k)) (hn k)
      rw [Nat.cast_eq_zero] at h
      omega
  · intro i _ hik
    rw [geom0 (ζ ^ n i) ?_ (L / n i) ?_, mul_zero]
    · intro h
      have := Nat.le_of_dvd (hn i) ((hζ.pow_eq_one_iff_dvd _).mp h)
      have := hk i hik
      omega
    · rw [← pow_mul, Nat.mul_div_cancel' (hdvd i), hζL]
  · intro h
    exact absurd (mem_univ k) h

end FirstProofs
