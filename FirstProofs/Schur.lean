import Mathlib

/-!
# Schur's theorem (Ramsey theory)

For every number of colours `r` there is an `N` such that, however `1, 2, …, N` are
coloured with `r` colours, some `x`, `y` and `x + y` all get the same colour.

The proof goes through the multicolour Ramsey theorem for triangles: colour the edge
`{i, j}` of a complete graph by the colour of `|i - j|`; a monochromatic triangle
`i < j < k` gives `x = j - i`, `y = k - j`, `x + y = k - i`.

Mathlib's `docs/1000.yaml` lists "Schur's theorem" without a formalization.
That entry is the Wikidata item covering several theorems named after Schur; this file
proves the one in Ramsey theory.
-/

namespace FirstProofs

open Finset

/-- Enough vertices to force a monochromatic triangle with `r` colours:
`2, 3, 6, 17, …` (the classical bound `R(3, …, 3) ≤ r (f (r - 1) - 1) + 2`). -/
def triBound : ℕ → ℕ
  | 0 => 2
  | r + 1 => (r + 1) * (triBound r - 1) + 2

theorem two_le_triBound (r : ℕ) : 2 ≤ triBound r := by
  cases r <;> simp [triBound]

/-- **Multicolour Ramsey theorem for triangles.** If every edge between distinct vertices
of `A` gets a colour from the palette `P`, and `A` has at least `triBound P.card`
vertices, then there is a monochromatic triangle.
(The colouring need not even be symmetric.) -/
theorem mono_triangle {V : Type*} [DecidableEq V] (c : V → V → ℕ) (P : Finset ℕ) (A : Finset V)
    (hA : triBound P.card ≤ A.card) (hP : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c x y ∈ P) :
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ c x y = c x z ∧ c x y = c y z := by
  induction hm : P.card generalizing P A with
  | zero =>
    -- no colours at all, but there is an edge: impossible
    rw [hm] at hA
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < A.card by simp [triBound] at hA; omega)
    have := hP x hx y hy hxy
    simp [card_eq_zero.mp hm] at this
  | succ m ih =>
    rw [hm] at hA
    simp only [triBound] at hA
    obtain ⟨v, hv⟩ : A.Nonempty := card_pos.mp (by omega)
    -- pigeonhole: some colour `col` is used by at least `triBound m` edges at `v`
    have hmaps : ∀ w ∈ A.erase v, c v w ∈ P := fun w hw =>
      hP v hv w (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm
    have hbig : P.card * (triBound m - 1) < (A.erase v).card := by
      rw [card_erase_of_mem hv, hm]
      omega
    obtain ⟨col, hcol, hF⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hbig
    set F := (A.erase v).filter (fun w => c v w = col) with hFdef
    have hFA : F ⊆ A := (filter_subset _ _).trans (erase_subset _ _)
    by_cases hedge : ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ c x y = col
    · -- an edge of colour `col` inside `F` closes a triangle with `v`
      obtain ⟨x, hx, y, hy, hxy, hc'⟩ := hedge
      obtain ⟨hxA, hvx⟩ := mem_filter.mp hx
      obtain ⟨hyA, hvy⟩ := mem_filter.mp hy
      exact ⟨v, hv, x, hFA hx, y, hFA hy, (ne_of_mem_erase hxA).symm,
        (ne_of_mem_erase hyA).symm, hxy, hvx.trans hvy.symm, hvx.trans hc'.symm⟩
    · -- otherwise `F` only uses the other `m` colours
      push Not at hedge
      have hP' : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → c x y ∈ P.erase col := fun x hx y hy hxy =>
        mem_erase.mpr ⟨hedge x hx y hy hxy, hP x (hFA hx) y (hFA hy) hxy⟩
      obtain ⟨x, hx, y, hy, z, hz, h⟩ :=
        ih (P.erase col) F (by rw [card_erase_of_mem hcol, hm, Nat.add_sub_cancel]; have := two_le_triBound m; omega) hP'
          (by rw [card_erase_of_mem hcol, hm]; rfl)
      exact ⟨x, hFA hx, y, hFA hy, z, hFA hz, h⟩

/-- **Schur's theorem.** For every `r` there is an `N` such that every colouring of the
positive integers with `r` colours has `x, y > 0` with `x + y ≤ N` and
`x`, `y`, `x + y` all the same colour. -/
theorem schur (r : ℕ) : ∃ N, ∀ χ : ℕ → Fin r,
    ∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ N ∧ χ x = χ y ∧ χ x = χ (x + y) := by
  refine ⟨triBound r, fun χ => ?_⟩
  -- colour the edge `{i, j}` by the colour of the distance `|i - j|`
  let c : ℕ → ℕ → ℕ := fun i j => (χ (i - j + (j - i)) : ℕ)
  have hP : ∀ x ∈ range (triBound r), ∀ y ∈ range (triBound r), x ≠ y → c x y ∈ range r :=
    fun x _ y _ _ => mem_range.mpr (χ _).isLt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, h1, h2⟩ :=
    mono_triangle c (range r) (range (triBound r)) (by simp) hP
  simp only [mem_range] at hx hy hz
  have e1 : χ (x - y + (y - x)) = χ (x - z + (z - x)) := Fin.ext h1
  have e2 : χ (x - y + (y - x)) = χ (y - z + (z - y)) := Fin.ext h2
  -- of the three distances between distinct points, one is the sum of the other two
  rcases (by omega : (x - y + (y - x)) + (y - z + (z - y)) = x - z + (z - x) ∨
      (x - y + (y - x)) + (x - z + (z - x)) = y - z + (z - y) ∨
      (x - z + (z - x)) + (y - z + (z - y)) = x - y + (y - x)) with h | h | h
  · exact ⟨_, _, by omega, by omega, by omega, e2, by rw [h]; exact e1⟩
  · exact ⟨_, _, by omega, by omega, by omega, e1, by rw [h]; exact e2⟩
  · exact ⟨_, _, by omega, by omega, by omega, e1.symm.trans e2, by rw [h]; exact e1.symm⟩

end FirstProofs
