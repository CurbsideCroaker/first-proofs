import Mathlib

/-!
# Ramsey's theorem for graphs, and the theorem on friends and strangers

Neither is in Mathlib yet (see `docs/100.yaml`, entry 31, and `docs/1000.yaml`,
"Theorem on friends and strangers").

* `FirstProofs.ramsey`: every graph on at least `(s + t).choose s` vertices contains
  either a clique of size `s + 1` or an independent set of size `t + 1`.
  In the usual notation, `R(s + 1, t + 1) ≤ (s + t).choose s`.
* `FirstProofs.friends_and_strangers`: among any six people there are three mutual
  friends or three mutual strangers.
* `FirstProofs.pentagon_no_mono_triangle`: five people are not enough, so `R(3, 3) = 6`.
-/

namespace FirstProofs

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Ramsey's theorem inside a finite set of vertices `A`.
An independent set of `G` is a clique of the complement graph `Gᶜ`. -/
theorem ramsey_finset (s t : ℕ) (A : Finset V) (hA : (s + t).choose s ≤ A.card) :
    ∃ S ⊆ A, G.IsNClique (s + 1) S ∨ Gᶜ.IsNClique (t + 1) S := by
  induction s generalizing t A with
  | zero =>
    rw [Nat.choose_zero_right] at hA
    obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨{a}, by simpa using ha, Or.inl (isNClique_one.mpr ⟨a, rfl⟩)⟩
  | succ s ihs =>
    induction t generalizing A with
    | zero =>
      rw [Nat.add_zero, Nat.choose_self] at hA
      obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨{a}, by simpa using ha, Or.inr (isNClique_one.mpr ⟨a, rfl⟩)⟩
    | succ t iht =>
      -- Pick a vertex `v`; split the rest of `A` into its neighbours `N`
      -- and its non-neighbours `M`.
      have hpos : 0 < A.card := lt_of_lt_of_le (Nat.choose_pos (by omega)) hA
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      have hNM : ((A.erase v).filter (G.Adj v ·)).card +
          ((A.erase v).filter fun w => ¬ G.Adj v w).card = A.card - 1 := by
        rw [card_filter_add_card_filter_not, card_erase_of_mem hv]
      have hsplit : (s + 1 + (t + 1)).choose (s + 1) =
          (s + 1 + t).choose s + (s + 1 + t).choose (s + 1) := by
        rw [show s + 1 + (t + 1) = (s + 1 + t) + 1 by omega, Nat.choose_succ_succ']
      rw [hsplit] at hA
      -- Pigeonhole: `N` is big enough for `R(s + 1, t + 2)`,
      -- or `M` is big enough for `R(s + 2, t + 1)`.
      by_cases hN : (s + 1 + t).choose s ≤ ((A.erase v).filter (G.Adj v ·)).card
      · obtain ⟨S, hSN, hS⟩ := ihs (t + 1) _
          (by rw [show s + (t + 1) = s + 1 + t by omega]; exact hN)
        have hSA : S ⊆ A := hSN.trans ((filter_subset _ _).trans (erase_subset _ _))
        rcases hS with hS | hS
        · -- a clique among the neighbours of `v`, plus `v` itself
          refine ⟨insert v S, insert_subset hv hSA, Or.inl (hS.insert fun b hb => ?_)⟩
          exact (mem_filter.mp (hSN hb)).2
        · exact ⟨S, hSA, Or.inr hS⟩
      · have hM : (s + 1 + t).choose (s + 1) ≤
            ((A.erase v).filter fun w => ¬ G.Adj v w).card := by omega
        obtain ⟨S, hSM, hS⟩ := iht _ hM
        have hSA : S ⊆ A := hSM.trans ((filter_subset _ _).trans (erase_subset _ _))
        rcases hS with hS | hS
        · exact ⟨S, hSA, Or.inl hS⟩
        · -- an independent set among the non-neighbours of `v`, plus `v` itself
          refine ⟨insert v S, insert_subset hv hSA, Or.inr (hS.insert fun b hb => ?_)⟩
          obtain ⟨hbA, hnadj⟩ := mem_filter.mp (hSM hb)
          exact (compl_adj G v b).mpr ⟨(ne_of_mem_erase hbA).symm, hnadj⟩

/-- **Ramsey's theorem** for graphs: `R(s + 1, t + 1) ≤ (s + t).choose s`. -/
theorem ramsey [Fintype V] (s t : ℕ) (h : (s + t).choose s ≤ Fintype.card V) :
    ∃ S : Finset V, G.IsNClique (s + 1) S ∨ Gᶜ.IsNClique (t + 1) S := by
  obtain ⟨S, -, hS⟩ := ramsey_finset G s t univ (by rwa [card_univ])
  exact ⟨S, hS⟩

/-- **Friends and strangers**: in any graph on six vertices there are three vertices
that are pairwise adjacent or pairwise non-adjacent. -/
theorem friends_and_strangers (G : SimpleGraph (Fin 6)) :
    ∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ((G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) ∨ (¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj b c)) := by
  classical
  obtain ⟨S, hS | hS⟩ := ramsey G 2 2 (by rw [Fintype.card_fin]; decide)
  · obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hS
    exact ⟨a, b, c, G.ne_of_adj hab, G.ne_of_adj hac, G.ne_of_adj hbc, Or.inl ⟨hab, hac, hbc⟩⟩
  · obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hS
    rw [compl_adj] at hab hac hbc
    exact ⟨a, b, c, hab.1, hac.1, hbc.1, Or.inr ⟨hab.2, hac.2, hbc.2⟩⟩

/-- The 5-cycle: vertex `i` is adjacent to `i + 1` and `i - 1` (mod 5). -/
def pentagon : SimpleGraph (Fin 5) where
  Adj i j := j = i + 1 ∨ i = j + 1
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by decide⟩

instance : DecidableRel pentagon.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Six is optimal: the 5-cycle has no triangle and no three pairwise non-adjacent vertices.
Together with `friends_and_strangers`, this shows `R(3, 3) = 6`. -/
theorem pentagon_no_mono_triangle : ¬ ∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ((pentagon.Adj a b ∧ pentagon.Adj a c ∧ pentagon.Adj b c) ∨
      (¬pentagon.Adj a b ∧ ¬pentagon.Adj a c ∧ ¬pentagon.Adj b c)) := by
  decide

end FirstProofs
