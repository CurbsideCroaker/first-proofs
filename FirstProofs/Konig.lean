import Mathlib

/-!
# Kőnig's theorem (graph theory)

In a bipartite graph, the largest matching has exactly as many edges as the smallest vertex
cover has vertices.

A bipartite graph is a relation `R : α → β → Prop` between two finite sets of vertices.
* A *matching* is a set of edges `M ⊆ α × β` no two of which share an endpoint.
* A *vertex cover* is a pair `(A, B)` of left and right vertices touching every edge.

Proof: from Hall's marriage theorem (already in Mathlib), via the deficiency version.
Let `S₀` be a set of left vertices maximising `|S| - |N(S)|`, with value `d`. After adding `d`
dummy right vertices joined to everything, Hall's condition holds, so every left vertex can be
matched; at most `d` of them use a dummy, giving a real matching of size `|α| - d`.
On the other hand `(α \ S₀, N(S₀))` is a cover of size `|α| - d`.

Mathlib's `docs/1000.yaml` lists Kőnig's theorem (graph theory) without a formalization.
-/

namespace FirstProofs

open Finset

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  (R : α → β → Prop) [∀ a b, Decidable (R a b)]

/-- A set of edges, no two sharing an endpoint. -/
def IsMatching (M : Finset (α × β)) : Prop :=
  (∀ p ∈ M, R p.1 p.2) ∧ Set.InjOn Prod.fst (M : Set (α × β)) ∧
    Set.InjOn Prod.snd (M : Set (α × β))

/-- Left vertices `A` and right vertices `B` touching every edge. -/
def IsCover (A : Finset α) (B : Finset β) : Prop :=
  ∀ a b, R a b → a ∈ A ∨ b ∈ B

/-- The right neighbours of a set of left vertices. -/
def nbhd (S : Finset α) : Finset β :=
  univ.filter fun b => ∃ a ∈ S, R a b

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem mem_nbhd {S : Finset α} {b : β} : b ∈ nbhd R S ↔ ∃ a ∈ S, R a b := by
  simp [nbhd]

omit [Fintype α] [Fintype β] [∀ a b, Decidable (R a b)] in
/-- The easy half: no matching is larger than any cover. -/
theorem matching_card_le_cover_card {M : Finset (α × β)} {A : Finset α} {B : Finset β}
    (hM : IsMatching R M) (hC : IsCover R A B) : M.card ≤ A.card + B.card := by
  have h1 : (M.filter fun p => p.1 ∈ A).card ≤ A.card :=
    card_le_card_of_injOn Prod.fst (fun p hp => (mem_filter.mp hp).2)
      (hM.2.1.mono (coe_subset.mpr (filter_subset _ _)))
  have h2 : (M.filter fun p => p.2 ∈ B).card ≤ B.card :=
    card_le_card_of_injOn Prod.snd (fun p hp => (mem_filter.mp hp).2)
      (hM.2.2.mono (coe_subset.mpr (filter_subset _ _)))
  have h3 : M ⊆ M.filter (fun p => p.1 ∈ A) ∪ M.filter (fun p => p.2 ∈ B) := by
    intro p hp
    rcases hC p.1 p.2 (hM.1 p hp) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp, h⟩)
  calc M.card ≤ _ := card_le_card h3
    _ ≤ _ := card_union_le _ _
    _ ≤ A.card + B.card := add_le_add h1 h2

/-- **Kőnig's theorem**: some matching and some cover have the same size. -/
theorem konig : ∃ (M : Finset (α × β)) (A : Finset α) (B : Finset β),
    IsMatching R M ∧ IsCover R A B ∧ M.card = A.card + B.card := by
  -- `S₀`: the set of left vertices of largest deficiency `|S| - |N(S)|`
  obtain ⟨S₀, -, hS₀⟩ := exists_max_image (univ : Finset (Finset α))
    (fun S => (S.card : ℤ) - (nbhd R S).card) ⟨∅, mem_univ _⟩
  have hdef0 : (nbhd R S₀).card ≤ S₀.card := by
    have h := hS₀ ∅ (mem_univ _)
    have hN0 : nbhd R (∅ : Finset α) = ∅ := by simp [nbhd]
    rw [hN0, card_empty, card_empty] at h
    omega
  set d := S₀.card - (nbhd R S₀).card with hd
  -- add `d` dummy right vertices joined to every left vertex
  let t : α → Finset (β ⊕ Fin d) := fun a => (univ.filter (R a ·)).disjSum univ
  have hall : ∀ s : Finset α, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · simp
    have hsub : (nbhd R s).disjSum (univ : Finset (Fin d)) ⊆ s.biUnion t := by
      intro x hx
      rw [mem_biUnion]
      rcases x with b | j
      · obtain ⟨a, ha, hab⟩ := (mem_nbhd R).mp (inl_mem_disjSum.mp hx)
        exact ⟨a, ha, inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _, hab⟩)⟩
      · exact ⟨a₀, ha₀, inr_mem_disjSum.mpr (mem_univ _)⟩
    have h1 := card_le_card hsub
    rw [card_disjSum, card_univ, Fintype.card_fin] at h1
    have h2 := hS₀ s (mem_univ _)
    omega
  -- Hall's theorem matches every left vertex
  obtain ⟨f, hfinj, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  -- keep the edges that went to real right vertices
  let M : Finset (α × β) := univ.filter fun p => f p.1 = Sum.inl p.2
  have hM : IsMatching R M := by
    refine ⟨fun p hp => ?_, fun p hp q hq h => ?_, fun p hp q hq h => ?_⟩
    · have h2 := hft p.1
      rw [(mem_filter.mp hp).2, inl_mem_disjSum] at h2
      exact (mem_filter.mp h2).2
    · have h1 : f p.1 = Sum.inl p.2 := (mem_filter.mp (mem_coe.mp hp)).2
      have h2 : f q.1 = Sum.inl q.2 := (mem_filter.mp (mem_coe.mp hq)).2
      rw [h, h2] at h1
      exact Prod.ext h (Sum.inl_injective h1).symm
    · have h1 : f p.1 = Sum.inl p.2 := (mem_filter.mp (mem_coe.mp hp)).2
      have h2 : f q.1 = Sum.inl q.2 := (mem_filter.mp (mem_coe.mp hq)).2
      exact Prod.ext (hfinj (by rw [h1, h2, h])) h
  -- at most `d` left vertices went to dummies, so `M` has at least `|α| - d` edges
  have hMcard : Fintype.card α - d ≤ M.card := by
    let Lft := univ.filter fun a : α => ∃ b, f a = Sum.inl b
    let Dum := univ.filter fun a : α => ¬ ∃ b, f a = Sum.inl b
    have hsplit : Lft.card + Dum.card = Fintype.card α :=
      (card_filter_add_card_filter_not (s := (univ : Finset α))
        (fun a => ∃ b, f a = Sum.inl b)).trans card_univ
    have hDum : Dum.card ≤ d := by
      have := card_le_card_of_injOn (s := Dum) (t := (∅ : Finset β).disjSum (univ : Finset (Fin d))) f
        (fun a ha => by
          have ha' := (mem_filter.mp ha).2
          rcases hfa : f a with b | j
          · exact absurd ⟨b, hfa⟩ ha'
          · exact inr_mem_disjSum.mpr (mem_univ _))
        hfinj.injOn
      simpa using this
    have hLft : Lft.card ≤ M.card := by
      have hsub : Lft ⊆ M.image Prod.fst := by
        intro a ha
        obtain ⟨b, hb⟩ := (mem_filter.mp ha).2
        exact mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
      exact (card_le_card hsub).trans (card_image_le)
    omega
  -- the cover: left vertices outside `S₀`, right vertices next to `S₀`
  have hC : IsCover R S₀ᶜ (nbhd R S₀) := by
    intro a b hab
    by_cases ha : a ∈ S₀
    · exact Or.inr ((mem_nbhd R).mpr ⟨a, ha, hab⟩)
    · exact Or.inl (mem_compl.mpr ha)
  refine ⟨M, S₀ᶜ, nbhd R S₀, hM, hC, ?_⟩
  have hle := matching_card_le_cover_card R hM hC
  have hS₀le : S₀.card ≤ Fintype.card α := card_le_univ S₀
  rw [card_compl] at hle ⊢
  omega

/-- **Kőnig's theorem**, max = min form: there is a matching and a cover of equal size, so that
matching is a largest matching and that cover is a smallest cover. -/
theorem konig_max_matching_eq_min_cover : ∃ (M : Finset (α × β)) (A : Finset α) (B : Finset β),
    IsMatching R M ∧ IsCover R A B ∧ M.card = A.card + B.card ∧
      (∀ M', IsMatching R M' → M'.card ≤ M.card) ∧
      (∀ A' B', IsCover R A' B' → A.card + B.card ≤ A'.card + B'.card) := by
  obtain ⟨M, A, B, hM, hC, h⟩ := konig R
  exact ⟨M, A, B, hM, hC, h, fun M' hM' => h ▸ matching_card_le_cover_card R hM' hC,
    fun A' B' hC' => h ▸ matching_card_le_cover_card R hM hC'⟩

end FirstProofs
