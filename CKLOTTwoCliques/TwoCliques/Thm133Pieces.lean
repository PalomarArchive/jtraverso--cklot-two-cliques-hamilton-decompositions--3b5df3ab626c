/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Thm133Assemble

@[expose] public section

/-!
# Theorem 1.3.3: pieces in edge-relation form

The lemmas of the proof (Lemmas 2.5.4, 2.6.2, 2.6.3, Corollary 2.9.5) output each Hamilton cycle
`T s` with a symmetric relation `E s` along which `T s` is a cyclic chain. If every vertex has
exactly two `E s`-neighbours (as in Lemma 2.6.3), then `E s` is exactly the cycle adjacency
`CycAdj (T s)`: `rel_iff_cycAdj_of_card_two`.
-/

namespace CKLOT

open Finset
open scoped Classical

/-- A symmetric relation along which a Hamilton cycle `L` is a cyclic chain and in which every
vertex of `L` has exactly two neighbours is the adjacency of `L`. -/
theorem rel_iff_cycAdj_of_card_two {α : Type*} [Fintype α] {L : List α} {R : α → α → Prop}
    (hL : L.Nodup) (hlen : 3 ≤ L.length) (hR : ∀ a b, R a b → R b a) (hch : CycChain R L)
    (hdeg : ∀ v ∈ L, #(univ.filter (R v)) = 2) (hmem : ∀ u v, R u v → u ∈ L) (u v : α) :
    R u v ↔ CycAdj L u v := by
  refine ⟨fun h => ?_, fun h => hch.cycAdj_le hR h⟩
  have hu := hmem u v h
  have hsub : univ.filter (CycAdj L u) ⊆ univ.filter (R u) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact hch.cycAdj_le hR hx
  have heq : univ.filter (CycAdj L u) = univ.filter (R u) :=
    eq_of_subset_of_card_le hsub (by rw [hdeg u hu, card_filter_cycAdj hL hlen hu])
  have hv : v ∈ univ.filter (R u) := by simp [h]
  rw [← heq] at hv
  simpa using hv

end CKLOT
