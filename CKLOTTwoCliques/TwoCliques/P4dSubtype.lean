/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Scheme

@[expose] public section

/-!
# Theorem 1.3.3, Step 4: a side as a subtype

Corollary 2.9.5 works with digraphs on the subtypes `↥A`, `↥B`. Here:

* `subG G S`: the graph `G` restricted to `↥S`;
* `liftF S C`: the vertices of `C` as a `Finset ↥S`; `card_liftF` (`C ⊆ S`);
* `card_filter_liftF`: neighbours in `liftF S C` of `v : ↥S` in `subG G S` = `neighboursIn G C v`;
* `card_region_le`: in a union of disjoint cells of size `mF` in each of which `v` misses at most
  `eF` vertices, `v` misses at most `#Q · eF` vertices (the degree hypothesis of `exists_side_rows`).
-/

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G` restricted to the subtype `↥S`. -/
def subG (G : SimpleGraph V) (S : Finset V) : SimpleGraph S where
  Adj u v := G.Adj u v
  symm := ⟨fun _u _v h => h.symm⟩
  loopless := ⟨fun _u h => G.irrefl h⟩

/-- The vertices of `C` as a finset of the subtype `↥S`. -/
def liftF (S C : Finset V) : Finset S := univ.filter fun x => (x : V) ∈ C

omit [Fintype V] in
theorem mem_liftF {S C : Finset V} {x : S} : x ∈ liftF S C ↔ (x : V) ∈ C := by
  simp [liftF]

theorem map_liftF {S C : Finset V} (h : C ⊆ S) :
    (liftF S C).map (Function.Embedding.subtype (· ∈ S)) = C := by
  ext y
  simp only [mem_map, mem_liftF, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hy; exact ⟨⟨y, h hy⟩, hy, rfl⟩

theorem card_liftF {S C : Finset V} (h : C ⊆ S) : #(liftF S C) = #C := by
  rw [← card_map (Function.Embedding.subtype (· ∈ S)), map_liftF h]

theorem card_filter_liftF (G : SimpleGraph V) [DecidableRel G.Adj] {S C : Finset V} (h : C ⊆ S)
    (v : S) : #((liftF S C).filter ((subG G S).Adj v)) = neighboursIn G C v := by
  unfold neighboursIn
  rw [← card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext y
  simp only [mem_map, mem_filter, mem_liftF, Function.Embedding.subtype_apply,
    SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨x, ⟨hx, hadj⟩, rfl⟩; exact ⟨hadj, hx⟩
  · rintro ⟨hadj, hy⟩; exact ⟨⟨y, h hy⟩, ⟨hy, hadj⟩, rfl⟩

theorem p4d_neighboursIn_eq_card_filter {α : Type*} [Fintype α] [DecidableEq α] (Gs : SimpleGraph α)
    [DecidableRel Gs.Adj] (T : Finset α) (v : α) :
    neighboursIn Gs T v = #(T.filter (Gs.Adj v)) := by
  unfold neighboursIn
  congr 1
  ext y
  simp only [mem_filter, SimpleGraph.mem_neighborFinset]
  tauto

/-- **Missing neighbours in a union of cells.** -/
theorem card_region_le {α κ : Type*} [DecidableEq α] [DecidableEq κ] (R : α → α → Prop)
    [DecidableRel R] (Q : Finset κ) (Cell : κ → Finset α) {mF eF : ℕ}
    (hdis : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Disjoint (Cell x) (Cell y))
    (hsize : ∀ x ∈ Q, #(Cell x) = mF) (v : α)
    (hmiss : ∀ x ∈ Q, mF ≤ #((Cell x).filter (R v)) + eF) :
    #(Q.biUnion Cell) ≤ #((Q.biUnion Cell).filter (R v)) + #Q * eF := by
  rw [card_biUnion hdis, filter_biUnion,
    card_biUnion (fun x hx y hy hxy => disjoint_filter_filter (hdis x hx y hy hxy))]
  calc ∑ x ∈ Q, #(Cell x) ≤ ∑ x ∈ Q, (#((Cell x).filter (R v)) + eF) :=
        sum_le_sum fun x hx => by rw [hsize x hx]; exact hmiss x hx
    _ = ∑ x ∈ Q, #((Cell x).filter (R v)) + #Q * eF := by
        rw [sum_add_distrib, sum_const, smul_eq_mul]

end CKLOT
