/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CritSpecial

/-!
# Lemma 3.3.3 (CKLOT) with one high-degree vertex

The case `W* = W₀ = {w₁}` of Lemma 3.3.3 (strengthened to two connections per candidate). The
decomposition into matchings of near-equal sizes (Proposition 1.4.5, Vizing's theorem) is taken
as the hypothesis `EquitableMatchings S T` (it is `exists_equitable_matchCol` with `r` colours).

* `pairs_at`: the pairs at a vertex `w`;
* `crit_classes_one`: the decomposition of `E` into `N` classes, the first `P` of which are
  special (two pairs, one at `w₁`, no cherry).
-/

@[expose] public section

namespace CKLOT

namespace Crit

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Decompositions into near-equal matchings (Proposition 1.4.5 for bipartite pair sets with
`Δ < r` and at most `2r` pairs). -/
def EquitableMatchings (S T : Finset V) : Prop :=
  ∀ (E' : Finset (V × V)) (r : ℕ), (∀ p ∈ E', p.1 ∈ S ∧ p.2 ∈ T) →
    (∀ v, edgeDeg E' v + 1 ≤ r) → #E' ≤ 2 * r →
    ∃ col : Fin r → Finset (V × V), (∀ j, col j ⊆ E') ∧
      (∀ j j', j ≠ j' → Disjoint (col j) (col j')) ∧ (∀ p ∈ E', ∃ j, p ∈ col j) ∧
      (∀ j, ∀ p ∈ col j, ∀ p' ∈ col j, p ≠ p' → p.1 ≠ p'.1 ∧ p.2 ≠ p'.2) ∧
      (∀ j, #(col j) ≤ 2) ∧ (∀ j j', #(col j) ≤ #(col j') + 1)

/-- The other ends of the pairs at `w`. -/
def nbrsOf (E : Finset (V × V)) (w : V) : Finset V :=
  (E.filter fun p => p.1 = w ∨ p.2 = w).image fun p => if p.1 = w then p.2 else p.1

theorem mem_nbrsOf {S T : Finset V} (hST : Disjoint S T) {E : Finset (V × V)}
    (hE : ∀ p ∈ E, p.1 ∈ S ∧ p.2 ∈ T) {w v : V} :
    v ∈ nbrsOf E w ↔ rowPair S w v ∈ E ∧ (w ∈ S ∨ w ∈ T) := by
  simp only [nbrsOf, mem_image, mem_filter]
  constructor
  · rintro ⟨p, ⟨hp, hpw⟩, hv⟩
    have hs := hE p hp
    by_cases h1 : p.1 = w
    · rw [if_pos h1] at hv
      have hwS : w ∈ S := h1 ▸ hs.1
      refine ⟨?_, Or.inl hwS⟩
      have : rowPair S w v = p := by
        unfold rowPair
        rw [if_pos hwS, ← h1, ← hv]
      rw [this]
      exact hp
    · rw [if_neg h1] at hv
      have h2 : p.2 = w := hpw.resolve_left h1
      have hwT : w ∈ T := h2 ▸ hs.2
      have hwS : w ∉ S := fun h => disjoint_left.mp hST h hwT
      refine ⟨?_, Or.inr hwT⟩
      have : rowPair S w v = p := by
        unfold rowPair
        rw [if_neg hwS, ← h2, ← hv]
      rw [this]
      exact hp
  · rintro ⟨hp, hw⟩
    refine ⟨rowPair S w v, ⟨hp, ?_⟩, ?_⟩
    · unfold rowPair
      split_ifs <;> simp
    · have hs := hE _ hp
      unfold rowPair at hs ⊢
      by_cases hwS : w ∈ S
      · simp [hwS]
      · simp only [hwS, if_false] at hs ⊢
        have hvw : v ≠ w := fun h => disjoint_left.mp hST hs.1 (h ▸ hs.2)
        simp [hvw]

theorem card_nbrsOf {S T : Finset V} (hST : Disjoint S T) {E : Finset (V × V)}
    (hE : ∀ p ∈ E, p.1 ∈ S ∧ p.2 ∈ T) (w : V) : #(nbrsOf E w) = edgeDeg E w := by
  unfold nbrsOf edgeDeg
  refine card_image_of_injOn fun p hp p' hp' he => ?_
  simp only [coe_filter, Set.mem_setOf_eq] at hp hp'
  have hs := hE p hp.1
  have hs' := hE p' hp'.1
  have key : ∀ q ∈ E, (q.1 = w ∨ q.2 = w) → (w ∈ S → q.1 = w) ∧ (w ∉ S → q.2 = w) := by
    intro q hq hqw
    have hq' := hE q hq
    constructor
    · intro hwS
      rcases hqw with h | h
      · exact h
      · exact absurd (h ▸ hq'.2 : w ∈ T) (disjoint_left.mp hST hwS)
    · intro hwS
      rcases hqw with h | h
      · exact absurd (h ▸ hq'.1 : w ∈ S) hwS
      · exact h
  try simp only at he
  by_cases hwS : w ∈ S
  · have h1 := (key p hp.1 hp.2).1 hwS
    have h2 := (key p' hp'.1 hp'.2).1 hwS
    simp only [h1, h2, if_true] at he
    exact Prod.ext (h1.trans h2.symm) he
  · have h1 := (key p hp.1 hp.2).2 hwS
    have h2 := (key p' hp'.1 hp'.2).2 hwS
    have n1 : p.1 ≠ w := fun e => hwS (e ▸ hs.1)
    have n2 : p'.1 ≠ w := fun e => hwS (e ▸ hs'.1)
    simp only [n1, n2, if_false] at he
    exact Prod.ext he (h1.trans h2.symm)

/-- A class: a matching `M` of two `S × T` pairs and at most one cherry centred in `V₀` with ends
in `Acl`, vertex-disjoint from `M` (the data of a Hamilton exceptional system candidate with
exactly two `AB`-connections). -/
structure IsClass (S T Acl : Finset V) (M : Finset (V × V)) (C : Finset (V × V × V)) : Prop where
  card_M : #M = 2
  sides : ∀ p ∈ M, p.1 ∈ S ∧ p.2 ∈ T
  matching : ∀ p ∈ M, ∀ p' ∈ M, p ≠ p' → p.1 ≠ p'.1 ∧ p.2 ≠ p'.2
  card_C : #C ≤ 1
  cherry : ∀ ch ∈ C,
    ((ch.1 ∈ S ∧ ch.2.1 ∈ T ∧ ch.2.2 ∈ T) ∨ (ch.1 ∈ T ∧ ch.2.1 ∈ S ∧ ch.2.2 ∈ S)) ∧
      ch.1 ∉ Acl ∧ ch.2.1 ∈ Acl ∧ ch.2.2 ∈ Acl ∧ ch.2.1 ≠ ch.2.2 ∧
      ∀ p ∈ M, ∀ y ∈ ({ch.1, ch.2.1, ch.2.2} : Finset V), y ≠ p.1 ∧ y ≠ p.2

/-- The core classes satisfy `IsClass`. -/
theorem AsmHyp.isClass {r : ℕ} {S T Acl : Finset V} {E' : Finset (V × V)}
    {col : Fin r → Finset (V × V)} {w : Fin 3 → V} {nb : Fin 3 → Finset V}
    {x : Fin 3 → Fin r → ℕ} {G : Fin 3 → Fin r → Fin 2 → V}
    (h : AsmHyp S T Acl E' col w nb x G) (j : Fin r) :
    IsClass S T Acl (Ms S col w x G j)
      (cherries w x G j) := by
  refine ⟨h.card_Ms j, h.Ms_sides j, h.Ms_match j, h.card_cherries j, fun ch hch => ?_⟩
  obtain ⟨h1, h2, h3, h4, ⟨i, hi⟩, h5⟩ := h.cherry_props j ch hch
  exact ⟨h1, hi ▸ h.wcl i, h2, h3, h4, h5⟩

end Crit

end CKLOT
