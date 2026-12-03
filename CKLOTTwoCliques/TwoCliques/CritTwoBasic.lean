/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CritCombine

/-!
# Pairs at a vertex (CKLOT, Lemma 3.3.3, two high-degree vertices: preliminaries)

* `rowPair_eq_cases`, `rowPair_swap`, `rowPair_at`, `rowPair_other`;
* `exists_nbr_of_at`: a pair at `w` is `rowPair S w v` for a neighbour `v`;
* `card_pairs_at_le`: if all pairs of `X ⊆ E` contain a vertex of `W` (`|W| ≤ 1`) and their
  other ends lie in `Y`, then `|X| ≤ |Y|`.
-/

@[expose] public section

namespace CKLOT

namespace Crit

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem rowPair_eq_cases {S : Finset V} {a b a' b' : V}
    (h : rowPair S a b = rowPair S a' b') : (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  unfold rowPair at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> tauto

theorem rowPair_swap {S : Finset V} {a b : V} (h : a ∈ S ↔ b ∉ S) :
    rowPair S a b = rowPair S b a := by
  unfold rowPair
  by_cases ha : a ∈ S
  · have hb : b ∉ S := h.mp ha
    simp [ha, hb]
  · have hb : b ∈ S := by by_contra hb; exact ha (h.mpr hb)
    simp [ha, hb]

theorem rowPair_at (S : Finset V) (w v : V) : (rowPair S w v).1 = w ∨ (rowPair S w v).2 = w := by
  unfold rowPair; split_ifs <;> simp

theorem rowPair_other (S : Finset V) (w v : V) :
    (rowPair S w v).1 = v ∨ (rowPair S w v).2 = v := by
  unfold rowPair; split_ifs <;> simp

theorem rowPair_left_inj {S : Finset V} {w a b : V} (h : rowPair S w a = rowPair S w b) :
    a = b := by
  unfold rowPair at h; split_ifs at h <;> simp_all

theorem exists_nbr_of_at {S T : Finset V} (hST : Disjoint S T) {E : Finset (V × V)}
    (hE : ∀ p ∈ E, p.1 ∈ S ∧ p.2 ∈ T) {p : V × V} (hp : p ∈ E) {w : V}
    (hw : p.1 = w ∨ p.2 = w) : ∃ v ∈ nbrsOf E w, p = rowPair S w v := by
  have hs := hE p hp
  have hw' : w ∈ S ∨ w ∈ T := hw.elim (fun h => Or.inl (h ▸ hs.1)) fun h => Or.inr (h ▸ hs.2)
  rcases hw with h | h
  · have hp' : p = rowPair S w p.2 := by
      simp only [rowPair, ← h, hs.1, if_true]
    exact ⟨p.2, (mem_nbrsOf hST hE).mpr ⟨hp' ▸ hp, hw'⟩, hp'⟩
  · have hn : p.2 ∉ S := fun h' => disjoint_left.mp hST h' hs.2
    have hp' : p = rowPair S w p.1 := by
      simp only [rowPair, ← h, hn, if_false]
    exact ⟨p.1, (mem_nbrsOf hST hE).mpr ⟨hp' ▸ hp, hw'⟩, hp'⟩

/-- Pairs through a common vertex of a set `W` with `|W| ≤ 1` are determined by their other
ends. -/
theorem card_pairs_at_le {S T : Finset V} (hST : Disjoint S T) {X : Finset (V × V)}
    {W Y : Finset V} (hW : #W ≤ 1) (hXS : ∀ p ∈ X, p.1 ∈ S ∧ p.2 ∈ T)
    (hX : ∀ p ∈ X, (p.1 ∈ W ∧ p.2 ∈ Y) ∨ (p.2 ∈ W ∧ p.1 ∈ Y)) : #X ≤ #Y := by
  classical
  have hWeq : ∀ a ∈ W, ∀ b ∈ W, a = b := fun a ha b hb => card_le_one.mp hW a ha b hb
  have hboth : ∀ p ∈ X, ¬ (p.1 ∈ W ∧ p.2 ∈ W) := by
    rintro p hp ⟨h1, h2⟩
    have := hWeq _ h1 _ h2
    exact disjoint_left.mp hST (hXS p hp).1 (by rw [this]; exact (hXS p hp).2)
  refine card_le_card_of_injOn (fun p => if p.1 ∈ W then p.2 else p.1) (fun p hp => ?_) ?_
  · by_cases h1 : p.1 ∈ W
    · simp only [h1, if_true]
      rcases hX p hp with h | h
      · exact h.2
      · exact absurd ⟨h1, h.1⟩ (hboth p hp)
    · simp only [h1, if_false]
      rcases hX p hp with h | h
      · exact absurd h.1 h1
      · exact h.2
  · intro p hp q hq he
    simp only [coe_filter, mem_coe] at hp hq
    try simp only at he
    by_cases h1 : p.1 ∈ W <;> by_cases h1' : q.1 ∈ W
    · simp only [h1, h1', if_true] at he
      exact Prod.ext (hWeq _ h1 _ h1') he
    · simp only [h1, h1', if_true, if_false] at he
      have hq2 : q.2 ∈ W := ((hX q hq).resolve_left fun h => h1' h.1).1
      have := hWeq _ h1 _ hq2
      exact (disjoint_left.mp hST (hXS p hp).1 (by rw [this]; exact (hXS q hq).2)).elim
    · simp only [h1, h1', if_true, if_false] at he
      have hp2 : p.2 ∈ W := ((hX p hp).resolve_left fun h => h1 h.1).1
      have := hWeq _ h1' _ hp2
      exact (disjoint_left.mp hST (hXS q hq).1 (by rw [this]; exact (hXS p hp).2)).elim
    · simp only [h1, h1', if_false] at he
      have hp2 : p.2 ∈ W := ((hX p hp).resolve_left fun h => h1 h.1).1
      have hq2 : q.2 ∈ W := ((hX q hq).resolve_left fun h => h1' h.1).1
      exact Prod.ext he (hWeq _ hp2 _ hq2)

end Crit

end CKLOT
