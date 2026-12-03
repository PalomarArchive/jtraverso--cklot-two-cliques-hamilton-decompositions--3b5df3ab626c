/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CritPattern
public import CKLOTTwoCliques.TwoCliques.Critical

/-!
# The core of Lemma 3.3.3 (CKLOT): distributing the edges at the high-degree vertices

Setting (the graph `H₁` of the proof of Lemma 3.3.3, after the edges between `W*` and `V₀` have
been used up): a bipartite edge set `E' ∪ E_W` between `S = A ∪ A₀` and `T = B ∪ B₀`. The edges
`E'` avoid the (at most three) high-degree vertices `w i` and are already decomposed into `r`
matchings `col j` of near-equal sizes `≤ 2` (Proposition 1.4.5); the edges `E_W` join `w i` to
its neighbours `nb i`, which are cluster vertices of small degree.

* `exists_row_assignment`: the claim in the proof of Lemma 3.3.3 (Hall's theorem): the
  neighbours of one high-degree vertex can be distributed, `x_j` of them to the column `j`, avoiding
  the vertices already used in that column.
* `exists_crit_classes`: the edges are decomposed into `r` classes `j`, each a matching `Ms j` of
  exactly two pairs plus at most one cherry `Cs j` centred at some `w i`, vertex-disjoint from
  `Ms j`; exactly `Tt` classes have a cherry. (So every class is a Hamilton exceptional system
  candidate with exactly two `AB`-connections, i.e. `ℓ = 1`.)
-/

@[expose] public section

namespace CKLOT

namespace Crit

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertices of a set of pairs. -/
def pv (M : Finset (V × V)) : Finset V := M.image Prod.fst ∪ M.image Prod.snd

theorem mem_pv {M : Finset (V × V)} {x : V} : x ∈ pv M ↔ ∃ p ∈ M, x = p.1 ∨ x = p.2 := by
  simp only [pv, mem_union, mem_image]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨p, hp, Or.inl rfl⟩
    · exact ⟨p, hp, Or.inr rfl⟩
  · rintro ⟨p, hp, rfl | rfl⟩
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩

/-- The pair of the edge `w v`, oriented from `S` to its complement side. -/
def rowPair (S : Finset V) (w v : V) : V × V := if w ∈ S then (w, v) else (v, w)

/-- The two pairs of a cherry `(w, x, y)` (the path `x w y`). -/
def chPairs (S : Finset V) (C : Finset (V × V × V)) : Finset (V × V) :=
  C.biUnion fun ch => {rowPair S ch.1 ch.2.1, rowPair S ch.1 ch.2.2}

/-! ### One row: Hall's theorem -/

theorem card_lt_fin_two {n : ℕ} (h : n ≤ 2) :
    ∑ k : Fin 2, (if k.val < n then 1 else 0) = n := by
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;> simp

theorem card_copies {r : ℕ} (x : Fin r → ℕ) (hx : ∀ j, x j ≤ 2) :
    Fintype.card {z : Fin r × Fin 2 // z.2.val < x z.1} = ∑ j, x j := by
  rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => card_lt_fin_two (hx j)

/-- **The claim in the proof of Lemma 3.3.3.** Let `x_j ≤ 2` with `Σ x_j = |N|`, and let `U j` be
the vertices already used in column `j`. If every column meets `N` in at most four vertices and
every `v ∈ N` lies in at most `(|N| - 4)/2` of the sets `U j`, then the `x_j` copies of the
columns can be matched bijectively to `N`, each copy avoiding the used vertices of its column. -/
theorem exists_row_assignment {r : ℕ} (x : Fin r → ℕ) (hx : ∀ j, x j ≤ 2) (U : Fin r → Finset V)
    (N : Finset V) (hsum : ∑ j, x j = #N) (h1 : ∀ j, #(U j ∩ N) ≤ 4)
    (h2 : ∀ v ∈ N, 2 * #(univ.filter fun j => v ∈ U j) + 4 ≤ #N) (d : V) :
    ∃ g : Fin r → Fin 2 → V,
      (∀ j k, k.val < x j → g j k ∈ N ∧ g j k ∉ U j) ∧
      (∀ j k j' k', k.val < x j → k'.val < x j' → g j k = g j' k' → j = j' ∧ k = k') ∧
      (∀ v ∈ N, ∃ j k, k.val < x j ∧ g j k = v) := by
  classical
  set ι := {z : Fin r × Fin 2 // z.2.val < x z.1}
  set t : ι → Finset V := fun z => N \ U z.1.1 with ht
  have hcard : Fintype.card ι = #N := (card_copies x hx).trans hsum
  have hhall : ∀ s : Finset ι, #s ≤ #(s.biUnion t) := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    by_cases hs : #s + 4 ≤ #N
    · refine le_trans ?_ (card_le_card (subset_biUnion_of_mem t hz))
      have h := h1 z.1.1
      have : #(N \ U z.1.1) + #(U z.1.1 ∩ N) = #N := by
        rw [inter_comm]; exact card_sdiff_add_card_inter N (U z.1.1)
      simp only [ht]
      omega
    · have hsub : N ⊆ s.biUnion t := by
        intro v hv
        by_contra hnot
        have hall : s ⊆ univ.filter fun z : ι => v ∈ U z.1.1 := by
          intro y hy
          simp only [mem_filter, mem_univ, true_and]
          by_contra hy'
          exact hnot (mem_biUnion.mpr ⟨y, hy, by simp [ht, hv, hy']⟩)
        have hc : #(univ.filter fun z : ι => v ∈ U z.1.1) ≤
            2 * #(univ.filter fun j => v ∈ U j) := by
          have : (univ.filter fun z : ι => v ∈ U z.1.1).map
              (Function.Embedding.subtype _) ⊆
              (univ.filter fun j => v ∈ U j) ×ˢ (univ : Finset (Fin 2)) := by
            intro y hy
            simp only [mem_map, mem_filter, mem_univ, true_and,
              Function.Embedding.subtype_apply] at hy
            obtain ⟨y', hy', rfl⟩ := hy
            simp [hy']
          have := card_le_card this
          rw [card_map, card_product, card_univ, Fintype.card_fin] at this
          omega
        have := card_le_card hall
        have := h2 v hv
        omega
      have : #s ≤ #N := hcard ▸ card_le_univ s
      exact this.trans (card_le_card hsub)
  obtain ⟨f, hfinj, hfmem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  refine ⟨fun j k => if h : k.val < x j then f ⟨(j, k), h⟩ else d, ?_, ?_, ?_⟩
  · intro j k hk
    simp only [hk, dif_pos]
    have := hfmem ⟨(j, k), hk⟩
    simp only [ht, mem_sdiff] at this
    exact this
  · intro j k j' k' hk hk' h
    simp only [hk, hk', dif_pos] at h
    have := congrArg Subtype.val (hfinj h)
    simp only [Prod.mk.injEq] at this
    exact this
  · -- surjectivity by counting
    intro v hv
    have himg : univ.image f ⊆ N := by
      intro y hy
      obtain ⟨z, -, rfl⟩ := mem_image.mp hy
      exact (mem_sdiff.mp (hfmem z)).1
    have hc : #(univ.image f) = #N := by
      rw [card_image_of_injective _ hfinj, card_univ, hcard]
    have heq := eq_of_subset_of_card_le himg hc.ge
    rw [← heq] at hv
    obtain ⟨z, -, rfl⟩ := mem_image.mp hv
    exact ⟨z.1.1, z.1.2, z.2, by simp [z.2]⟩

/-! ### Bookkeeping for the rows -/

/-- The vertices given to column `j` by one row. -/
def rowSet {r : ℕ} (x : Fin r → ℕ) (g : Fin r → Fin 2 → V) (j : Fin r) : Finset V :=
  (univ.filter fun k : Fin 2 => k.val < x j).image (g j)

theorem mem_rowSet {r : ℕ} {x : Fin r → ℕ} {g : Fin r → Fin 2 → V} {j : Fin r} {v : V} :
    v ∈ rowSet x g j ↔ ∃ k : Fin 2, k.val < x j ∧ g j k = v := by
  simp [rowSet]

theorem card_rowSet_le {r : ℕ} (x : Fin r → ℕ) (hx : ∀ j, x j ≤ 2) (g : Fin r → Fin 2 → V)
    (j : Fin r) : #(rowSet x g j) ≤ x j := by
  refine card_image_le.trans ?_
  rw [card_filter]
  exact (card_lt_fin_two (hx j)).le

theorem card_rowSet {r : ℕ} (x : Fin r → ℕ) (hx : ∀ j, x j ≤ 2) (g : Fin r → Fin 2 → V)
    (hinj : ∀ j k j' k', k.val < x j → k'.val < x j' → g j k = g j' k' → j = j' ∧ k = k')
    (j : Fin r) : #(rowSet x g j) = x j := by
  rw [rowSet, card_image_of_injOn, card_filter]
  · exact card_lt_fin_two (hx j)
  · intro k hk k' hk' h
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hk hk'
    exact (hinj j k j k' hk hk' h).2

theorem card_filter_mem_rowSet_le {r : ℕ} (x : Fin r → ℕ) (g : Fin r → Fin 2 → V)
    (hinj : ∀ j k j' k', k.val < x j → k'.val < x j' → g j k = g j' k' → j = j' ∧ k = k')
    (v : V) : #(univ.filter fun j => v ∈ rowSet x g j) ≤ 1 := by
  rw [card_le_one]
  intro j hj j' hj'
  simp only [mem_filter, mem_univ, true_and, mem_rowSet] at hj hj'
  obtain ⟨k, hk, rfl⟩ := hj
  obtain ⟨k', hk', h⟩ := hj'
  exact (hinj j k j' k' hk hk' h.symm).1

/-- A vertex in at most `edgeDeg E' v` of the matchings. -/
theorem card_filter_mem_pv_le {r : ℕ} {E' : Finset (V × V)} (col : Fin r → Finset (V × V))
    (hsub : ∀ j, col j ⊆ E') (hdisj : ∀ j j', j ≠ j' → Disjoint (col j) (col j')) (v : V) :
    #(univ.filter fun j => v ∈ pv (col j)) ≤ edgeDeg E' v := by
  have hle : #(univ.filter fun j => v ∈ pv (col j)) ≤
      ∑ j, #((col j).filter fun p => p.1 = v ∨ p.2 = v) := by
    rw [card_eq_sum_ones, sum_filter]
    refine sum_le_sum fun j _ => ?_
    split_ifs with h
    · obtain ⟨p, hp, hpv⟩ := mem_pv.mp h
      exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hpv.elim (fun h => Or.inl h.symm)
        fun h => Or.inr h.symm⟩⟩
    · exact Nat.zero_le _
  refine hle.trans ?_
  rw [← card_biUnion]
  · exact card_le_card fun p hp => by
      obtain ⟨j, -, hp⟩ := mem_biUnion.mp hp
      exact mem_filter.mpr ⟨hsub j (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  · intro j _ j' _ hjj'
    exact disjoint_filter_filter (hdisj j j' hjj')

/-- The `T`-side vertices of a set of `S × T` pairs. -/
theorem card_pv_inter_le {S T : Finset V} (hST : Disjoint S T) (M : Finset (V × V))
    (hM : ∀ p ∈ M, p.1 ∈ S ∧ p.2 ∈ T) (N : Finset V) (hN : N ⊆ S ∨ N ⊆ T) :
    #(pv M ∩ N) ≤ #M := by
  rcases hN with hN | hN
  · refine (card_le_card fun v hv => ?_).trans (card_image_le (f := Prod.fst))
    obtain ⟨hv1, hv2⟩ := mem_inter.mp hv
    obtain ⟨p, hp, rfl | rfl⟩ := mem_pv.mp hv1
    · exact mem_image_of_mem _ hp
    · exact absurd (hN hv2) (disjoint_right.mp hST (hM p hp).2)
  · refine (card_le_card fun v hv => ?_).trans (card_image_le (f := Prod.snd))
    obtain ⟨hv1, hv2⟩ := mem_inter.mp hv
    obtain ⟨p, hp, rfl | rfl⟩ := mem_pv.mp hv1
    · exact absurd (hN hv2) (disjoint_left.mp hST (hM p hp).1)
    · exact mem_image_of_mem _ hp

end Crit

end CKLOT
