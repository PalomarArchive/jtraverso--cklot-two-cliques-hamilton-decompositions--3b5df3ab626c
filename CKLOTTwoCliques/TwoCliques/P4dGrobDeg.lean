/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dWitness
public import CKLOTTwoCliques.TwoCliques.EllExact
public import CKLOTTwoCliques.TwoCliques.Lemma261Aux

@[expose] public section

/-!
# Theorem 1.3.3, Step 4: the degree of `G^rob ∪ ⋃ J_rob` (gap G4e)

`grob_side_degree`: if `G^rob` has the `∀ H` property of Corollary 2.9.5 (in the exact form of
`corollary_2_9_5_mixed_exact` / `exists_grob`) and is **sparse** (`5 (deg_{G^rob} v + 1) ≤ |A|`,
resp. `|B|`), then at every side vertex `v`
`deg_{G^rob}(v) + deg_{⋃J}(v) = 2·#labels − 2r`.
Proof: a `2r`-regular witness `H` on each side in the complement of `G^rob`
(`exists_regular_side_witness`), then every label's cycle(s) give `v` exactly two neighbours
(`card_filter_cycAdj`; for matching systems only the cycle on `v`'s side contains `v`).

The sparseness of `G^rob` is **not** exported by `corollary_2_9_5_mixed_exact` (memoir
Corollary 2.9.5 (i), (ii)(a): `CA(r)` is `2(r₁+r₂)`-regular, `PCA(r)` is `10 r₁`-regular); see
`P4D_PLAN.md` §8, session 4.
-/

namespace CKLOT

open Finset
open scoped Classical

universe u

/-- Counting the neighbours of `v` over an exact decomposition with two neighbours per piece. -/
theorem p4d_card_of_two_per_piece {ι V : Type*} [Fintype ι] [Fintype V] (E : ι → V → V → Prop)
    (H R : V → V → Prop) (v : V) (hN : ∀ c, #(univ.filter (E c v)) = 2)
    (hdisj : ∀ c c' u, c ≠ c' → E c v u → ¬ E c' v u)
    (hunion : ∀ u, (H v u ∨ R v u) ↔ ∃ c, E c v u) (hHR : ∀ u, H v u → ¬ R v u) :
    #(univ.filter (R v)) + #(univ.filter (H v)) = 2 * Fintype.card ι := by
  have hpd : ((univ : Finset ι) : Set ι).PairwiseDisjoint fun c => univ.filter (E c v) := by
    intro c _ c' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [mem_filter, mem_univ, true_and] at hu hu'
    exact hdisj c c' u hne hu hu'
  have hU : univ.filter (R v) ∪ univ.filter (H v) = univ.biUnion fun c => univ.filter (E c v) := by
    ext u
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_biUnion]
    rw [← hunion]
    tauto
  have hdis : Disjoint (univ.filter (R v)) (univ.filter (H v)) := by
    rw [Finset.disjoint_left]
    intro u hR hH
    simp only [mem_filter, mem_univ, true_and] at hR hH
    exact hHR u hH hR
  rw [← card_union_of_disjoint hdis, hU, card_biUnion hpd]
  simp [hN, mul_comm]

theorem p4d_three_le_length {V : Type*} [DecidableEq V] {L : List V} {S : Finset V}
    (hS : 3 ≤ #S) (hsub : ∀ v ∈ S, v ∈ L) : 3 ≤ L.length := by
  have h1 : S ⊆ L.toFinset := fun v hv => List.mem_toFinset.mpr (hsub v hv)
  have h2 := card_le_card h1
  have h3 := List.toFinset_card_le L
  omega

/-- The complement of a sparse graph on a side is dense on that side. -/
theorem p4d_dense_compl {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V)
    (F : V → V → Prop) (hF : ∀ v ∈ A, 5 * (#(univ.filter (F v)) + 1) ≤ #A) (x : A) :
    (4/5 : ℝ) * #A ≤ #(univ.filter fun y : A => (x : V) ≠ y ∧ ¬ F x y) := by
  have hsub : (univ.filter fun y : A => ¬ ((x : V) ≠ y ∧ ¬ F x y)) ⊆
      insert x (univ.filter fun y : A => F x y) := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and, not_and, not_not] at hy
    rw [mem_insert, mem_filter]
    by_cases h : (x : V) = y
    · left; exact Subtype.ext h.symm
    · right; exact ⟨mem_univ _, hy h⟩
  have hc1 : #(univ.filter fun y : A => F x y) ≤ #(univ.filter (F x)) := by
    rw [← card_map (Function.Embedding.subtype (· ∈ A))]
    apply card_le_card
    intro z hz
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype] at hz ⊢
    obtain ⟨y, hy, rfl⟩ := hz
    exact hy
  have hc2 := card_le_card hsub
  have hc3 := card_insert_le x (univ.filter fun y : A => F x y)
  have hsplit : #(univ.filter fun y : A => (x : V) ≠ y ∧ ¬ F x y) +
      #(univ.filter fun y : A => ¬ ((x : V) ≠ y ∧ ¬ F x y)) = #(univ : Finset A) :=
    card_filter_add_card_filter_not _
  rw [card_univ, Fintype.card_coe] at hsplit
  have h5 := hF x x.2
  have key : 4 * #A ≤ 5 * #(univ.filter fun y : A => (x : V) ≠ y ∧ ¬ F x y) := by omega
  have key' : (4 : ℝ) * #A ≤ 5 * (#(univ.filter fun y : A => (x : V) ≠ y ∧ ¬ F x y) : ℝ) := by
    exact_mod_cast key
  linarith

set_option maxHeartbeats 1000000 in
/-- **The degree of `G^rob ∪ ⋃J` at the side vertices.** -/
theorem grob_side_degree :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] {ι : Type} [Fintype ι]
      (G₁ Rg Grob : SimpleGraph V) (A A₀ B B₀ : Finset V) (Jsys : ι → ExcSys V) (r : ℕ),
      N ≤ #A → N ≤ #B → 40 * r ≤ #A → 40 * r ≤ #B → 3 ≤ #A → 3 ≤ #B →
      Disjoint A B → Disjoint A (A₀ ∪ B₀) → Disjoint B (A₀ ∪ B₀) →
      (∀ u v, Rg.Adj u v → ¬ (u ∈ A ∧ v ∈ A) ∧ ¬ (u ∈ B ∧ v ∈ B)) →
      (∀ c, ∀ p ∈ (Jsys c).paths, Link Rg.Adj p.src p.inner p.tgt) →
      (∀ c, (Jsys c).ℓ = 1 ∨ (Jsys c).ℓ = 0) →
      (∀ u v, Grob.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) →
      (∀ v ∈ A, 5 * (#(univ.filter (Grob.Adj v)) + 1) ≤ #A) →
      (∀ v ∈ B, 5 * (#(univ.filter (Grob.Adj v)) + 1) ≤ #B) →
      (∀ H : SimpleGraph V, (∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) →
          (∀ u v, H.Adj u v → ¬ Grob.Adj u v) →
          (∀ v ∈ A ∪ B, #((univ : Finset V).filter (H.Adj v)) = 2*r) →
          ∃ (Tc TA TB : ι → List V) (E : ι → V → V → Prop),
            (∀ c, (Jsys c).ℓ = 1 → (Tc c).Nodup ∧ (∀ v, v ∈ Tc c ↔ v ∈ A ∪ B ∪ (A₀ ∪ B₀)) ∧
              CycChain (E c) (Tc c)) ∧
            (∀ c, (Jsys c).ℓ = 0 →
              (TA c).Nodup ∧ (∀ v, v ∈ TA c ↔ v ∈ A ∪ A₀) ∧ CycChain (E c) (TA c) ∧
              (TB c).Nodup ∧ (∀ v, v ∈ TB c ↔ v ∈ B ∪ B₀) ∧ CycChain (E c) (TB c)) ∧
            (∀ c u v, E c u v → E c v u) ∧
            (∀ c c' u v, c ≠ c' → E c u v → ¬ E c' u v) ∧
            (∀ c u v, E c u v → H.Adj u v ∨ Grob.Adj u v ∨
              (G₁.Adj u v ∧ s(u,v) ∈ (Jsys c).edges)) ∧
            (∀ u v, H.Adj u v ∨ Grob.Adj u v → ∃ c, E c u v) ∧
            (∀ c u v, G₁.Adj u v → s(u,v) ∈ (Jsys c).edges → E c u v) ∧
            (∀ c, (Jsys c).ℓ = 1 → ∀ u v, E c u v ↔ CycAdj (Tc c) u v) ∧
            (∀ c, (Jsys c).ℓ = 0 → ∀ u v, E c u v ↔ CycAdj (TA c) u v ∨ CycAdj (TB c) u v)) →
      ∀ v ∈ A ∪ B, #(univ.filter (Grob.Adj v)) +
        #(univ.filter fun u => G₁.Adj v u ∧ ∃ c, s(v,u) ∈ (Jsys c).edges) + 2 * r =
          2 * Fintype.card ι := by
  obtain ⟨N, hW⟩ := exists_regular_side_witness.{u}
  refine ⟨N, ?_⟩
  intro V _ _ ι _ G₁ Rg Grob A A₀ B B₀ Jsys r hNA hNB hrA hrB hA3 hB3 hAB hA0 hB0 hRg hlink hℓ
    hGside hspA hspB hH
  -- the witnesses
  obtain ⟨FA, hFAdef⟩ : ∃ FA : SimpleGraph V, FA = SimpleGraph.fromRel fun x y => ¬ Grob.Adj x y :=
    ⟨_, rfl⟩
  have hFA : ∀ (x : V) (y : V), x ≠ y → ¬ Grob.Adj x y → FA.Adj x y := by
    intro x y hxy h
    rw [hFAdef]; exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hxy, Or.inl h⟩
  have hFA' : ∀ x y, FA.Adj x y → ¬ Grob.Adj x y := by
    intro x y h
    rw [hFAdef] at h
    obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp h
    · exact h
    · exact fun h' => h h'.symm
  have hdense : ∀ (S : Finset V), (∀ v ∈ S, 5 * (#(univ.filter (Grob.Adj v)) + 1) ≤ #S) →
      ∀ x : S, (4/5 : ℝ) * #S ≤ #(univ.filter fun y : S => FA.Adj x y) := by
    intro S hS x
    refine (p4d_dense_compl S Grob.Adj hS x).trans ?_
    exact_mod_cast card_le_card fun y hy => by
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact hFA _ _ (fun h => hy.1 (Subtype.ext h)) hy.2
  obtain ⟨HA, hHA, hHAdeg⟩ := hW A FA hNA (hdense A hspA) r hrA
  obtain ⟨HB, hHB, hHBdeg⟩ := hW B FA hNB (hdense B hspB) r hrB
  obtain ⟨H, hHdef⟩ : ∃ H : SimpleGraph V, H = HA ⊔ HB := ⟨_, rfl⟩
  have hHside : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) := by
    intro u v h
    rw [hHdef] at h
    rcases h with h | h
    · exact Or.inl ⟨(hHA u v h).2.1, (hHA u v h).2.2⟩
    · exact Or.inr ⟨(hHB u v h).2.1, (hHB u v h).2.2⟩
  have hHG : ∀ u v, H.Adj u v → ¬ Grob.Adj u v := by
    intro u v h
    rw [hHdef] at h
    rcases h with h | h
    · exact hFA' _ _ (hHA u v h).1
    · exact hFA' _ _ (hHB u v h).1
  have hHdeg : ∀ v ∈ A ∪ B, #((univ : Finset V).filter (H.Adj v)) = 2*r := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · rw [← hHAdeg v hv]
      congr 1
      ext u
      simp only [mem_filter, mem_univ, true_and, hHdef, SimpleGraph.sup_adj]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd (hHB v u h).2.1 (disjoint_left.mp hAB hv)
      · exact Or.inl
    · rw [← hHBdeg v hv]
      congr 1
      ext u
      simp only [mem_filter, mem_univ, true_and, hHdef, SimpleGraph.sup_adj]
      constructor
      · rintro (h | h)
        · exact absurd (hHA v u h).2.1 (disjoint_left.mp hAB.symm hv)
        · exact h
      · exact Or.inr
  obtain ⟨Tc, TA, TB, E, hTc, hTAB, -, hEdisj, hEsub, hEcov, hEJ, hEx1, hEx0⟩ :=
    hH H hHside hHG hHdeg
  -- edges of the systems are never inside a side
  have hJside : ∀ c u v, s(u,v) ∈ (Jsys c).edges → ¬ (u ∈ A ∧ v ∈ A) ∧ ¬ (u ∈ B ∧ v ∈ B) := by
    intro c u v he
    obtain ⟨x, y, hxy, hs⟩ := exists_adj_of_mem_edges (hlink c) he
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hRg _ _ hxy
    · obtain ⟨h1, h2⟩ := hRg _ _ hxy
      exact ⟨fun h => h1 ⟨h.2, h.1⟩, fun h => h2 ⟨h.2, h.1⟩⟩
  intro v hv
  -- two neighbours per label
  have hN2 : ∀ c, #(univ.filter (E c v)) = 2 := by
    intro c
    rcases hℓ c with h1 | h0
    · obtain ⟨hnd, hmem, -⟩ := hTc c h1
      have hvT : v ∈ Tc c := (hmem v).mpr (mem_union_left _ hv)
      have hlen : 3 ≤ (Tc c).length :=
        p4d_three_le_length hA3 fun x hx => (hmem x).mpr (mem_union_left _ (mem_union_left _ hx))
      rw [show univ.filter (E c v) = univ.filter (CycAdj (Tc c) v) by
        ext u; simp [hEx1 c h1]]
      exact card_filter_cycAdj hnd hlen hvT
    · obtain ⟨hndA, hmemA, -, hndB, hmemB, -⟩ := hTAB c h0
      rcases mem_union.mp hv with hvA | hvB
      · have hvT : v ∈ TA c := (hmemA v).mpr (mem_union_left _ hvA)
        have hvT' : v ∉ TB c := by
          rw [hmemB v, mem_union]
          rintro (h | h)
          · exact disjoint_left.mp hAB hvA h
          · exact disjoint_left.mp hA0 hvA (mem_union_right _ h)
        have hlen : 3 ≤ (TA c).length :=
          p4d_three_le_length hA3 fun x hx => (hmemA x).mpr (mem_union_left _ hx)
        rw [show univ.filter (E c v) = univ.filter (CycAdj (TA c) v) by
          ext u
          simp only [mem_filter, mem_univ, true_and, hEx0 c h0]
          exact ⟨fun h => h.resolve_right fun h' => hvT' (cycAdj_mem_left h'), Or.inl⟩]
        exact card_filter_cycAdj hndA hlen hvT
      · have hvT : v ∈ TB c := (hmemB v).mpr (mem_union_left _ hvB)
        have hvT' : v ∉ TA c := by
          rw [hmemA v, mem_union]
          rintro (h | h)
          · exact disjoint_left.mp hAB h hvB
          · exact disjoint_left.mp hB0 hvB (mem_union_left _ h)
        have hlen : 3 ≤ (TB c).length :=
          p4d_three_le_length hB3 fun x hx => (hmemB x).mpr (mem_union_left _ hx)
        rw [show univ.filter (E c v) = univ.filter (CycAdj (TB c) v) by
          ext u
          simp only [mem_filter, mem_univ, true_and, hEx0 c h0]
          exact ⟨fun h => h.resolve_left fun h' => hvT' (cycAdj_mem_left h'), Or.inr⟩]
        exact card_filter_cycAdj hndB hlen hvT
  -- the count
  obtain ⟨R, hRdef⟩ : ∃ R : V → V → Prop,
      R = fun x y => Grob.Adj x y ∨ (G₁.Adj x y ∧ ∃ c, s(x,y) ∈ (Jsys c).edges) := ⟨_, rfl⟩
  have hcount := p4d_card_of_two_per_piece E H.Adj R v hN2 (fun c c' u hne => hEdisj c c' v u hne)
    (fun u => by
      simp only [hRdef]
      constructor
      · rintro (h | h | ⟨hG, c, hc⟩)
        · exact hEcov v u (Or.inl h)
        · exact hEcov v u (Or.inr h)
        · exact ⟨c, hEJ c v u hG hc⟩
      · rintro ⟨c, hc⟩
        rcases hEsub c v u hc with h | h | ⟨hG, he⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨hG, c, he⟩))
    (fun u hHu => by
      simp only [hRdef]
      rintro (h | ⟨-, c, hc⟩)
      · exact hHG v u hHu h
      · obtain ⟨h1, h2⟩ := hJside c v u hc
        rcases hHside v u hHu with h | h
        · exact h1 h
        · exact h2 h)
  have hRsplit : #(univ.filter (R v)) = #(univ.filter (Grob.Adj v)) +
      #(univ.filter fun u => G₁.Adj v u ∧ ∃ c, s(v,u) ∈ (Jsys c).edges) := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext u
      simp [hRdef]
    · rw [Finset.disjoint_left]
      intro u hu hu'
      simp only [mem_filter, mem_univ, true_and] at hu hu'
      obtain ⟨-, c, hc⟩ := hu'
      obtain ⟨h1, h2⟩ := hJside c v u hc
      rcases hGside v u hu with h | h
      · exact h1 h
      · exact h2 h
  rw [hRsplit, hHdeg v hv] at hcount
  exact hcount

end CKLOT
