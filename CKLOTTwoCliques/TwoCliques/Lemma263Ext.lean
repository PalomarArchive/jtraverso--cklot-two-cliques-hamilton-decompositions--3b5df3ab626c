/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Lemma263Cyc
public import CKLOTTwoCliques.TwoCliques.Lemma261
public import CKLOTTwoCliques.TwoCliques.Theorem139

/-!
# Lemma 2.6.3: the two forms of Lemma 2.6.2 and auxiliary facts

* `HESExtAt263`, `l263_hes_at`: Lemma 2.6.2 for Hamilton exceptional systems with `ℓ = 1`
  (`exists_extend_hes`) at a fixed partition whose sides are large enough.
* `MESExtension263`: the statement of Lemma 2.6.2 for matching exceptional systems (every system
  is extended to a Hamilton cycle on `A₀ ∪ A` and one on `B₀ ∪ B`); `MESExtAt263` is its form at a
  fixed partition and number of systems, trivial for no systems (`l263_mes_at_zero`).
* `l263_side_deg`: the degrees inside `A` and inside `B` in a framework ((FR3), (FR4)).
* `l263_cycAdj_of_inner`: a Hamilton cycle whose edges at a vertex `u ∈ V₀` are edges of an
  exceptional cover `J` contains both edges of `J` at `u`.
* `l263_mes_edge`: the edges of a matching exceptional system lie inside `A₀ ∪ A` or `B₀ ∪ B`.
* `l263_cross_edges`: a Hamilton cycle whose `A'B'`-edges are among the two `A'B'`-edges of `J`
  contains both of them (a Hamilton cycle crosses the cut at least twice).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

universe u

/-- Lemma 2.6.2 for Hamilton exceptional systems with `ℓ = 1` at a fixed partition
(output format of `exists_extend_hes`). -/
def HESExtAt263 {V : Type*} [Fintype V] [DecidableEq V] (A A₀ B B₀ : Finset V) : Prop :=
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (Nq : ℕ) (J : ℕ → ExcSys V),
    (∀ v ∈ A, (4/5 : ℝ) * #A ≤ #(A.filter (G.Adj v ·))) →
    (∀ v ∈ B, (4/5 : ℝ) * #B ≤ #(B.filter (G.Adj v ·))) →
    40 * Nq ≤ #A → 40 * Nq ≤ #B →
    (∀ s < Nq, IsExcCover A A₀ B B₀ (J s) ∧ (J s).ℓ = 1) →
    (∀ s < Nq, (((J s).ℓ + (J s).na : ℕ) : ℝ) ≤ (1/1000 : ℝ)^4 * #A ∧
      (((J s).ℓ + (J s).nb : ℕ) : ℝ) ≤ (1/1000 : ℝ)^4 * #B) →
    (∀ s < Nq, ∀ q ∈ (J s).paths, Link G.Adj q.src q.inner q.tgt) →
    (∀ s < Nq, ∀ t < Nq, ∀ e ∈ (J s).edges, e ∈ (J t).edges → s = t) →
    ∃ T : ℕ → List V, ∃ E : ℕ → V → V → Prop,
      (∀ s < Nq, (T s).Nodup ∧ (∀ v, v ∈ T s) ∧ CycChain (E s) (T s)) ∧
      (∀ s < Nq, ∀ u v, E s u v → G.Adj u v) ∧ (∀ s u v, E s u v → E s v u) ∧
      (∀ s < Nq, ∀ t < Nq, ∀ u v, s ≠ t → E s u v → ¬ E t u v) ∧
      (∀ s u v, E s u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨ s(u, v) ∈ (J s).edges)

theorem l263_hes_at : ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (A A₀ B B₀ : Finset V),
    N ≤ #A → N ≤ #B → Disjoint A B → Disjoint A (A₀ ∪ B₀) → Disjoint B (A₀ ∪ B₀) →
    (∀ v, v ∈ A ∪ B ∪ (A₀ ∪ B₀)) → HESExtAt263 A A₀ B B₀ := by
  obtain ⟨N, hN⟩ := exists_extend_hes.{u}
  refine ⟨N, fun A A₀ B B₀ h1 h2 h3 h4 h5 h6 => ?_⟩
  unfold HESExtAt263
  intro G _ Nq J
  exact hN G A A₀ B B₀ Nq J h1 h2 h3 h4 h5 h6

/-- **Lemma 2.6.2 for matching exceptional systems** (statement, in the format of
`exists_extend_hes`): every one of a small family of edge-disjoint matching exceptional systems is
extended to a Hamilton cycle `TA s` on `A ∪ A₀` and a Hamilton cycle `TB s` on `B ∪ B₀` (both
along the symmetric relation `E s`); the relations `E s` are pairwise disjoint edges of `G`, stay
inside `A ∪ A₀` or `B ∪ B₀`, every edge of `E s` lies inside `A`, inside `B` or in `J s`, and
`E s` contains the edges of `J s` (property (i) of the memoir). -/
def MESExtension263 : Prop :=
  ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A A₀ B B₀ : Finset V) (Nq : ℕ) (J : ℕ → ExcSys V),
    N ≤ #A → N ≤ #B → Disjoint A B → Disjoint A (A₀ ∪ B₀) → Disjoint B (A₀ ∪ B₀) →
    Disjoint A₀ B₀ →
    (∀ v ∈ A, (4/5 : ℝ) * #A ≤ #(A.filter (G.Adj v ·))) →
    (∀ v ∈ B, (4/5 : ℝ) * #B ≤ #(B.filter (G.Adj v ·))) →
    40 * Nq ≤ #A → 40 * Nq ≤ #B →
    (∀ s < Nq, IsMES A A₀ B B₀ (J s)) →
    (∀ s < Nq, (((J s).ℓ + (J s).na : ℕ) : ℝ) ≤ (1/1000 : ℝ)^4 * #A ∧
      (((J s).ℓ + (J s).nb : ℕ) : ℝ) ≤ (1/1000 : ℝ)^4 * #B) →
    (∀ s < Nq, ∀ q ∈ (J s).paths, Link G.Adj q.src q.inner q.tgt) →
    (∀ s < Nq, ∀ t < Nq, ∀ e ∈ (J s).edges, e ∈ (J t).edges → s = t) →
    ∃ TA TB : ℕ → List V, ∃ E : ℕ → V → V → Prop,
      (∀ s < Nq, (TA s).Nodup ∧ (∀ v, v ∈ TA s ↔ v ∈ A ∪ A₀) ∧ CycChain (E s) (TA s)) ∧
      (∀ s < Nq, (TB s).Nodup ∧ (∀ v, v ∈ TB s ↔ v ∈ B ∪ B₀) ∧ CycChain (E s) (TB s)) ∧
      (∀ s < Nq, ∀ u v, E s u v → G.Adj u v) ∧ (∀ s u v, E s u v → E s v u) ∧
      (∀ s < Nq, ∀ t < Nq, ∀ u v, s ≠ t → E s u v → ¬ E t u v) ∧
      (∀ s < Nq, ∀ u v, E s u v →
        (u ∈ A ∪ A₀ ∧ v ∈ A ∪ A₀) ∨ (u ∈ B ∪ B₀ ∧ v ∈ B ∪ B₀)) ∧
      (∀ s u v, E s u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨ s(u, v) ∈ (J s).edges) ∧
      (∀ s u v, G.Adj u v → s(u, v) ∈ (J s).edges → E s u v)

/-- Lemma 2.6.2 for matching exceptional systems at a fixed partition and a fixed number `Nq` of
systems (only the conclusions used by Lemma 2.6.3). -/
def MESExtAt263 {V : Type*} [Fintype V] [DecidableEq V] (A A₀ B B₀ : Finset V) (Nq : ℕ) : Prop :=
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℕ → ExcSys V),
    (∀ v ∈ A, (4/5 : ℝ) * #A ≤ #(A.filter (G.Adj v ·))) →
    (∀ v ∈ B, (4/5 : ℝ) * #B ≤ #(B.filter (G.Adj v ·))) →
    40 * Nq ≤ #A → 40 * Nq ≤ #B →
    (∀ s < Nq, IsMES A A₀ B B₀ (J s)) →
    (∀ s < Nq, (((J s).ℓ + (J s).na : ℕ) : ℝ) ≤ (1/1000 : ℝ)^4 * #A ∧
      (((J s).ℓ + (J s).nb : ℕ) : ℝ) ≤ (1/1000 : ℝ)^4 * #B) →
    (∀ s < Nq, ∀ q ∈ (J s).paths, Link G.Adj q.src q.inner q.tgt) →
    (∀ s < Nq, ∀ t < Nq, ∀ e ∈ (J s).edges, e ∈ (J t).edges → s = t) →
    ∃ TA TB : ℕ → List V, ∃ E : ℕ → V → V → Prop,
      (∀ s < Nq, (TA s).Nodup ∧ (∀ v, v ∈ TA s ↔ v ∈ A₀ ∪ A) ∧ CycChain (E s) (TA s) ∧
        (TB s).Nodup ∧ (∀ v, v ∈ TB s ↔ v ∈ B₀ ∪ B) ∧ CycChain (E s) (TB s)) ∧
      (∀ s < Nq, ∀ u v, E s u v → G.Adj u v) ∧ (∀ s u v, E s u v → E s v u) ∧
      (∀ s < Nq, ∀ t < Nq, ∀ u v, s ≠ t → E s u v → ¬ E t u v) ∧
      (∀ s u v, E s u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨ s(u, v) ∈ (J s).edges)

theorem l263_mes_at (hM : MESExtension263.{u}) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (A A₀ B B₀ : Finset V) (Nq : ℕ),
      N ≤ #A → N ≤ #B → Disjoint A B → Disjoint A (A₀ ∪ B₀) → Disjoint B (A₀ ∪ B₀) →
      Disjoint A₀ B₀ → MESExtAt263 A A₀ B B₀ Nq := by
  obtain ⟨N, hN⟩ := hM
  refine ⟨N, fun A A₀ B B₀ Nq h1 h2 h3 h4 h5 h6 => ?_⟩
  unfold MESExtAt263
  intro G _ J h7 h8 h9 h10 h11 h12 h13 h14
  obtain ⟨TA, TB, E, hA, hB, hG, hs, hd, -, hi, -⟩ :=
    hN G A A₀ B B₀ Nq J h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  refine ⟨TA, TB, E, fun s hs' => ⟨(hA s hs').1, fun v => ?_, (hA s hs').2.2, (hB s hs').1,
    fun v => ?_, (hB s hs').2.2⟩, hG, hs, hd, hi⟩
  · rw [(hA s hs').2.1, union_comm]
  · rw [(hB s hs').2.1, union_comm]

theorem l263_mes_at_zero {V : Type*} [Fintype V] [DecidableEq V] (A A₀ B B₀ : Finset V) :
    MESExtAt263 A A₀ B B₀ 0 := by
  unfold MESExtAt263
  intro _ _ _ _ _ _ _ _ _ _ _
  exact
  ⟨fun _ => [], fun _ => [], fun _ _ _ => False, fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => h.elim,
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => h.elim⟩

section Aux

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem l263_card_filter_le (P Q : V → Prop) [DecidablePred P] [DecidablePred Q] (A X : Finset V)
    (h : ∀ w ∈ A, P w → Q w ∨ w ∈ X) : #(A.filter P) ≤ #(A.filter Q) + #X := by
  calc #(A.filter P) ≤ #(A.filter Q ∪ X) := card_le_card fun w hw => by
        rw [mem_filter] at hw
        rcases h w hw.1 hw.2 with h' | h'
        · exact mem_union_left _ (mem_filter.mpr ⟨hw.1, h'⟩)
        · exact mem_union_right _ h'
    _ ≤ _ := card_union_le _ _

/-- Degrees inside the sides of a framework of a `D`-regular graph. -/
theorem l263_side_deg (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
    (hreg : ∀ v, G.degree v = D) {ε₀ : ℝ} {K : ℕ} {A A₀ B B₀ : Finset V}
    (hF : IsFramework G ε₀ K A A₀ B B₀) :
    (∀ v ∈ A, (D : ℝ) < #(A.filter (G.Adj v ·)) + #A₀ + ε₀ * Fintype.card V) ∧
    (∀ v ∈ B, (D : ℝ) < #(B.filter (G.Adj v ·)) + #B₀ + ε₀ * Fintype.card V) := by
  have hc : (B₀ ∪ B)ᶜ = A₀ ∪ A := by rw [← hF.compl_eq, compl_compl]
  have key : ∀ (S S₀ : Finset V) (v : V), neighboursIn G (S₀ ∪ S) v ≤
      #S₀ + #(S.filter (G.Adj v ·)) := by
    intro S S₀ v
    rw [neighboursIn_eq_card_filter, filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_filter_le _ _) _)
  constructor
  · intro v hv
    have h1 := degree_eq_add G (B₀ ∪ B) v
    rw [hreg v, hc] at h1
    have h2 := hF.few_A v hv
    have h3 := key A A₀ v
    have h1' : (D : ℝ) = neighboursIn G (B₀ ∪ B) v + neighboursIn G (A₀ ∪ A) v := by
      exact_mod_cast h1
    have h3' : (neighboursIn G (A₀ ∪ A) v : ℝ) ≤ #A₀ + #(A.filter (G.Adj v ·)) := by
      exact_mod_cast h3
    linarith
  · intro v hv
    have h1 := degree_eq_add G (A₀ ∪ A) v
    rw [hreg v, hF.compl_eq] at h1
    have h2 := hF.few_B v hv
    have h3 := key B B₀ v
    have h1' : (D : ℝ) = neighboursIn G (A₀ ∪ A) v + neighboursIn G (B₀ ∪ B) v := by
      exact_mod_cast h1
    have h3' : (neighboursIn G (B₀ ∪ B) v : ℝ) ≤ #B₀ + #(B.filter (G.Adj v ·)) := by
      exact_mod_cast h3
    linarith

/-- Paths of an exceptional system along `R` follow every relation containing the `R`-edges of
the system. -/
theorem l263_link_mono {J : ExcSys V} {R R' : V → V → Prop} {q : JPath V} (hq : q ∈ J.paths)
    (h : Link R q.src q.inner q.tgt) (hR : ∀ u v, R u v → s(u, v) ∈ J.edges → R' u v) :
    Link R' q.src q.inner q.tgt :=
  (isChain_and_mem_pathEdges h).imp fun u v huv =>
    hR u v huv.1 (ExcSys.mem_edges.mpr ⟨q, hq, huv.2⟩)

/-- A Hamilton cycle whose edges at `u ∈ V₀` are edges of the exceptional cover `J` contains both
edges of `J` at `u`. -/
theorem l263_cycAdj_of_inner {A A₀ B B₀ : Finset V} {J : ExcSys V}
    (hJ : IsExcCover A A₀ B B₀ J) (hA0 : Disjoint A (A₀ ∪ B₀)) (hB0 : Disjoint B (A₀ ∪ B₀))
    {L : List V} (hL : L.Nodup) (hlen : 3 ≤ L.length) {u : V}
    (hu0 : u ∈ A₀ ∪ B₀) (huL : u ∈ L)
    (hR' : ∀ w, CycAdj L u w → (u ∈ A ∧ w ∈ A) ∨ (u ∈ B ∧ w ∈ B) ∨ s(u, w) ∈ J.edges) {v : V}
    (hv : s(u, v) ∈ J.edges) : CycAdj L u v := by
  have hR : ∀ w, CycAdj L u w → s(u, w) ∈ J.edges := by
    intro w hw
    rcases hR' w hw with h | h | h
    · exact absurd hu0 (disjoint_left.mp hA0 h.1)
    · exact absurd hu0 (disjoint_left.mp hB0 h.1)
    · exact h
  obtain ⟨a, b, hab, ha, hb⟩ := exists_two_cycAdj hL hlen huL
  have h2 := card_nbrs_inner hJ hu0
  have hsub : ({a, b} : Finset V) ⊆ univ.filter fun w => s(u, w) ∈ J.edges := by
    intro w hw
    rw [mem_insert, mem_singleton] at hw
    rw [mem_filter]
    rcases hw with rfl | rfl
    · exact ⟨mem_univ _, hR _ ha⟩
    · exact ⟨mem_univ _, hR _ hb⟩
  have heq := eq_of_subset_of_card_le hsub (by rw [h2, card_pair hab])
  have hvm : v ∈ univ.filter fun w => s(u, w) ∈ J.edges := mem_filter.mpr ⟨mem_univ _, hv⟩
  rw [← heq, mem_insert, mem_singleton] at hvm
  rcases hvm with rfl | rfl
  · exact ha
  · exact hb

/-- The edges of a matching exceptional system lie inside `A₀ ∪ A` or inside `B₀ ∪ B`. -/
theorem l263_mes_edge {A A₀ B B₀ : Finset V} {J : ExcSys V} (hJ : IsMES A A₀ B B₀ J) {u v : V}
    (he : s(u, v) ∈ J.edges) :
    (u ∈ A₀ ∪ A ∧ v ∈ A₀ ∪ A) ∨ (u ∈ B₀ ∪ B ∧ v ∈ B₀ ∪ B) := by
  obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp he
  have hu := mem_of_mem_pathEdges he u (Sym2.mem_mk_left u v)
  have hv := mem_of_mem_pathEdges he v (Sym2.mem_mk_right u v)
  simp only [ExcSys.paths, List.mem_append, List.mem_ofFn] at hq
  rcases hq with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
  · exact absurd j.isLt (by simp [hJ.no_ab])
  · exact absurd j.isLt (by simp [hJ.no_ab])
  · left
    have key : ∀ x ∈ (J.aa k).toList, x ∈ A₀ ∪ A := by
      intro x hx
      simp only [JPath.toList, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact mem_union_right _ (hJ.aa_src k)
      · exact mem_union_left _ (hJ.aa_inner_mem k x hx)
      · exact mem_union_right _ (hJ.aa_tgt k)
    exact ⟨key u hu, key v hv⟩
  · right
    have key : ∀ x ∈ (J.bb k).toList, x ∈ B₀ ∪ B := by
      intro x hx
      simp only [JPath.toList, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact mem_union_right _ (hJ.bb_src k)
      · exact mem_union_left _ (hJ.bb_inner_mem k x hx)
      · exact mem_union_right _ (hJ.bb_tgt k)
    exact ⟨key u hu, key v hv⟩

/-- A Hamilton cycle whose `A'B'`-edges are edges of `J`, where `J` has exactly two
`A'B'`-edges, contains both of them. -/
theorem l263_cross_edges (G : SimpleGraph V) [DecidableRel G.Adj] {A A₀ B B₀ : Finset V}
    {J : ExcSys V} (hAB' : Disjoint (A₀ ∪ A) (B₀ ∪ B)) (hcov : ∀ v, v ∈ A₀ ∪ A ∨ v ∈ B₀ ∪ B)
    {L : List V} (hL : L.Nodup) (hlen : 3 ≤ L.length) (hall : ∀ v, v ∈ L)
    {a b : V} (ha : a ∈ A₀ ∪ A) (hb : b ∈ B₀ ∪ B)
    (hE : ∀ u v, CycAdj L u v →
      G.Adj u v ∧ ((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨ s(u, v) ∈ J.edges))
    (h2 : #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => s(p.1, p.2) ∈ J.edges) = 2)
    {p : V × V} (hp : p ∈ pairs G (A₀ ∪ A) (B₀ ∪ B)) (hpJ : s(p.1, p.2) ∈ J.edges) :
    CycAdj L p.1 p.2 := by
  have hbA : b ∉ A₀ ∪ A := fun h => disjoint_left.mp hAB' h hb
  obtain ⟨x, y, x', y', hx, hy, hx', hy', hxy, hxy', hne⟩ :=
    l263_exists_two_cross hL hlen (· ∈ A₀ ∪ A) (hall a) (hall b) ha hbA
  have key : ∀ x y, x ∈ A₀ ∪ A → y ∉ A₀ ∪ A → CycAdj L x y →
      (x, y) ∈ (pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => s(p.1, p.2) ∈ J.edges := by
    intro x y hx hy h
    have hyB : y ∈ B₀ ∪ B := (hcov y).resolve_left hy
    have hxB : x ∉ B₀ ∪ B := fun h' => disjoint_left.mp hAB' hx h'
    obtain ⟨hG, hcase⟩ := hE x y h
    have hJ' : s(x, y) ∈ J.edges := by
      rcases hcase with h' | h' | h'
      · exact absurd (mem_union_right _ h'.2) hy
      · exact absurd (mem_union_right _ h'.1) hxB
      · exact h'
    simp only [pairs, mem_filter, mem_univ, true_and]
    exact ⟨⟨hx, hyB, hG⟩, hJ'⟩
  have h1 := key x y hx hy hxy
  have h1' := key x' y' hx' hy' hxy'
  have hne' : (x, y) ≠ (x', y') := by
    intro h
    rw [Prod.mk.injEq] at h
    rcases hne with h' | h'
    · exact h' h.1
    · exact h' h.2
  have hsub : ({(x, y), (x', y')} : Finset (V × V)) ⊆
      (pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => s(p.1, p.2) ∈ J.edges := by
    intro q hq
    rw [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact h1
    · exact h1'
  have heq := eq_of_subset_of_card_le hsub (by rw [h2, card_pair hne'])
  have hpm : p ∈ (pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => s(p.1, p.2) ∈ J.edges :=
    mem_filter.mpr ⟨hp, hpJ⟩
  rw [← heq, mem_insert, mem_singleton] at hpm
  rcases hpm with rfl | rfl
  · exact hxy
  · exact hxy'

end Aux

end CKLOT
