/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dFullSys
public import CKLOTTwoCliques.TwoCliques.Lemma261Aux
public import CKLOTTwoCliques.TwoCliques.Lemma261Basic

@[expose] public section

/-!
# Theorem 1.3.3, Step 6: the hypotheses of the second application

The second application of Lemmas 2.7.3–2.7.5 (memoir p. 63–64) uses
`G₀' = G₀ ⊔ G^rob ⊔ ⋃ J_rob` (`G₀` from Lemma 2.6.3, `G^rob` the reserve of Corollary 2.9.5,
`J_rob` the `P` systems of the piece labels) in place of `G₀`. Here, for any family of exceptional
covers `Jsys c` (edge-disjoint, paths in `G* = crossGraph (G \ G₀) A B`, each with exactly two or
no `A'B'`-edges) and any `G^rob ≤ G \ G₀` with edges only inside `A` or inside `B`:

* `second_inputs`: `G₀' ≤ G`; on `V₀` the degree grows by exactly `2P` (memoir (1) after (2.10.8));
  `e_{G₀'}(A', B') ≤ e_{G₀}(A', B') + 2P` ((2)); the parity of the remaining `A'B'`-edges is kept;
  the remaining `A'B'`-degree of every `w` drops by the `A'B'`-degree of the systems at `w`
  ((4), with (b2)).
* `p4d_twoCross_disjoint`: the two `A'B'`-edges of a Hamilton exceptional system with
  `e_J(A', B') = 2` are disjoint (one on each `AB`-path), so `G*[A', B'] - J_rob` is a union of
  matchings of size two in the case `e(A', B') < D` (memoir (5)); `second_input_v` proves
  Lemma 2.7.5 (v) for the second application from the first full decomposition.
-/

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph of the edges of a family of systems that are edges of `H`. -/
def sysGraph {ι : Type*} (H : SimpleGraph V) (Jsys : ι → ExcSys V) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ ∃ c, s(u, v) ∈ (Jsys c).edges
  symm := ⟨fun _u _v h => ⟨h.1.symm, h.2.imp fun _c hc => by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _u h => H.irrefl h.1⟩

omit [Fintype V] [DecidableEq V] in
@[simp] theorem sysGraph_adj {ι : Type*} (H : SimpleGraph V) (Jsys : ι → ExcSys V) (u v : V) :
    (sysGraph H Jsys).Adj u v ↔ H.Adj u v ∧ ∃ c, s(u, v) ∈ (Jsys c).edges := Iff.rfl

/-- Splitting a finset along pairwise exclusive predicates. -/
theorem p4d_card_split {ι α : Type*} [Fintype ι] [DecidableEq α] (Z : Finset α)
    (P : ι → α → Prop) [∀ c, DecidablePred (P c)] [DecidablePred fun x => ∃ c, P c x]
    (hex : ∀ c c' x, x ∈ Z → P c x → P c' x → c = c') :
    #Z = #(Z.filter fun x => ¬ ∃ c, P c x) + ∑ c, #(Z.filter (P c)) := by
  have hU : Z.filter (fun x => ∃ c, P c x) = univ.biUnion fun c => Z.filter (P c) := by
    ext x; simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨hx, c, hc⟩; exact ⟨c, hx, hc⟩
    · rintro ⟨c, hx, hc⟩; exact ⟨hx, c, hc⟩
  have hpd : ((univ : Finset ι) : Set ι).PairwiseDisjoint fun c => Z.filter (P c) := by
    intro c _ c' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [mem_filter] at hx hx'
    exact hne (hex c c' x hx.1 hx.2 hx'.2)
  rw [← card_biUnion hpd, ← hU, add_comm]
  exact (card_filter_add_card_filter_not _).symm

/-- An edge of a system whose paths follow a symmetric `R` is an `R`-edge in both orders. -/
theorem p4d_adj_of_mem_edges {R : SimpleGraph V} {J : ExcSys V}
    (hl : ∀ q ∈ J.paths, Link R.Adj q.src q.inner q.tgt) {a b : V} (he : s(a, b) ∈ J.edges) :
    R.Adj a b := by
  obtain ⟨x, y, hxy, hs⟩ := exists_adj_of_mem_edges hl he
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hxy
  · exact hxy.symm

/-- The `A'B'`-pairs of `G*` used by a system with exactly two `A'B'`-edges `p, q`. -/
theorem p4d_crossPairs_two {G G₀ : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G₀.Adj]
    {A A₀ B B₀ : Finset V} {J : ExcSys V}
    (hlink : ∀ q ∈ J.paths, Link (crossGraph (G \ G₀) A B).Adj q.src q.inner q.tgt)
    {p q : V × V} (hp1 : p.1 ∈ A₀ ∪ A) (hp2 : p.2 ∈ B₀ ∪ B) (hq1 : q.1 ∈ A₀ ∪ A)
    (hq2 : q.2 ∈ B₀ ∪ B) (hpe : s(p.1, p.2) ∈ J.edges) (hqe : s(q.1, q.2) ∈ J.edges)
    (hall : ∀ a ∈ A₀ ∪ A, ∀ b ∈ B₀ ∪ B, s(a, b) ∈ J.edges → (a, b) = p ∨ (a, b) = q) :
    ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun x => ¬ G₀.Adj x.1 x.2).filter
      (fun x => s(x.1, x.2) ∈ J.edges) = {p, q} := by
  ext x
  simp only [mem_filter, mem_insert, mem_singleton, mem_pairs_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2, -⟩, -⟩, he⟩
    rcases hall x.1 h1 x.2 h2 he with h | h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · have := p4d_adj_of_mem_edges hlink hpe
      exact ⟨⟨⟨hp1, hp2, this.1.1⟩, this.1.2⟩, hpe⟩
    · have := p4d_adj_of_mem_edges hlink hqe
      exact ⟨⟨⟨hq1, hq2, this.1.1⟩, this.1.2⟩, hqe⟩

/-- A system without `A'B'`-edges uses no `A'B'`-pair. -/
theorem p4d_crossPairs_none {G G₀ : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G₀.Adj]
    {A A₀ B B₀ : Finset V} {J : ExcSys V} (hno : J.HasNoCross (A₀ ∪ A) (B₀ ∪ B)) :
    ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun x => ¬ G₀.Adj x.1 x.2).filter
      (fun x => s(x.1, x.2) ∈ J.edges) = ∅ := by
  rw [filter_eq_empty_iff]
  intro x hx he
  simp only [mem_filter, mem_pairs_iff] at hx
  exact hno x.1 hx.1.1 x.2 hx.1.2.1 he

/-- The `A'B'`-pairs of `G` outside `G₀' = G₀ ⊔ G^rob ⊔ ⋃ J`: those outside `G₀` not used by
the systems. -/
theorem p4d_remaining_eq {ι : Type*} {G G₀ Grob G₀' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G₀.Adj] [DecidableRel G₀'.Adj]
    {A A₀ B B₀ : Finset V} (Jsys : ι → ExcSys V) (hST : Disjoint (A₀ ∪ A) (B₀ ∪ B))
    (hGside : ∀ u v, Grob.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
    (hG₀' : ∀ u v, G₀'.Adj u v ↔
      G₀.Adj u v ∨ Grob.Adj u v ∨ ((G \ G₀).Adj u v ∧ ∃ c, s(u, v) ∈ (Jsys c).edges))
    (hlink : ∀ c, ∀ q ∈ (Jsys c).paths, Link (crossGraph (G \ G₀) A B).Adj q.src q.inner q.tgt)
    [DecidablePred fun q : V × V => ∃ c, s(q.1, q.2) ∈ (Jsys c).edges] :
    (pairs G (A₀ ∪ A) (B₀ ∪ B)).filter (fun q => ¬ G₀'.Adj q.1 q.2) =
      ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀.Adj q.1 q.2).filter
        fun q => ¬ ∃ c, s(q.1, q.2) ∈ (Jsys c).edges := by
  have hK1 : ∀ c a b, s(a, b) ∈ (Jsys c).edges → (crossGraph (G \ G₀) A B).Adj a b :=
    fun c a b he => p4d_adj_of_mem_edges (hlink c) he
  ext q
  simp only [mem_filter]
  constructor
  · rintro ⟨hq, h⟩
    refine ⟨⟨hq, fun h' => h ((hG₀' _ _).mpr (Or.inl h'))⟩, fun ⟨c, hc⟩ => h ?_⟩
    exact (hG₀' _ _).mpr (Or.inr (Or.inr ⟨(hK1 c _ _ hc).1, c, hc⟩))
  · rintro ⟨⟨hq, h0⟩, hc⟩
    refine ⟨hq, fun h => ?_⟩
    rcases (hG₀' _ _).mp h with h | h | ⟨-, c, hc'⟩
    · exact h0 h
    · rw [mem_pairs_iff] at hq
      rcases hGside _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact disjoint_left.mp hST (mem_union_right _ h2) hq.2.1
      · exact disjoint_left.mp hST hq.1 (mem_union_right _ h1)
    · exact hc ⟨c, hc'⟩

set_option maxHeartbeats 1000000 in
/-- **The hypotheses of the second application** (see the module docstring). -/
theorem second_inputs {ι : Type*} [Fintype ι] {G G₀ Grob G₀' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G₀.Adj] [DecidableRel G₀'.Adj]
    {A A₀ B B₀ : Finset V} (Jsys : ι → ExcSys V)
    (hST : Disjoint (A₀ ∪ A) (B₀ ∪ B)) (hA0 : Disjoint A (A₀ ∪ B₀))
    (hB0 : Disjoint B (A₀ ∪ B₀)) (hG₀ : G₀ ≤ G) (hGrob : Grob ≤ G \ G₀)
    (hGside : ∀ u v, Grob.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
    (hG₀' : ∀ u v, G₀'.Adj u v ↔
      G₀.Adj u v ∨ Grob.Adj u v ∨ ((G \ G₀).Adj u v ∧ ∃ c, s(u, v) ∈ (Jsys c).edges))
    (hJ : ∀ c, IsExcCover A A₀ B B₀ (Jsys c))
    (hlink : ∀ c, ∀ q ∈ (Jsys c).paths, Link (crossGraph (G \ G₀) A B).Adj q.src q.inner q.tgt)
    (hdisj : ∀ c c', ∀ x ∈ (Jsys c).edges, x ∈ (Jsys c').edges → c = c')
    (hcr : ∀ c, (Jsys c).HasTwoCross (A₀ ∪ A) (B₀ ∪ B) ∨
      (Jsys c).HasNoCross (A₀ ∪ A) (B₀ ∪ B)) :
    G₀' ≤ G ∧
    (∀ v ∈ A₀ ∪ B₀,
      #(univ.filter (G₀'.Adj v)) = #(univ.filter (G₀.Adj v)) + 2 * Fintype.card ι) ∧
    #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => G₀'.Adj q.1 q.2) ≤
      #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => G₀.Adj q.1 q.2) + 2 * Fintype.card ι ∧
    (Even #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀.Adj q.1 q.2) →
      Even #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀'.Adj q.1 q.2)) ∧
    (∀ w, edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀'.Adj q.1 q.2) w +
      ∑ c, edgeDeg ((pairs (crossGraph (G \ G₀) A B) (A₀ ∪ A) (B₀ ∪ B)).filter
        fun q => s(q.1, q.2) ∈ (Jsys c).edges) w =
      edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀.Adj q.1 q.2) w) := by
  classical
  set S := A₀ ∪ A with hS
  set T := B₀ ∪ B with hT
  set X₀ := (pairs G S T).filter fun q => ¬ G₀.Adj q.1 q.2 with hX₀
  have hX₀' : pairs (crossGraph (G \ G₀) A B) S T = X₀ := pairs_crossGraph_sdiff G G₀ hST
  -- system edges are edges of `G*`
  have hK1 : ∀ c a b, s(a, b) ∈ (Jsys c).edges → (crossGraph (G \ G₀) A B).Adj a b :=
    fun c a b he => p4d_adj_of_mem_edges (hlink c) he
  have hGrobX : ∀ q ∈ pairs G S T, ¬ Grob.Adj q.1 q.2 := by
    intro q hq h
    rw [mem_pairs_iff] at hq
    rcases hGside _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact disjoint_left.mp hST (mem_union_right _ h2) hq.2.1
    · exact disjoint_left.mp hST hq.1 (mem_union_right _ h1)
  -- the remaining cross pairs
  have hX' : (pairs G S T).filter (fun q => ¬ G₀'.Adj q.1 q.2) =
      X₀.filter fun q => ¬ ∃ c, s(q.1, q.2) ∈ (Jsys c).edges :=
    p4d_remaining_eq Jsys hST hGside hG₀' hlink
  have hex : ∀ c c' (q : V × V), q ∈ X₀ → s(q.1, q.2) ∈ (Jsys c).edges →
      s(q.1, q.2) ∈ (Jsys c').edges → c = c' :=
    fun c c' q _ h h' => hdisj c c' _ h h'
  -- the cross pairs of one system
  have hY : ∀ c, #(X₀.filter fun q => s(q.1, q.2) ∈ (Jsys c).edges) = 0 ∨
      #(X₀.filter fun q => s(q.1, q.2) ∈ (Jsys c).edges) = 2 := by
    intro c
    rcases hcr c with ⟨p, q, hpq, hp1, hp2, hq1, hq2, hpe, hqe, hall⟩ | hno
    · right
      rw [hX₀, p4d_crossPairs_two (hlink c) hp1 hp2 hq1 hq2 hpe hqe hall, card_pair hpq]
    · left
      rw [hX₀, p4d_crossPairs_none hno, card_empty]
  have hYle : ∀ c, #(X₀.filter fun q => s(q.1, q.2) ∈ (Jsys c).edges) ≤ 2 := by
    intro c; rcases hY c with h | h <;> omega
  refine ⟨fun u v h => ?_, fun v hv => ?_, ?_, fun hev => ?_, fun w => ?_⟩
  · rcases (hG₀' u v).mp h with h | h | h
    · exact hG₀ h
    · exact (hGrob h).1
    · exact h.1.1
  · -- degrees on `V₀`
    have hvA : v ∉ A := fun h => disjoint_left.mp hA0 h hv
    have hvB : v ∉ B := fun h => disjoint_left.mp hB0 h hv
    have hsplit : univ.filter (G₀'.Adj v) = univ.filter (G₀.Adj v) ∪
        univ.biUnion fun c => univ.filter fun u => s(v, u) ∈ (Jsys c).edges := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_biUnion]
      rw [hG₀']
      constructor
      · rintro (h | h | ⟨-, c, hc⟩)
        · exact Or.inl h
        · rcases hGside _ _ h with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact absurd h1 hvA
          · exact absurd h1 hvB
        · exact Or.inr ⟨c, hc⟩
      · rintro (h | ⟨c, hc⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨(hK1 c _ _ hc).1, c, hc⟩)
    have hdis : Disjoint (univ.filter (G₀.Adj v))
        (univ.biUnion fun c => univ.filter fun u => s(v, u) ∈ (Jsys c).edges) := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hu hu'
      obtain ⟨c, hc⟩ := hu'
      exact (hK1 c _ _ hc).1.2 hu
    have hpd : ((univ : Finset ι) : Set ι).PairwiseDisjoint
        fun c => univ.filter fun u => s(v, u) ∈ (Jsys c).edges := by
      intro c _ c' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu hu'
      simp only [mem_filter, mem_univ, true_and] at hu hu'
      exact hne (hdisj c c' _ hu hu')
    rw [hsplit, card_union_of_disjoint hdis, card_biUnion hpd]
    have h2 : ∀ c, #(univ.filter fun u => s(v, u) ∈ (Jsys c).edges) = 2 := by
      intro c
      have := card_nbrs_inner (hJ c) hv
      convert this using 2
    simp [h2, mul_comm]
  · -- cross pairs of `G₀'`
    have hsub : (pairs G S T).filter (fun q => G₀'.Adj q.1 q.2) ⊆
        (pairs G S T).filter (fun q => G₀.Adj q.1 q.2) ∪
          univ.biUnion fun c => X₀.filter fun q => s(q.1, q.2) ∈ (Jsys c).edges := by
      intro q hq
      rw [mem_filter] at hq
      simp only [mem_union, mem_filter, mem_biUnion, mem_univ, true_and]
      rcases (hG₀' _ _).mp hq.2 with h | h | ⟨h, c, hc⟩
      · exact Or.inl ⟨hq.1, h⟩
      · exact absurd h (hGrobX q hq.1)
      · exact Or.inr ⟨c, by rw [hX₀, mem_filter]; exact ⟨hq.1, h.2⟩, hc⟩
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add le_rfl ?_))
    refine card_biUnion_le.trans ?_
    calc ∑ c, #(X₀.filter fun q => s(q.1, q.2) ∈ (Jsys c).edges) ≤ ∑ _c : ι, 2 :=
          sum_le_sum fun c _ => hYle c
      _ = 2 * Fintype.card ι := by simp [mul_comm]
  · -- parity
    have hspl := p4d_card_split X₀ (fun c q => s(q.1, q.2) ∈ (Jsys c).edges) hex
    rw [← hX'] at hspl
    have hevs : Even (∑ c, #(X₀.filter fun q => s(q.1, q.2) ∈ (Jsys c).edges)) := by
      refine Finset.even_sum _ fun c _ => ?_
      rcases hY c with h | h <;> rw [h] <;> decide
    rw [hspl] at hev
    exact (Nat.even_add.mp hev).mpr hevs
  · -- degrees in the remaining cross pairs
    have hspl := p4d_card_split (X₀.filter fun q => Touches q w)
      (fun c q => s(q.1, q.2) ∈ (Jsys c).edges)
      (fun c c' q hq => hex c c' q (mem_filter.mp hq).1)
    rw [hX₀']
    unfold edeg
    rw [hX', hspl, filter_comm]
    congr 1
    refine sum_congr rfl fun c _ => ?_
    unfold edgeDeg
    rw [filter_comm]
    rfl

end CKLOT
