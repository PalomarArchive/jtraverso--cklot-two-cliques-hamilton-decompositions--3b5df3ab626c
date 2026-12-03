/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Cand261

/-!
# The sequence of exceptional systems of Lemma 2.6.1 (CKLOT, §2.6)

Given `N` pairwise edge-disjoint matchings `M_s` of `G[A₀] + G[B₀]` (involutions `mate s`) and, for
each `s`, either nothing (a matching exceptional system) or two `A'B'`-edges `f_s, f'_s` (a Hamilton
exceptional system with `ℓ = 1`), `exists_system_sequence` builds pairwise edge-disjoint exceptional
systems `J_s ⊇ M_s + f_s + f'_s` whose other edges lie in `G[A₀, A] + G[B₀, B]`: the `s`-th system
is obtained from the candidate `cand261` by Lemma 2.3.2 (`exists_excSys_of_candidate`) applied in
`G` minus the edges of `J_0, …, J_{s-1}` (`removeSys`); every system uses at most two edges at each
vertex (`ExcSys.card_nbrs_le`), so `2N` extra neighbours suffice.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

section Degree

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem mem_pathEdges_flatten : ∀ {L : List (List V)} {l : List V}, l ∈ L →
    ∀ {e : Sym2 V}, e ∈ pathEdges l → e ∈ pathEdges L.flatten
  | l' :: L, l, hl, e, he => by
    rw [List.flatten_cons]
    rcases List.mem_cons.mp hl with rfl | hl
    · exact mem_pathEdges_append_left _ he
    · exact mem_pathEdges_append_right _ (mem_pathEdges_flatten hl he)

omit [Fintype V] [DecidableEq V] in
theorem ExcSys.mem_pathEdges_verts {J : ExcSys V} {e : Sym2 V} (he : e ∈ J.edges) :
    e ∈ pathEdges J.verts := by
  obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp he
  exact mem_pathEdges_flatten (List.mem_map.mpr ⟨q, hq, rfl⟩) he

/-- A vertex has at most two neighbours along a path without repetitions (one if it is the
first vertex). -/
theorem card_pathEdges_nbrs_le (v : V) : ∀ l : List V, l.Nodup →
    #(univ.filter fun w => s(v, w) ∈ pathEdges l) ≤ 2 ∧
      (l.head? = some v → #(univ.filter fun w => s(v, w) ∈ pathEdges l) ≤ 1)
  | [], _ => by simp [pathEdges]
  | [x], _ => by simp [pathEdges]
  | a :: b :: r, hnd => by
    have ih := card_pathEdges_nbrs_le v (b :: r) hnd.of_cons
    have hab : a ∉ b :: r := (List.nodup_cons.mp hnd).1
    have hmem : ∀ w, s(v, w) ∈ pathEdges (a :: b :: r) ↔
        s(v, w) = s(a, b) ∨ s(v, w) ∈ pathEdges (b :: r) := fun w => List.mem_cons
    by_cases hva : v = a
    · subst hva
      have hsub : (univ.filter fun w => s(v, w) ∈ pathEdges (v :: b :: r)) ⊆ {b} := by
        intro w hw
        simp only [mem_filter, mem_univ, true_and] at hw
        rcases (hmem w).mp hw with h | h
        · rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h, -⟩
          · simp [h]
          · exact absurd (by rw [h]; exact List.mem_cons_self) hab
        · exact absurd (mem_of_mem_pathEdges h v (Sym2.mem_mk_left v w)) hab
      have := card_le_card hsub
      rw [card_singleton] at this
      exact ⟨by omega, fun _ => this⟩
    · have hhead : (a :: b :: r).head? = some v → False := fun h => hva (by simpa using h.symm)
      by_cases hvb : v = b
      · subst hvb
        have hsub : (univ.filter fun w => s(v, w) ∈ pathEdges (a :: v :: r)) ⊆
            {a} ∪ univ.filter fun w => s(v, w) ∈ pathEdges (v :: r) := by
          intro w hw
          simp only [mem_filter, mem_univ, true_and] at hw
          rcases (hmem w).mp hw with h | h
          · rcases Sym2.eq_iff.mp h with ⟨h', -⟩ | ⟨-, h'⟩
            · exact absurd h' hva
            · simp [h']
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        have h2 := ih.2 rfl
        rw [card_singleton] at h1
        exact ⟨by omega, fun h => (hhead h).elim⟩
      · have hsub : (univ.filter fun w => s(v, w) ∈ pathEdges (a :: b :: r)) ⊆
            univ.filter fun w => s(v, w) ∈ pathEdges (b :: r) := by
          intro w hw
          simp only [mem_filter, mem_univ, true_and] at hw ⊢
          rcases (hmem w).mp hw with h | h
          · rcases Sym2.eq_iff.mp h with ⟨h', -⟩ | ⟨h', -⟩
            · exact absurd h' hva
            · exact absurd h' hvb
          · exact h
        exact ⟨(card_le_card hsub).trans ih.1, fun h => (hhead h).elim⟩

/-- An exceptional system without repeated vertices uses at most two edges at each vertex. -/
theorem ExcSys.card_nbrs_le {J : ExcSys V} (h : J.verts.Nodup) (v : V) :
    #(univ.filter fun w => s(v, w) ∈ J.edges) ≤ 2 :=
  (card_le_card fun w hw => by
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact ExcSys.mem_pathEdges_verts hw).trans (card_pathEdges_nbrs_le v _ h).1

/-- `G` minus the edges of the systems `J 0, …, J (t - 1)`. -/
def removeSys (G : SimpleGraph V) (J : ℕ → ExcSys V) (t : ℕ) : SimpleGraph V where
  Adj u w := G.Adj u w ∧ ∀ r < t, s(u, w) ∉ (J r).edges
  symm := ⟨fun u w h => ⟨h.1.symm, fun r hr he => h.2 r hr (by rw [Sym2.eq_swap]; exact he)⟩⟩
  loopless := ⟨fun u h => G.irrefl h.1⟩

theorem neighboursIn_removeSys (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℕ → ExcSys V)
    (t : ℕ) (hJ : ∀ r < t, (J r).verts.Nodup) (X : Finset V) (v : V) :
    neighboursIn G X v ≤ neighboursIn (removeSys G J t) X v + 2 * t := by
  unfold neighboursIn
  set E := (range t).biUnion fun r => univ.filter fun w => s(v, w) ∈ (J r).edges
  have hE : #E ≤ 2 * t := by
    refine card_biUnion_le.trans ?_
    calc ∑ r ∈ range t, #(univ.filter fun w => s(v, w) ∈ (J r).edges)
        ≤ ∑ _r ∈ range t, 2 :=
          sum_le_sum fun r hr => ExcSys.card_nbrs_le (hJ r (mem_range.mp hr)) v
      _ = 2 * t := by simp [mul_comm]
  have hsub : (G.neighborFinset v).filter (· ∈ X) ⊆
      ((removeSys G J t).neighborFinset v).filter (· ∈ X) ∪ E := by
    intro w hw
    simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hw
    by_cases h : ∀ r < t, s(v, w) ∉ (J r).edges
    · exact mem_union_left _ (mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hw.1, h⟩, hw.2⟩)
    · simp only [not_forall, not_not] at h
      obtain ⟨r, hr, he⟩ := h
      exact mem_union_right _
        (mem_biUnion.mpr ⟨r, mem_range.mpr hr, mem_filter.mpr ⟨mem_univ _, he⟩⟩)
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

end Degree

section Step

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The properties of the `s`-th system: `G` for its edges, `Gn` for its new edges. -/
structure IsSys261 (G Gn : SimpleGraph V) (A A₀ B B₀ : Finset V) (ε₀ : ℝ) (m : V → V)
    (o : Option ((V × V) × (V × V))) (J : ExcSys V) : Prop where
  cover : IsExcCover A A₀ B B₀ J
  mes : o = none → IsMES A A₀ B B₀ J
  hes : o ≠ none → IsHES A A₀ B B₀ ε₀ (Fintype.card V) J ∧ J.ℓ = 1
  link : ∀ q ∈ J.paths, Link G.Adj q.src q.inner q.tgt
  edges : ∀ e ∈ J.edges, ∃ u v, e = s(u, v) ∧ (Rf261 m o u v ∨ NewEdge Gn A A₀ B B₀ u v)
  mat : ∀ v, m v ≠ v → s(v, m v) ∈ J.edges
  cross : ∀ e ∈ crossPair o, e ∈ J.edges

theorem IsSys261.mono {G Gn Gn' : SimpleGraph V} {A A₀ B B₀ : Finset V} {ε₀ : ℝ} {m : V → V}
    {o : Option ((V × V) × (V × V))} {J : ExcSys V} (h : IsSys261 G Gn A A₀ B B₀ ε₀ m o J)
    (hG : ∀ u v, Gn.Adj u v → Gn'.Adj u v) : IsSys261 G Gn' A A₀ B B₀ ε₀ m o J :=
  ⟨h.cover, h.mes, h.hes, h.link, fun e he => by
    obtain ⟨u, v, rfl, h'⟩ := h.edges e he
    exact ⟨u, v, rfl, h'.imp_right fun h'' => ⟨hG u v h''.1, h''.2⟩⟩, h.mat, h.cross⟩

/-- **One system** (Lemma 2.3.2 applied to the candidate `M + f + f'`). -/
theorem exists_sys261 (G G' : SimpleGraph V) [DecidableRel G'.Adj]
    (hG' : ∀ u v, G'.Adj u v → G.Adj u v) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hε₀' : ε₀ ≤ 1 / 64)
    {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀)
    (hV₀ : ((A₀ ∪ B₀).card : ℝ) ≤ ε₀ * Fintype.card V) (hsq : (4 : ℝ) ≤ √ε₀ * Fintype.card V)
    {m : V → V} (hm : IsMate A₀ B₀ m) {o : Option ((V × V) × (V × V))}
    (ho : OkPair A A₀ B B₀ m o) (hadj : ∀ u v, Rf261 m o u v → G.Adj u v)
    (hdA : ∀ v ∈ A₀, √ε₀ * Fintype.card V ≤ neighboursIn G' A v)
    (hdB : ∀ v ∈ B₀, √ε₀ * Fintype.card V ≤ neighboursIn G' B v) :
    ∃ J : ExcSys V, IsSys261 G G' A A₀ B B₀ ε₀ m o J := by
  have hF := cand261_isESC hP hm ho hsq
  obtain ⟨J, hJ, hℓ, h2ℓ, hlink, hinf, hmes⟩ := exists_excSys_of_candidate G' hε₀ hε₀'
    hP.hAA₀ hP.hAB hP.hAB₀ hP.hA₀B hP.hA₀B₀ hP.hBB₀ hV₀ hdA hdB hF (cand261_isChain hm ho)
  have hedge : ∀ p ∈ (cand261 m A₀ B₀ o).paths, ∀ e ∈ pathEdges p, e ∈ J.edges := by
    intro p hp e he
    obtain ⟨q, hq, hpq⟩ := hinf p hp
    exact ExcSys.mem_edges.mpr ⟨q, hq, mem_pathEdges_of_infix hpq he⟩
  refine ⟨J, hJ, fun h => hmes ((cand261_eCross hP hm ho).2 h), fun h => ?_, fun q hq => ?_,
    fun e he => ?_, fun v hv => ?_, fun e he => ?_⟩
  · have h1 : J.ℓ = 1 := by
      rw [hℓ]
      rcases o with _ | ⟨⟨a, b⟩, a', b'⟩
      · exact absurd rfl h
      · rfl
    exact ⟨⟨hJ, by omega, h2ℓ⟩, h1⟩
  · exact (hlink q hq).mono fun u v h => h.elim (hadj u v) (fun h => hG' u v h.1)
  · obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp he
    obtain ⟨u, v, h, rfl, -, -⟩ := exists_of_mem_pathEdges (hlink q hq) he
    exact ⟨u, v, rfl, h⟩
  · obtain ⟨p, hp, he⟩ := cand261_matching_edge hP hm ho v hv
    exact hedge p hp _ he
  · obtain ⟨p, hp, he⟩ := cand261_cross_edge ho e he
    exact hedge p hp _ he

end Step

section Sequence

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem sym2_eq_cross_false {S T : Finset V} (hST : Disjoint S T) {u v a b : V}
    (huv : (u ∈ S ∧ v ∈ S) ∨ (u ∈ T ∧ v ∈ T)) (ha : a ∈ S) (hb : b ∈ T)
    (h : s(u, v) = s(a, b)) : False := by
  rcases Sym2.eq_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Finset.disjoint_left.mp hST (by rw [← hv]; exact h2) hb
  · exact Finset.disjoint_left.mp hST ha (by rw [← hu]; exact h1)
  · exact Finset.disjoint_left.mp hST (by rw [← hu]; exact h1) hb
  · exact Finset.disjoint_left.mp hST ha (by rw [← hv]; exact h2)

omit [Fintype V] [DecidableEq V] in
theorem adj_of_sym2_eq {G : SimpleGraph V} {u v a b : V} (h : s(u, v) = s(a, b))
    (hab : G.Adj a b) : G.Adj u v := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · exact hab.symm

omit [Fintype V] in
theorem NewEdge.sides {G : SimpleGraph V} {A A₀ B B₀ : Finset V} {x y : V}
    (h : NewEdge G A A₀ B B₀ x y) :
    (x ∈ A ∪ A₀ ∧ y ∈ A ∪ A₀) ∨ (x ∈ B ∪ B₀ ∧ y ∈ B ∪ B₀) := by
  rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

omit [Fintype V] in
theorem NewEdge.not_V₀ {G : SimpleGraph V} {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀)
    {x y : V} (h : NewEdge G A A₀ B B₀ x y) (hx : x ∈ A₀ ∪ B₀) (hy : y ∈ A₀ ∪ B₀) : False := by
  have hn : ∀ z ∈ A₀ ∪ B₀, z ∉ A ∧ z ∉ B := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact ⟨fun h => Finset.disjoint_left.mp hP.hAA₀ h hz,
        fun h => Finset.disjoint_left.mp hP.hA₀B hz h⟩
    · exact ⟨fun h => Finset.disjoint_left.mp hP.hAB₀ h hz,
        fun h => Finset.disjoint_left.mp hP.hBB₀ h hz⟩
  rcases h.2 with ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨h1, -⟩
  · exact (hn y hy).1 h2
  · exact (hn x hx).1 h1
  · exact (hn y hy).2 h2
  · exact (hn x hx).2 h1

omit [Fintype V] in
/-- Edges of candidates of different systems are distinct, and new edges are not edges of
candidates. -/
theorem rf261_disjoint {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀) {m m' : V → V}
    (hm : IsMate A₀ B₀ m) (hm' : IsMate A₀ B₀ m') {o o' : Option ((V × V) × (V × V))}
    (ho : OkPair A A₀ B B₀ m o) (ho' : OkPair A A₀ B B₀ m' o')
    (hmm : ∀ v, m v ≠ v → m' v ≠ m v) (hoo : ∀ e ∈ crossPair o, e ∉ crossPair o')
    {G : SimpleGraph V} {u v x y : V} (h1 : Rf261 m o u v)
    (h2 : Rf261 m' o' x y ∨ NewEdge G A A₀ B B₀ x y) (he : s(u, v) = s(x, y)) : False := by
  have hMV : ∀ mm : V → V, IsMate A₀ B₀ mm → ∀ u v, u ≠ v → mm u = v →
      (u ∈ A₀ ∧ v ∈ A₀) ∨ (u ∈ B₀ ∧ v ∈ B₀) := by
    intro mm hmm u v huv h
    subst h
    exact hmm.side u (Ne.symm huv)
  have hMside : ∀ mm : V → V, IsMate A₀ B₀ mm → ∀ u v, u ≠ v → mm u = v →
      (u ∈ A ∪ A₀ ∧ v ∈ A ∪ A₀) ∨ (u ∈ B ∪ B₀ ∧ v ∈ B ∪ B₀) := by
    intro mm hmm u v huv h
    rcases hMV mm hmm u v huv h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Finset.mem_union_right _ h1, Finset.mem_union_right _ h2⟩
    · exact Or.inr ⟨Finset.mem_union_right _ h1, Finset.mem_union_right _ h2⟩
  rcases h1 with ⟨huv, hmu⟩ | hc
  · rcases h2 with (⟨hxy, hmx⟩ | hc') | hN
    · rcases Sym2.eq_iff.mp he with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
      · subst hux; subst hvy
        exact hmm u (by rw [hmu]; exact Ne.symm huv) (hmx.trans hmu.symm)
      · subst huy; subst hvx
        have hmv : m v = u := by rw [← hmu, hm.inv]
        exact hmm v (by rw [hmv]; exact huv) (hmx.trans hmv.symm)
    · obtain ⟨a, b, hab, ha, hb⟩ := mem_crossPair ho' hc'
      exact sym2_eq_cross_false hP.ST (hMside m hm u v huv hmu) ha hb (he.trans hab)
    · have hV : u ∈ A₀ ∪ B₀ ∧ v ∈ A₀ ∪ B₀ := by
        rcases hMV m hm u v huv hmu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_left _ h2⟩
        · exact ⟨Finset.mem_union_right _ h1, Finset.mem_union_right _ h2⟩
      rcases Sym2.eq_iff.mp he with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
      · exact hN.not_V₀ hP (hux ▸ hV.1) (hvy ▸ hV.2)
      · exact hN.not_V₀ hP (hvx ▸ hV.2) (huy ▸ hV.1)
  · obtain ⟨a, b, hab, ha, hb⟩ := mem_crossPair ho hc
    rcases h2 with (⟨hxy, hmx⟩ | hc') | hN
    · exact sym2_eq_cross_false hP.ST (hMside m' hm' x y hxy hmx) ha hb (he.symm.trans hab)
    · exact hoo _ hc (by rw [he]; exact hc')
    · exact sym2_eq_cross_false hP.ST hN.sides ha hb (he.symm.trans hab)

/-- The empty exceptional system. -/
def ExcSys.empty : ExcSys V := ⟨0, Fin.elim0, Fin.elim0, 0, Fin.elim0, 0, Fin.elim0⟩

/-- The sequential construction: the first `t` systems. -/
theorem exists_system_sequence_aux (G : SimpleGraph V) [DecidableRel G.Adj] {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) (hε₀' : ε₀ ≤ 1 / 64) {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀)
    (hV₀ : ((A₀ ∪ B₀).card : ℝ) ≤ ε₀ * Fintype.card V) (hsq : (4 : ℝ) ≤ √ε₀ * Fintype.card V)
    (N : ℕ) (mate : ℕ → V → V) (f : ℕ → Option ((V × V) × (V × V)))
    (hm : ∀ s < N, IsMate A₀ B₀ (mate s)) (ho : ∀ s < N, OkPair A A₀ B B₀ (mate s) (f s))
    (hadj : ∀ s < N, ∀ u v, Rf261 (mate s) (f s) u v → G.Adj u v)
    (hMdisj : ∀ s < N, ∀ t < N, s ≠ t → ∀ v, mate s v ≠ v → mate t v ≠ mate s v)
    (hfdisj : ∀ s < N, ∀ t < N, s ≠ t → ∀ e ∈ crossPair (f s), e ∉ crossPair (f t))
    (hdA : ∀ v ∈ A₀, √ε₀ * Fintype.card V + 2 * N ≤ neighboursIn G A v)
    (hdB : ∀ v ∈ B₀, √ε₀ * Fintype.card V + 2 * N ≤ neighboursIn G B v) :
    ∀ t ≤ N, ∃ J : ℕ → ExcSys V,
      (∀ s < t, IsSys261 G G A A₀ B B₀ ε₀ (mate s) (f s) (J s)) ∧
      (∀ s < t, ∀ s' < t, s ≠ s' → ∀ e ∈ (J s).edges, e ∉ (J s').edges) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨fun _ => ExcSys.empty, fun s hs => absurd hs (Nat.not_lt_zero _),
      fun s hs => absurd hs (Nat.not_lt_zero _)⟩
  | succ t ih =>
    intro ht
    obtain ⟨J, hJ, hdisj⟩ := ih (by omega)
    have htN : t < N := by omega
    have hnd : ∀ r < t, (J r).verts.Nodup := fun r hr => (hJ r hr).cover.nodup
    have htR : (t : ℝ) ≤ N := by exact_mod_cast htN.le
    have hdA' : ∀ v ∈ A₀, √ε₀ * Fintype.card V ≤ neighboursIn (removeSys G J t) A v := by
      intro v hv
      have h1 := hdA v hv
      have h2 : (neighboursIn G A v : ℝ) ≤ neighboursIn (removeSys G J t) A v + 2 * t := by
        exact_mod_cast neighboursIn_removeSys G J t hnd A v
      linarith
    have hdB' : ∀ v ∈ B₀, √ε₀ * Fintype.card V ≤ neighboursIn (removeSys G J t) B v := by
      intro v hv
      have h1 := hdB v hv
      have h2 : (neighboursIn G B v : ℝ) ≤ neighboursIn (removeSys G J t) B v + 2 * t := by
        exact_mod_cast neighboursIn_removeSys G J t hnd B v
      linarith
    obtain ⟨J', hJ'⟩ := exists_sys261 G (removeSys G J t) (fun u v h => h.1) hε₀ hε₀' hP hV₀
      hsq (hm t htN) (ho t htN) (hadj t htN) hdA' hdB'
    have hnew : ∀ r < t, ∀ e ∈ J'.edges, e ∉ (J r).edges := by
      intro r hr e he her
      obtain ⟨u, v, rfl, h | h⟩ := hJ'.edges e he
      · obtain ⟨x, y, hxy, h'⟩ := (hJ r hr).edges _ her
        exact rf261_disjoint hP (hm t htN) (hm r (by omega)) (ho t htN) (ho r (by omega))
          (hMdisj t htN r (by omega) (by omega)) (hfdisj t htN r (by omega) (by omega)) h h' hxy
      · exact h.1.2 r hr her
    let J'' : ℕ → ExcSys V := fun s => if s = t then J' else J s
    have hJ''t : J'' t = J' := by simp only [J'', ↓reduceIte]
    have hJ''s : ∀ s < t, J'' s = J s := fun s hs => by
      simp only [J'', show s ≠ t by omega, ↓reduceIte]
    refine ⟨J'', fun s hs => ?_, fun s hs s' hs' hss e he he' => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | hs
      · rw [hJ''s s hs]; exact hJ s hs
      · rw [hs, hJ''t]; exact hJ'.mono fun u v h => h.1
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | hs <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs' with hs' | hs'
      · rw [hJ''s s hs] at he; rw [hJ''s s' hs'] at he'; exact hdisj s hs s' hs' hss e he he'
      · rw [hJ''s s hs] at he; rw [hs', hJ''t] at he'; exact hnew s hs e he' he
      · rw [hs, hJ''t] at he; rw [hJ''s s' hs'] at he'; exact hnew s' hs' e he he'
      · exact hss (hs.trans hs'.symm)

/-- **Lemma 2.6.1, the systems `J_1, …, J_ñ`.** Let `N` pairwise edge-disjoint matchings `M_s` of
`G[A₀] + G[B₀]` be given by involutions `mate s` (`v` is matched iff `mate s v ≠ v`), and for each
`s < N` either `f s = none` or two `A'B'`-edges `f s = some ((a, b), (a', b'))` with
`a', b' ∉ {a, b, mate s a, mate s b}` (cross edges of different `s` distinct). If every vertex of
`A₀` (of `B₀`) has at least `√ε₀ n + 2N` neighbours in `A` (in `B`), then there are pairwise
edge-disjoint exceptional covers `J s` (`s < N`): matching exceptional systems if `f s = none`,
Hamilton exceptional systems with `ℓ = 1` otherwise, whose edges are edges of `G` and consist of
all the edges of `M_s`, the edges of `f s`, and edges of `G[A₀, A] + G[B₀, B]`. -/
theorem exists_system_sequence (G : SimpleGraph V) [DecidableRel G.Adj] {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) (hε₀' : ε₀ ≤ 1 / 64) {A A₀ B B₀ : Finset V}
    (hAA₀ : Disjoint A A₀) (hAB : Disjoint A B) (hAB₀ : Disjoint A B₀) (hA₀B : Disjoint A₀ B)
    (hA₀B₀ : Disjoint A₀ B₀) (hBB₀ : Disjoint B B₀)
    (hV₀ : ((A₀ ∪ B₀).card : ℝ) ≤ ε₀ * Fintype.card V) (hsq : (4 : ℝ) ≤ √ε₀ * Fintype.card V)
    (N : ℕ) (mate : ℕ → V → V) (f : ℕ → Option ((V × V) × (V × V)))
    (hinv : ∀ s < N, ∀ v, mate s (mate s v) = v)
    (hM : ∀ s < N, ∀ v, mate s v ≠ v → G.Adj v (mate s v) ∧
      ((v ∈ A₀ ∧ mate s v ∈ A₀) ∨ (v ∈ B₀ ∧ mate s v ∈ B₀)))
    (hMdisj : ∀ s < N, ∀ t < N, s ≠ t → ∀ v, mate s v ≠ v → mate t v ≠ mate s v)
    (hf : ∀ s < N, ∀ a b a' b', f s = some ((a, b), (a', b')) →
      a ∈ A ∪ A₀ ∧ b ∈ B ∪ B₀ ∧ a' ∈ A ∪ A₀ ∧ b' ∈ B ∪ B₀ ∧ G.Adj a b ∧ G.Adj a' b' ∧
        a' ∉ ({a, b, mate s a, mate s b} : Finset V) ∧
        b' ∉ ({a, b, mate s a, mate s b} : Finset V))
    (hfdisj : ∀ s < N, ∀ t < N, s ≠ t → ∀ e ∈ crossPair (f s), e ∉ crossPair (f t))
    (hdA : ∀ v ∈ A₀, √ε₀ * Fintype.card V + 2 * N ≤ neighboursIn G A v)
    (hdB : ∀ v ∈ B₀, √ε₀ * Fintype.card V + 2 * N ≤ neighboursIn G B v) :
    ∃ J : ℕ → ExcSys V, ∀ s < N,
      IsExcCover A A₀ B B₀ (J s) ∧
      (f s = none → IsMES A A₀ B B₀ (J s)) ∧
      (f s ≠ none → IsHES A A₀ B B₀ ε₀ (Fintype.card V) (J s) ∧ (J s).ℓ = 1) ∧
      (∀ q ∈ (J s).paths, Link G.Adj q.src q.inner q.tgt) ∧
      (∀ e ∈ (J s).edges, (∃ v, mate s v ≠ v ∧ e = s(v, mate s v)) ∨ e ∈ crossPair (f s) ∨
        ∃ u v, NewEdge G A A₀ B B₀ u v ∧ e = s(u, v)) ∧
      (∀ v, mate s v ≠ v → s(v, mate s v) ∈ (J s).edges) ∧
      (∀ e ∈ crossPair (f s), e ∈ (J s).edges) ∧
      (∀ t < N, s ≠ t → ∀ e ∈ (J s).edges, e ∉ (J t).edges) := by
  have hP : IsParts A A₀ B B₀ := ⟨hAA₀, hAB, hAB₀, hA₀B, hA₀B₀, hBB₀⟩
  have hm : ∀ s < N, IsMate A₀ B₀ (mate s) := fun s hs =>
    ⟨hinv s hs, fun v hv => (hM s hs v hv).2⟩
  have ho : ∀ s < N, OkPair A A₀ B B₀ (mate s) (f s) := by
    intro s hs a b a' b' h
    obtain ⟨h1, h2, h3, h4, -, -, h7, h8⟩ := hf s hs a b a' b' h
    exact ⟨h1, h2, h3, h4, h7, h8⟩
  have hadj : ∀ s < N, ∀ u v, Rf261 (mate s) (f s) u v → G.Adj u v := by
    intro s hs u v h
    rcases h with ⟨huv, rfl⟩ | h
    · exact (hM s hs u (Ne.symm huv)).1
    · rcases hfs : f s with _ | ⟨⟨a, b⟩, a', b'⟩
      · rw [hfs] at h; simp [crossPair] at h
      · obtain ⟨-, -, -, -, hab, hab', -, -⟩ := hf s hs a b a' b' hfs
        rw [hfs] at h
        simp only [crossPair, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · exact adj_of_sym2_eq h hab
        · exact adj_of_sym2_eq h hab'
  obtain ⟨J, hJ, hdisj⟩ := exists_system_sequence_aux G hε₀ hε₀' hP hV₀ hsq N mate f hm ho hadj
    hMdisj hfdisj hdA hdB N le_rfl
  refine ⟨J, fun s hs => ⟨(hJ s hs).cover, (hJ s hs).mes, (hJ s hs).hes, (hJ s hs).link,
    fun e he => ?_, (hJ s hs).mat, (hJ s hs).cross, fun t ht hst => hdisj s hs t ht hst⟩⟩
  obtain ⟨u, v, rfl, h | h⟩ := (hJ s hs).edges e he
  · rcases h with ⟨huv, rfl⟩ | h
    · exact Or.inl ⟨u, Ne.symm huv, rfl⟩
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨u, v, h, rfl⟩)

end Sequence

end CKLOT
