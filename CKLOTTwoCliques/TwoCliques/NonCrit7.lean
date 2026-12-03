/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.NonCrit4
public import CKLOTTwoCliques.TwoCliques.Seq261
public import CKLOTTwoCliques.TwoCliques.LocalizedHES

/-!
# Localized exceptional systems (CKLOT, Lemma 3.2.4)

Hamilton exceptional system candidates `F s` (`s < N`) whose edges are given by sets `E s` of
`A'B'`-pairs are extended one after the other by Lemma 2.3.2 (`exists_hes_of_candidate`) inside a
host graph `H` minus the edges used so far (`removeSys`). Since a vertex `v ∈ A₀` of degree
`d_{F_s}(v)` in `F s` gets exactly `2 - d_{F_s}(v)` new neighbours (in `A`), the condition is
`√ε₀ n + 2N ≤ d_H(v, A) + Σ_s d_{F_s}(v)` (condition (iii) of the memoir's Lemma 3.2.4).

* `ExcCand.card_nbrs_le`, `edgeDeg_le_two_of_candidate`: degrees in candidates are at most two;
* `lemma_3_2_4` (**Lemma 3.2.4**): faithful edge-disjoint Hamilton exceptional systems `J s`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A candidate without repeated vertices has at most two edges at each vertex. -/
theorem ExcCand.card_nbrs_le {F : ExcCand V} (h : F.verts.Nodup) (v : V) :
    #(univ.filter fun w => ∃ l ∈ F.paths, s(v, w) ∈ pathEdges l) ≤ 2 :=
  (card_le_card fun w hw => by
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    obtain ⟨l, hl, he⟩ := hw
    exact mem_pathEdges_flatten hl he).trans (card_pathEdges_nbrs_le v _ h).1

/-- The other end of a pair at `v`. -/
def otherEnd' (v : V) (p : V × V) : V := if p.1 = v then p.2 else p.1

theorem edgeDeg_le_card_nbrs {S T : Finset V} (hST : Disjoint S T) {E : Finset (V × V)}
    (hE : ∀ p ∈ E, p.1 ∈ S ∧ p.2 ∈ T) (W : V → Finset V) (v : V)
    (hW : ∀ p ∈ E, (p.1 = v ∨ p.2 = v) → otherEnd' v p ∈ W v) :
    edgeDeg E v ≤ #(W v) := by
  unfold edgeDeg
  refine card_le_card_of_injOn (otherEnd' v) (fun p hp => hW p (mem_filter.mp hp).1
    (mem_filter.mp hp).2) ?_
  intro p hp p' hp' h
  have a := mem_filter.mp hp
  have b := mem_filter.mp hp'
  have ha := hE p a.1
  have hb := hE p' b.1
  unfold otherEnd' at h
  split_ifs at h with h1 h2 h2
  · exact Prod.ext (h1.trans h2.symm) h
  · -- `p = (v, w)` and `p' = (w, v)`
    have h3 : p'.2 = v := b.2.resolve_left h2
    exact absurd (h ▸ hb.1) (disjoint_left.mp hST.symm ha.2)
  · have h3 : p.2 = v := a.2.resolve_left h1
    exact absurd (h ▸ ha.1) (disjoint_left.mp hST.symm hb.2)
  · have h3 : p.2 = v := a.2.resolve_left h1
    have h4 : p'.2 = v := b.2.resolve_left h2
    exact Prod.ext h (h3.trans h4.symm)

/-- The pairs of a candidate at a vertex: at most two. -/
theorem edgeDeg_le_two_of_candidate {S T : Finset V} (hST : Disjoint S T) {E : Finset (V × V)}
    (hE : ∀ p ∈ E, p.1 ∈ S ∧ p.2 ∈ T) {F : ExcCand V} (hnd : F.verts.Nodup)
    (hFE : ∀ e, (∃ l ∈ F.paths, e ∈ pathEdges l) ↔ ∃ p ∈ E, e = s(p.1, p.2)) (v : V) :
    edgeDeg E v ≤ 2 := by
  refine (edgeDeg_le_card_nbrs hST hE
    (fun v => univ.filter fun w => ∃ l ∈ F.paths, s(v, w) ∈ pathEdges l) v ?_).trans
    (ExcCand.card_nbrs_le hnd v)
  intro p hp hpv
  simp only [mem_filter, mem_univ, true_and]
  refine (hFE _).mpr ⟨p, hp, ?_⟩
  unfold otherEnd'
  split_ifs with h
  · rw [h]
  · rw [hpv.resolve_left h, Sym2.eq_swap]

/-- The new neighbours of `v ∈ A₀` in a system `J` faithfully extending `F` (edges of `J` at `v`
going to `A`) number at most `2 - d_F(v)`. -/
theorem card_newNbrs_add_edgeDeg_le {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀)
    {E : Finset (V × V)} (hE : ∀ p ∈ E, p.1 ∈ A ∪ A₀ ∧ p.2 ∈ B ∪ B₀) {J : ExcSys V}
    (hnd : J.verts.Nodup) (hEJ : ∀ p ∈ E, s(p.1, p.2) ∈ J.edges) {X : Finset V} (v : V)
    (hside : (v ∈ A₀ ∧ X = A) ∨ (v ∈ B₀ ∧ X = B)) :
    #(X.filter fun w => s(v, w) ∈ J.edges) + edgeDeg E v ≤ 2 := by
  have hST := hP.ST
  have hW2 := ExcSys.card_nbrs_le hnd v
  obtain ⟨Y, hXY, hY⟩ : ∃ Y : Finset V, Disjoint X Y ∧
      ∀ p ∈ E, (p.1 = v ∨ p.2 = v) → otherEnd' v p ∈ Y := by
    rcases hside with ⟨hv, rfl⟩ | ⟨hv, rfl⟩
    · refine ⟨B ∪ B₀, disjoint_union_right.mpr ⟨hP.hAB, hP.hAB₀⟩, fun p hp hpv => ?_⟩
      have hp' := hE p hp
      unfold otherEnd'
      split_ifs with h
      · exact hp'.2
      · exact absurd ((hpv.resolve_left h) ▸ hp'.2)
          (disjoint_left.mp hST (mem_union_right _ hv))
    · refine ⟨A ∪ A₀, disjoint_union_right.mpr ⟨hP.hAB.symm, hP.hA₀B.symm⟩, fun p hp hpv => ?_⟩
      have hp' := hE p hp
      unfold otherEnd'
      split_ifs with h
      · exact absurd (h ▸ hp'.1) (disjoint_left.mp hST.symm (mem_union_right _ hv))
      · exact hp'.1
  have hE' := edgeDeg_le_card_nbrs hST hE
    (fun v => (univ.filter fun w => s(v, w) ∈ J.edges).filter (· ∈ Y)) v (fun p hp hpv => by
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨?_, hY p hp hpv⟩
      unfold otherEnd'
      split_ifs with h
      · rw [← h]; exact hEJ p hp
      · rw [← hpv.resolve_left h, Sym2.eq_swap]; exact hEJ p hp)
  have hsub : X.filter (fun w => s(v, w) ∈ J.edges) ∪
      (univ.filter fun w => s(v, w) ∈ J.edges).filter (· ∈ Y) ⊆
        univ.filter fun w => s(v, w) ∈ J.edges := by
    intro w hw
    rcases mem_union.mp hw with h | h
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
    · exact (mem_filter.mp h).1
  have hdisj : Disjoint (X.filter fun w => s(v, w) ∈ J.edges)
      ((univ.filter fun w => s(v, w) ∈ J.edges).filter (· ∈ Y)) :=
    disjoint_left.mpr fun w h1 h2 =>
      disjoint_left.mp hXY (mem_filter.mp h1).1 (mem_filter.mp h2).2
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj] at this
  omega

theorem neighboursIn_removeSys_le (H : SimpleGraph V) [DecidableRel H.Adj] (J : ℕ → ExcSys V)
    (t : ℕ) (X : Finset V) (v : V) :
    neighboursIn H X v ≤ neighboursIn (removeSys H J t) X v +
      ∑ r ∈ range t, #(X.filter fun w => s(v, w) ∈ (J r).edges) := by
  unfold neighboursIn
  have hsub : (H.neighborFinset v).filter (· ∈ X) ⊆
      ((removeSys H J t).neighborFinset v).filter (· ∈ X) ∪
        (range t).biUnion fun r => X.filter fun w => s(v, w) ∈ (J r).edges := by
    intro w hw
    simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hw
    by_cases h : ∀ r < t, s(v, w) ∉ (J r).edges
    · exact mem_union_left _ (mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hw.1, h⟩, hw.2⟩)
    · simp only [not_forall, not_not] at h
      obtain ⟨r, hr, he⟩ := h
      exact mem_union_right _
        (mem_biUnion.mpr ⟨r, mem_range.mpr hr, mem_filter.mpr ⟨hw.2, he⟩⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add le_rfl card_biUnion_le))

/-- The properties of a system of Lemma 3.2.4. -/
structure IsSys324 (H : SimpleGraph V) (A A₀ B B₀ : Finset V) (ε₀ : ℝ) (E : Finset (V × V))
    (F : ExcCand V) (J : ExcSys V) : Prop where
  hes : IsHES A A₀ B B₀ ε₀ (Fintype.card V) J
  ell : J.ℓ = F.ℓ
  link : ∀ q ∈ J.paths,
    Link (fun u v => (u, v) ∈ E ∨ (v, u) ∈ E ∨ NewEdge H A A₀ B B₀ u v) q.src q.inner q.tgt
  edges : ∀ e ∈ J.edges, (∃ p ∈ E, e = s(p.1, p.2)) ∨ ∃ u v, NewEdge H A A₀ B B₀ u v ∧ e = s(u, v)
  cross : ∀ p ∈ E, s(p.1, p.2) ∈ J.edges

theorem IsSys324.mono {H H' : SimpleGraph V} {A A₀ B B₀ : Finset V} {ε₀ : ℝ}
    {E : Finset (V × V)} {F : ExcCand V} {J : ExcSys V} (h : IsSys324 H A A₀ B B₀ ε₀ E F J)
    (hH : ∀ u v, H.Adj u v → H'.Adj u v) : IsSys324 H' A A₀ B B₀ ε₀ E F J :=
  ⟨h.hes, h.ell, fun q hq => (h.link q hq).mono fun u v huv => huv.imp_right
      (Or.imp_right fun hn => ⟨hH u v hn.1, hn.2⟩),
    fun e he => (h.edges e he).imp_right fun ⟨u, v, hn, heq⟩ => ⟨u, v, ⟨hH u v hn.1, hn.2⟩, heq⟩,
    h.cross⟩

section Seq324

variable (H : SimpleGraph V) [DecidableRel H.Adj] {ε₀ : ℝ} {A A₀ B B₀ : Finset V}
  (N : ℕ) (F : ℕ → ExcCand V) (E : ℕ → Finset (V × V))

/-- One system: Lemma 2.3.2 applied to `F s` in the host `H'`. -/
theorem exists_sys324 (H' : SimpleGraph V) [DecidableRel H'.Adj] (hε₀ : 0 ≤ ε₀)
    (hε₀' : ε₀ ≤ 1 / 64) (hP : IsParts A A₀ B B₀)
    (hV₀ : ((A₀ ∪ B₀).card : ℝ) ≤ ε₀ * Fintype.card V) {F₀ : ExcCand V} {E₀ : Finset (V × V)}
    (hF : IsESC A A₀ B B₀ ε₀ (Fintype.card V) F₀) (hpos : 0 < F₀.ℓ)
    (hFE : ∀ e, (∃ l ∈ F₀.paths, e ∈ pathEdges l) ↔ ∃ p ∈ E₀, e = s(p.1, p.2))
    (hch : ∀ l ∈ F₀.paths, l.IsChain fun u v => (u, v) ∈ E₀ ∨ (v, u) ∈ E₀)
    (hdA : ∀ v ∈ A₀, √ε₀ * Fintype.card V ≤ neighboursIn H' A v)
    (hdB : ∀ v ∈ B₀, √ε₀ * Fintype.card V ≤ neighboursIn H' B v) :
    ∃ J : ExcSys V, IsSys324 H' A A₀ B B₀ ε₀ E₀ F₀ J := by
  obtain ⟨J, hJ, hℓ, hlink, hinf⟩ := exists_hes_of_candidate H' hε₀ hε₀' hP.hAA₀ hP.hAB
    hP.hAB₀ hP.hA₀B hP.hA₀B₀ hP.hBB₀ hV₀ hdA hdB hF hpos hch
  refine ⟨J, hJ, hℓ, fun q hq => (hlink q hq).mono fun u v h => ?_, fun e he => ?_,
    fun p hp => ?_⟩
  · rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp he
    obtain ⟨u, v, h, rfl, -, -⟩ := exists_of_mem_pathEdges (hlink q hq) he
    rcases h with (h | h) | h
    · exact Or.inl ⟨(u, v), h, rfl⟩
    · exact Or.inl ⟨(v, u), h, Sym2.eq_swap⟩
    · exact Or.inr ⟨u, v, h, rfl⟩
  · obtain ⟨l, hl, hel⟩ := (hFE _).mpr ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hlq⟩ := hinf l hl
    exact ExcSys.mem_edges.mpr ⟨q, hq, mem_pathEdges_of_infix hlq hel⟩

omit [DecidableRel H.Adj] in
/-- Edges of systems built from different candidates are distinct. -/
theorem sys324_disjoint {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀) {ε₀ : ℝ}
    {E E' : Finset (V × V)} (hE : ∀ p ∈ E, p.1 ∈ A ∪ A₀ ∧ p.2 ∈ B ∪ B₀)
    (hE' : ∀ p ∈ E', p.1 ∈ A ∪ A₀ ∧ p.2 ∈ B ∪ B₀) (hEE : ∀ p ∈ E, p ∉ E')
    {F F' : ExcCand V} {J J' : ExcSys V} (h : IsSys324 H A A₀ B B₀ ε₀ E F J)
    (h' : IsSys324 H A A₀ B B₀ ε₀ E' F' J') {e : Sym2 V} (he : e ∈ J.edges) (he' : e ∈ J'.edges)
    (hnew : ∀ u v, NewEdge H A A₀ B B₀ u v → e = s(u, v) → False) : False := by
  have hST := hP.ST
  rcases h.edges e he with ⟨p, hp, rfl⟩ | ⟨u, v, hn, rfl⟩
  · rcases h'.edges _ he' with ⟨p', hp', heq⟩ | ⟨u, v, hn, heq⟩
    · have : p = p' := by
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext h1 h2
        · exact absurd (h1 ▸ (hE' p' hp').2) (disjoint_left.mp hST (hE p hp).1)
      exact hEE p hp (this ▸ hp')
    · exact sym2_eq_cross_false hST hn.sides (hE p hp).1 (hE p hp).2 heq.symm
  · exact hnew u v hn rfl

end Seq324

/-- **Lemma 3.2.4.** Let `F s` (`s < N`) be Hamilton exceptional system candidates with parameter
`ε₀ ≤ 1/64` whose edges are exactly the (pairwise disjoint) sets `E s` of `A'B'`-pairs, and let
`H` be a graph such that every `v ∈ A₀` satisfies `√ε₀ n + 2N ≤ d_H(v, A) + Σ_s d_{E s}(v)` (and
similarly for `B₀`). Then there are edge-disjoint Hamilton exceptional systems `J s` with
parameter `ε₀`, faithful extensions of the `F s` (same `ℓ`, same `A'B'`-edges), whose other edges
are edges of `H` between `A₀` and `A` or between `B₀` and `B`. -/
theorem lemma_3_2_4 (H : SimpleGraph V) [DecidableRel H.Adj] {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hε₀' : ε₀ ≤ 1 / 64) {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀)
    (hV₀ : ((A₀ ∪ B₀).card : ℝ) ≤ ε₀ * Fintype.card V) (N : ℕ) (F : ℕ → ExcCand V)
    (E : ℕ → Finset (V × V))
    (hF : ∀ s < N, IsESC A A₀ B B₀ ε₀ (Fintype.card V) (F s) ∧ 0 < (F s).ℓ)
    (hE : ∀ s < N, ∀ p ∈ E s, p.1 ∈ A ∪ A₀ ∧ p.2 ∈ B ∪ B₀)
    (hFE : ∀ s < N, ∀ e, (∃ l ∈ (F s).paths, e ∈ pathEdges l) ↔ ∃ p ∈ E s, e = s(p.1, p.2))
    (hch : ∀ s < N, ∀ l ∈ (F s).paths, l.IsChain fun u v => (u, v) ∈ E s ∨ (v, u) ∈ E s)
    (hEdisj : ∀ s < N, ∀ t < N, s ≠ t → ∀ p ∈ E s, p ∉ E t)
    (hdA : ∀ v ∈ A₀, √ε₀ * Fintype.card V + 2 * N ≤
      neighboursIn H A v + ∑ s ∈ range N, edgeDeg (E s) v)
    (hdB : ∀ v ∈ B₀, √ε₀ * Fintype.card V + 2 * N ≤
      neighboursIn H B v + ∑ s ∈ range N, edgeDeg (E s) v) :
    ∃ J : ℕ → ExcSys V, (∀ s < N, IsSys324 H A A₀ B B₀ ε₀ (E s) (F s) (J s)) ∧
      (∀ s < N, ∀ t < N, s ≠ t → ∀ e ∈ (J s).edges, e ∉ (J t).edges) := by
  have hST := hP.ST
  -- degrees of the candidates are at most two
  have hE2 : ∀ s < N, ∀ v, edgeDeg (E s) v ≤ 2 := fun s hs v =>
    edgeDeg_le_two_of_candidate hST (hE s hs) (hF s hs).1.nodup (hFE s hs) v
  suffices key : ∀ t ≤ N, ∃ J : ℕ → ExcSys V,
      (∀ s < t, IsSys324 H A A₀ B B₀ ε₀ (E s) (F s) (J s)) ∧
      (∀ s < t, ∀ s' < t, s ≠ s' → ∀ e ∈ (J s).edges, e ∉ (J s').edges) from key N le_rfl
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
    set H' := removeSys H J t with hH'
    -- the degree conditions in the remaining host
    have hdeg : ∀ (X : Finset V) (v : V), ((v ∈ A₀ ∧ X = A) ∨ (v ∈ B₀ ∧ X = B)) →
        √ε₀ * Fintype.card V + 2 * N ≤ neighboursIn H X v + ∑ s ∈ range N, edgeDeg (E s) v →
        √ε₀ * Fintype.card V ≤ neighboursIn H' X v := by
      intro X v hside hd
      have h1 : neighboursIn H X v ≤ neighboursIn H' X v +
          ∑ r ∈ range t, #(X.filter fun w => s(v, w) ∈ (J r).edges) :=
        neighboursIn_removeSys_le H J t X v
      have h2 : ∀ r ∈ range t, #(X.filter fun w => s(v, w) ∈ (J r).edges) +
          edgeDeg (E r) v ≤ 2 := by
        intro r hr
        have hr' : r < t := mem_range.mp hr
        exact card_newNbrs_add_edgeDeg_le hP (hE r (by omega)) (hJ r hr').hes.nodup
          (hJ r hr').cross v hside
      have h3 := sum_le_sum h2
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at h3
      have h4 := sum_range_add_sum_Ico (fun r => edgeDeg (E r) v) (show t ≤ N by omega)
      have h5 : ∑ r ∈ Ico t N, edgeDeg (E r) v ≤ (N - t) * 2 := by
        have := sum_le_card_nsmul (Ico t N) (fun r => edgeDeg (E r) v) 2
          (fun r hr => hE2 r (mem_Ico.mp hr).2 v)
        simpa using this
      have hN : (t : ℝ) ≤ N := by exact_mod_cast htN.le
      have : (neighboursIn H X v : ℝ) + ∑ s ∈ range N, (edgeDeg (E s) v : ℝ) ≤
          neighboursIn H' X v + 2 * N := by
        have : neighboursIn H X v + ∑ s ∈ range N, edgeDeg (E s) v ≤
            neighboursIn H' X v + 2 * N := by
          have e : (N - t) * 2 + 2 * t = 2 * N := by omega
          omega
        exact_mod_cast this
      push_cast at hd
      linarith
    obtain ⟨J', hJ'⟩ := exists_sys324 H' hε₀ hε₀' hP hV₀ (hF t htN).1 (hF t htN).2
      (hFE t htN) (hch t htN)
      (fun v hv => hdeg A v (Or.inl ⟨hv, rfl⟩) (hdA v hv))
      (fun v hv => hdeg B v (Or.inr ⟨hv, rfl⟩) (hdB v hv))
    have hJ'H : IsSys324 H A A₀ B B₀ ε₀ (E t) (F t) J' := hJ'.mono fun u v h => h.1
    have hnew : ∀ r < t, ∀ e ∈ J'.edges, e ∉ (J r).edges := by
      intro r hr e he her
      refine sys324_disjoint H hP (hE t htN) (hE r (by omega)) (hEdisj t htN r (by omega)
        (by omega)) hJ'H (hJ r hr) he her fun u v hn heq => ?_
      -- a new edge of `J'` avoids the earlier systems
      rcases hJ'.edges e he with ⟨p, hp, rfl⟩ | ⟨u', v', hn', rfl⟩
      · exact sym2_eq_cross_false hST hn.sides (hE t htN p hp).1 (hE t htN p hp).2 heq.symm
      · exact hn'.1.2 r hr her
    let J'' : ℕ → ExcSys V := fun s => if s = t then J' else J s
    have hJ''t : J'' t = J' := by simp only [J'', ↓reduceIte]
    have hJ''s : ∀ s < t, J'' s = J s := fun s hs => by
      simp only [J'', show s ≠ t by omega, ↓reduceIte]
    refine ⟨J'', fun s hs => ?_, fun s hs s' hs' hss e he he' => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | hs
      · rw [hJ''s s hs]; exact hJ s hs
      · rw [hs, hJ''t]; exact hJ'H
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | hs <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs' with hs' | hs'
      · rw [hJ''s s hs] at he; rw [hJ''s s' hs'] at he'; exact hdisj s hs s' hs' hss e he he'
      · rw [hJ''s s hs] at he; rw [hs', hJ''t] at he'; exact hnew s hs e he' he
      · rw [hs, hJ''t] at he; rw [hJ''s s' hs'] at he'; exact hnew s' hs' e he he'
      · exact hss (hs.trans hs'.symm)

end CKLOT
