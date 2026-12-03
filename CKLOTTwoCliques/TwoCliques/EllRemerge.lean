/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.EllReorder
public import CKLOTTwoCliques.TwoCliques.MergeCycles

/-!
# Ordered merging through one sparse pair (Lemmas 5.4.4 and 5.4.5 in one step)

* `mem_block_of_first_hit`: in the decomposition of a 1-factor `σ` cut at `S` into paths
  (`exists_cut_paths_on_touched_cycles`), a vertex `v` whose first visit of `S` along `σ` is `y`
  lies on the path ending at `y`.
* `exists_ordered_cut_merge_of_robust_reserve`: the arcs of `σ` leaving `S` are replaced by arcs of
  a robust outexpander `D` on `S` so that the result is a single cycle which visits prescribed
  vertices `t₁, t₂, …` (given with their first hits `y₁, y₂, …` of `S`, pairwise distinct) in this
  order. The Hamilton cycle of the auxiliary digraph comes from the ordered Hamilton threshold of
  PALOMAR-2026-11-22-000032 (Theorem 5.1.2).
* `exists_ordered_merge_through_pair`: the same for a sparse superregular reserve `H'` (as in
  `exists_merge_through_pair`, via 000032's `kuhn_osthus_sparse_pair_expansion`).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedAbsorbingLadder
open scoped Classical

universe u

theorem route_iterate {V : Type*} (σ : Equiv.Perm V) (S : Set V) :
    ∀ (l : List V), l.IsChain (cutFactor σ S).Adj → ∀ t, l.getLast? = some t → ∀ v ∈ l,
      ∃ m, (σ^[m] v) = t ∧ ∀ i < m, (σ^[i] v) ∉ S
  | [], _, _, _, v, hv => by simp at hv
  | [a], _, t, ht, v, hv => by
    simp only [List.getLast?_singleton, Option.some.injEq] at ht
    rw [List.mem_singleton] at hv
    subst hv
    exact ⟨0, ht, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | a :: b :: l, h, t, ht, v, hv => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨ha, hab⟩ : a ∉ S ∧ σ a = b := h.1
    have ht' : (b :: l).getLast? = some t := by
      rw [List.getLast?_cons_cons] at ht
      exact ht
    obtain ⟨m, hm, hm'⟩ := route_iterate σ S (b :: l) h.2 t ht' b List.mem_cons_self
    rcases List.mem_cons.mp hv with rfl | hv
    · refine ⟨m + 1, ?_, fun i hi => ?_⟩
      · rw [Function.iterate_succ_apply, hab]
        exact hm
      · rcases i with _ | i
        · exact ha
        · rw [Function.iterate_succ_apply, hab]
          exact hm' i (by omega)
    · exact route_iterate σ S (b :: l) h.2 t ht' v hv

theorem mem_block_of_first_hit {V : Type*} [Fintype V] (σ : Equiv.Perm V) (S : Finset V)
    (P : S → PathRequest (cutFactor σ S)) (hEnds : ∀ i, (P i).target = i.val)
    (hCover : ∀ v, (∃ i, v ∈ (P i).vertices) ↔ touchesCut σ S v)
    {v : V} {y : S} {n : ℕ} (hn : (σ^[n] v) = y) (hnS : ∀ i < n, (σ^[i] v) ∉ S) :
    v ∈ (P y).vertices := by
  have ht : touchesCut σ S v :=
    ⟨y, y.2, ⟨n, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]; exact hn⟩⟩
  obtain ⟨y', hy'⟩ := (hCover v).mpr ht
  obtain ⟨m, hm, hm'⟩ := route_iterate σ (S : Set V) _ (P y').route.1 _ (P y').route.2 v hy'
  rw [hEnds] at hm
  rcases lt_trichotomy m n with h | h | h
  · exact ((hnS m h) (by rw [hm]; exact y'.2)).elim
  · subst h
    have : y' = y := Subtype.ext (hm.symm.trans hn)
    rw [← this]
    exact hy'
  · exact ((hm' n h) (by rw [hn]; exact y.2)).elim

/-- **Ordered merging through a robust reserve.** -/
theorem exists_ordered_cut_merge_of_robust_reserve (ν τ γ : ℝ) (hν : 0 < ν) (hν64 : ν ≤ 1 / 64)
    (hντ : ν ≤ τ) (hτγ : 64 * τ ≤ γ) (hγ : γ ≤ 1) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (σ : Equiv.Perm V) (S : Finset V) (D : Digraph S),
      N ≤ S.card → IsRealRobust D ν τ →
      (∀ v, γ * (S.card : ℝ) ≤ (inDegree D v : ℝ)) →
      (∀ v, γ * (S.card : ℝ) ≤ (outDegree D v : ℝ)) →
      (∀ v, ∃ w ∈ S, σ.SameCycle v w) →
      ∀ ps : List (V × S), (ps.map Prod.snd).Nodup →
      (ps.length : ℝ) ≤ ν ^ 3 * (S.card : ℝ) →
      (∀ p ∈ ps, ∃ n, (σ^[n] p.1) = p.2 ∧ ∀ i < n, (σ^[i] p.1) ∉ S) →
      ∃ M : Equiv.Perm S, (∀ x, D.Adj x (M x)) ∧
        ∃ T : List V, T.Nodup ∧ (∀ v, v ∈ T) ∧
          CycChain (fun u w => replacedSuccessor σ S M u = w) T ∧
          (ps.map Prod.fst).Sublist T := by
  obtain ⟨N, hN⟩ := OverfullWork.DirectedPrescribedVertexPath.exists_ordered_hamilton_threshold.{u}
    ν τ γ hν hν64 hντ hτγ hγ
  refine ⟨max N 1, ?_⟩
  intro V _ σ S D hn hRob hIn hOut hHit ps hps hlen hfirst
  have hn' : max N 1 ≤ Fintype.card S := by rw [Fintype.card_coe]; exact hn
  have hS0 : 0 < Fintype.card S := (le_max_right N 1).trans hn'
  obtain ⟨x0⟩ : Nonempty S := Fintype.card_pos_iff.mp hS0
  obtain ⟨P, e, hEnds, hDis, hCover⟩ := exists_cut_paths_on_touched_cycles σ S
  -- the marks
  obtain ⟨x, marks, hnd, hsubm, hlenm⟩ : ∃ (x : S) (marks : List S), (x :: marks).Nodup ∧
      (ps.map Prod.snd).Sublist (x :: marks) ∧ marks.length ≤ ps.length := by
    rcases ps with _ | ⟨p, ps'⟩
    · exact ⟨x0, [], by simp, by simp, by simp⟩
    · exact ⟨p.2, ps'.map Prod.snd, hps, List.Sublist.refl _, by simp⟩
  have hnd' : (e x :: marks.map e).Nodup := by
    rw [← List.map_cons]
    exact hnd.map e.injective
  have hcount : ((marks.map e).length : ℝ) ≤ ν ^ 3 * (Fintype.card S : ℝ) := by
    rw [List.length_map, Fintype.card_coe]
    exact (Nat.cast_le.mpr hlenm).trans hlen
  obtain ⟨Tord, hND, hAll, hHead, hChain, hSub⟩ := hN (reindexSources D e.symm)
    ((le_max_left _ _).trans hn') (reindexSources_real_robust D e.symm ν τ hRob)
    (fun v => by
      simpa only [Fintype.card_coe, (reindexSources_semidegrees D e.symm v).1] using hIn v)
    (fun v => by
      simpa only [Fintype.card_coe, (reindexSources_semidegrees D e.symm v).2] using
        hOut (e.symm v))
    (e x) (marks.map e) hnd' hcount
  obtain ⟨T', rfl⟩ : ∃ T', Tord = e x :: T' := by
    cases Tord with
    | nil => simp at hHead
    | cons y T' =>
      have : y = e x := by simpa using hHead
      exact ⟨T', by rw [this]⟩
  have hcyc : CycChain (reindexSources D e.symm).Adj (e x :: T') := by
    unfold CycChain
    exact hChain
  obtain ⟨g, -, hg, hgc⟩ := exists_perm_of_cycChain hND hAll hcyc
  set M : Equiv.Perm S := e.trans g with hM
  have hMapp : ∀ i, M i = g (e i) := fun i => rfl
  refine ⟨M, fun i => ?_, ?_⟩
  · have := hg (e i)
    simpa [reindexSources, hMapp] using this
  -- expanding the auxiliary cycle
  let Rd : Digraph V := ⟨fun u w => replacedSuccessor σ S M u = w⟩
  have hcut : ∀ u w, (cutFactor σ (S : Set V)).Adj u w → Rd.Adj u w := fun u w h =>
    (replaceCutMatching_adj_iff σ S M u w).mp (Or.inl h)
  have hgc' : ((e x :: T') ++ [e x]).IsChain (fun i j => g i = j) := by
    unfold CycChain at hgc
    exact hgc
  have hOrd : ((e x :: T') ++ [e x]).IsChain
      (fun i j => Rd.Adj (P (e.symm i)).target (P (e.symm j)).source) := by
    refine hgc'.imp fun i j h => ?_
    rw [(hEnds _).1, (hEnds _).2, Equiv.apply_symm_apply]
    refine (replaceCutMatching_adj_iff σ S M _ _).mp (Or.inr ⟨e.symm i, rfl, ?_⟩)
    rw [hMapp, Equiv.apply_symm_apply, h]
  have hchain := OverfullWork.DirectedReserveStitching.chain_of_blocks Rd
    (fun j => (P (e.symm j)).vertices) (fun j => (P (e.symm j)).source)
    (fun j => (P (e.symm j)).target) (fun _ => rfl) (fun j => (P (e.symm j)).route.2)
    (fun j => (P (e.symm j)).route.1.imp fun u w h => hcut u w h) (e x) (e x :: T') hOrd
  have hEnds1 : ∀ i, (P i).target = i.val := fun i => (hEnds i).1
  -- the choice of a vertex of every block: the prescribed vertex if there is one
  let gv : S → V := fun j =>
    if h : ∃ p ∈ ps, e p.2 = j then (Classical.choose h).1 else (P (e.symm j)).target
  have hgv_mem : ∀ j, gv j ∈ (P (e.symm j)).vertices := by
    intro j
    by_cases h : ∃ p ∈ ps, e p.2 = j
    · have hc := Classical.choose_spec h
      simp only [gv, dif_pos h]
      obtain ⟨n, hn1, hn2⟩ := hfirst _ hc.1
      have hj : e.symm j = (Classical.choose h).2 := by
        rw [Equiv.symm_apply_eq]
        exact hc.2.symm
      rw [hj]
      exact mem_block_of_first_hit σ S P hEnds1 hCover hn1 hn2
    · simp only [gv, dif_neg h]
      exact List.mem_of_getLast? (P (e.symm j)).route.2
  have hgv_ps : ∀ p ∈ ps, gv (e p.2) = p.1 := by
    intro p hp
    have h : ∃ p' ∈ ps, e p'.2 = e p.2 := ⟨p, hp, rfl⟩
    have hc := Classical.choose_spec h
    simp only [gv, dif_pos h]
    have h2 : (Classical.choose h).2 = p.2 := e.injective hc.2
    rw [List.inj_on_of_nodup_map hps hc.1 hp h2]
  refine ⟨(e x :: T').flatMap fun j => (P (e.symm j)).vertices,
    List.nodup_flatMap.mpr ⟨fun j _ => (P (e.symm j)).simple,
      hND.imp fun h => hDis _ _ fun h' => h (e.symm.injective h')⟩, fun v => ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := (hCover v).mpr (hHit v)
    refine List.mem_flatMap.mpr ⟨e i, hAll _, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact hi
  · unfold CycChain
    have htake : ((e x :: T').flatMap fun j => (P (e.symm j)).vertices).take 1 =
        [(P (e.symm (e x))).source] := by
      simp [List.flatMap_cons, PathRequest.vertices]
    rw [htake]
    exact hchain
  · have hmap : ps.map Prod.fst = ((ps.map Prod.snd).map e).map gv := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p hp => (hgv_ps p hp).symm
    rw [hmap]
    have h1 : ((ps.map Prod.snd).map e).Sublist (e x :: T') := by
      refine (hsubm.map e).trans ?_
      rw [List.map_cons]
      exact hSub
    exact (h1.map gv).trans (map_sublist_flatMap_of_mem gv _ hgv_mem _)

/-- **Ordered merging through a sparse superregular reserve** (in the format of
`exists_merge_through_pair`): the merged permutation is a single cycle visiting the prescribed
vertices `ps.map Prod.fst` in this order. -/
theorem exists_ordered_merge_through_pair (d ε μ ζ ν τ γ : ℝ) (hd : 0 < d) (hε : 0 < ε)
    (hε1 : ε < 1) (hμ : 0 < μ) (hζ : 0 < ζ) (hν : 0 < ν) (hν64 : ν ≤ 1 / 64) (hτ : 2 * ν ≤ τ)
    (hτγ : 64 * τ ≤ γ) (hγ : γ ≤ 1) (hGamma : γ ≤ ζ * d)
    (hScale : 160 * ε ≤ (ζ * μ) ^ 2)
    (hDiscard : 8 * ν ≤ τ * (ζ * d) ^ 2) (hνDensity : ν < (1 - ε) * d * ε) :
    ∃ N : ℕ, ∀ {X : Type u} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) (S : Finset X)
      (H' : X → X → Prop),
      (∀ x, ∃ w ∈ S, σ.SameCycle x w) →
      N ≤ #S → (16 : ℝ) * #S ≤ (ζ * d * #S) ^ 2 →
      (∀ v : S, ζ * d * (#S : ℝ) ≤ (inDegree (⟨fun a b => H' a (σ b)⟩ : Digraph S) v : ℝ)) →
      (∀ v : S, ζ * d * (#S : ℝ) ≤ (outDegree (⟨fun a b => H' a (σ b)⟩ : Digraph S) v : ℝ)) →
      (∀ x y : S, x ≠ y → (commonInNeighbours (⟨fun a b => H' a (σ b)⟩ : Digraph S) x y : ℝ) ≤
        (d / μ) ^ 2 * #S) →
      (∀ x y : S, x ≠ y → (commonInNeighbours (reverseArcs (⟨fun a b => H' a (σ b)⟩ : Digraph S))
        x y : ℝ) ≤ (d / μ) ^ 2 * #S) →
      (∀ A B : Finset S, ε * (#S : ℝ) ≤ (#A : ℝ) → ε * (#S : ℝ) ≤ (#B : ℝ) →
        (1 - ε) * d * (#A : ℝ) * (#B : ℝ) ≤
          (incidences (⟨fun a b => H' a (σ b)⟩ : Digraph S) A B : ℝ)) →
      ∀ ps : List (X × S), (ps.map Prod.snd).Nodup →
      (ps.length : ℝ) ≤ ν ^ 3 * (#S : ℝ) →
      (∀ p ∈ ps, ∃ n, (σ^[n] p.1) = p.2 ∧ ∀ i < n, (σ^[i] p.1) ∉ S) →
      ∃ τ' : Equiv.Perm X, (∀ x y, τ'.SameCycle x y) ∧ (∀ x ∉ S, τ' x = σ x) ∧
        (∀ x ∈ S, H' x (τ' x)) ∧
        ∃ T : List X, T.Nodup ∧ (∀ v, v ∈ T) ∧ CycChain (fun u w => τ' u = w) T ∧
          (ps.map Prod.fst).Sublist T := by
  have hντ : ν ≤ τ := by linarith
  obtain ⟨N, hN⟩ := exists_ordered_cut_merge_of_robust_reserve.{u} ν τ γ hν hν64 hντ hτγ hγ
  refine ⟨max 1 N, ?_⟩
  intro X _ _ σ S H' hall hn hdiag hin hout hcI hcO hreg ps hps hlen hfirst
  let D : Digraph S := ⟨fun a b => H' a (σ b)⟩
  have hS : 0 < S.card := (le_max_left _ _).trans hn
  have hRob : IsRealRobust D ν τ := by
    apply kuhn_osthus_sparse_pair_expansion D d ε μ ζ ν τ
      (by simpa only [Fintype.card_coe] using hS) hd hε hε1 hμ hζ hν hτ hScale
      (by simpa only [Fintype.card_coe] using hdiag) hDiscard hνDensity
    · simpa only [Fintype.card_coe] using hin
    · simpa only [Fintype.card_coe] using hout
    · simpa only [Fintype.card_coe] using hcI
    · simpa only [Fintype.card_coe] using hcO
    · simpa only [Fintype.card_coe] using hreg
  obtain ⟨M, hM, T, hT1, hT2, hT3, hT4⟩ := hN σ S D ((le_max_right _ _).trans hn) hRob
    (fun v => (mul_le_mul_of_nonneg_right hGamma (Nat.cast_nonneg _)).trans (hin v))
    (fun v => (mul_le_mul_of_nonneg_right hGamma (Nat.cast_nonneg _)).trans (hout v))
    hall ps hps hlen hfirst
  have hsame : ∀ x y, (replacedSuccessor σ S M).SameCycle x y := by
    intro x y
    rcases T with _ | ⟨z, T''⟩
    · exact absurd (hT2 x) (by simp)
    · exact sameCycle_of_hasSpanningCycle ⟨z :: T'', z, hT1, hT2, rfl, hT3⟩ x y
  refine ⟨replacedSuccessor σ S M, hsame, fun x hx => ?_, fun x hx => ?_, T, hT1, hT2, hT3, hT4⟩
  · rw [replacedSuccessor, Equiv.trans_apply]
    congr 1
    convert Equiv.Perm.ofSubtype_apply_of_not_mem M hx
  · rw [replacedSuccessor, Equiv.trans_apply]
    convert hM ⟨x, hx⟩ using 2
    convert Equiv.Perm.ofSubtype_apply_of_mem M hx

end CKLOT
