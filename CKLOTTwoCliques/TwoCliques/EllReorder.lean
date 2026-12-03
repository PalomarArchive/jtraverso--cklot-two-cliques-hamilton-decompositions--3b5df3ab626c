/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.EllOrdered
public import OverfullWork.SinglePairFactorMerge

/-!
# Re-merging through one pair to visit prescribed vertices in order (CKLOT, Lemma 5.4.5)

`exists_ordered_pair_merge`: let `σ` be a permutation (a 1-factor, or a Hamilton cycle) all of
whose cycles meet `S`, and let `D` be a dense "pair" digraph on `S` (`i → j` meaning that the arc
`i → σ j` is available), from which the arcs of `H` (at most `k` per vertex) are forbidden. Then
the arcs of `σ` leaving `S` can be replaced by arcs of `D \ H` (`replacedSuccessor σ S M`) so that
the result is a single cycle visiting the prescribed vertices `x, marks` of `S` in this order.

This is Lemma 5.4.5 of the memoir in the single-pair format of PALOMAR-2026-11-22-000032's
`exists_single_pair_factor_merge`: each vertex `u ∈ S` is identified with the path of `σ` cut at
`S` ending at `u` (`exists_cut_paths_on_touched_cycles`), the auxiliary digraph on `S` is a robust
outexpander (`real_robust_of_rectangles_after_deletion`), and the ordered Hamilton cycle of
Theorem 5.1.2 (`exists_ordered_hamilton_threshold`) is expanded back.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedAbsorbingLadder
open scoped Classical

universe u

theorem map_sublist_flatMap_of_mem {α β : Type*} (g : α → β) (f : α → List β)
    (hg : ∀ w, g w ∈ f w) : ∀ l : List α, (l.map g).Sublist (l.flatMap f)
  | [] => List.Sublist.slnil
  | w :: l => by
    rw [List.map_cons, List.flatMap_cons]
    exact (List.singleton_sublist.mpr (hg w)).append (map_sublist_flatMap_of_mem g f hg l)

/-- **Lemma 5.4.5** (ordered merging through one pair). -/
theorem exists_ordered_pair_merge (d ε ν τ γ : ℝ) (hν : 0 < ν) (hν64 : ν ≤ 1 / 64)
    (hWidth : ε + ν ≤ τ) (hε : 0 ≤ ε) (hτγ : 64 * τ ≤ γ) (hγ : γ ≤ 1) (hd : 0 < d) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (σ : Equiv.Perm V) (S : Finset V)
      (D H : Digraph S) (k : ℕ), N ≤ S.card → H ≤ D →
      (∀ v, ∃ w ∈ S, σ.SameCycle v w) →
      (k : ℝ) + ν * (S.card : ℝ) ≤ d * τ * (S.card : ℝ) →
      γ * (S.card : ℝ) + (k : ℝ) ≤ d * (S.card : ℝ) →
      (∀ A B : Finset S, ε * (S.card : ℝ) ≤ (A.card : ℝ) →
        ε * (S.card : ℝ) ≤ (B.card : ℝ) →
        d * (A.card : ℝ) * (B.card : ℝ) ≤ (incidences D A B : ℝ)) →
      (∀ v, d * (S.card : ℝ) ≤ (inDegree D v : ℝ)) →
      (∀ v, d * (S.card : ℝ) ≤ (outDegree D v : ℝ)) →
      (∀ v, inDegree H v ≤ k ∧ outDegree H v ≤ k) →
      ∀ (x : S) (marks : List S), (x :: marks).Nodup →
        (marks.length : ℝ) ≤ ν ^ 3 * (S.card : ℝ) →
      ∃ M : Equiv.Perm S, (∀ i, (D \ H).Adj i (M i)) ∧
        ∃ T : List V, T.Nodup ∧ (∀ v, v ∈ T) ∧
          CycChain (fun u w => replacedSuccessor σ S M u = w) T ∧
          ((x :: marks).map Subtype.val).Sublist T := by
  have hντ : ν ≤ τ := by linarith
  obtain ⟨N, hN⟩ := OverfullWork.DirectedPrescribedVertexPath.exists_ordered_hamilton_threshold.{u}
    ν τ γ hν hν64 hντ hτγ hγ
  refine ⟨max N 1, ?_⟩
  intro V _ σ S D H k hn hHD hHit hCost hDeg hRect hIn hOut hLoss x marks hnd hcount
  have hc : (S.card : ℝ) = (Fintype.card S : ℝ) := by rw [Fintype.card_coe]
  rw [hc] at hCost hDeg hRect hIn hOut hcount
  have hn' : max N 1 ≤ Fintype.card S := by rw [Fintype.card_coe]; exact hn
  have hOrder : 0 < Fintype.card S := (le_max_right N 1).trans hn'
  obtain ⟨P, e, hEnds, hDis, hCover⟩ := exists_cut_paths_on_touched_cycles σ S
  -- the auxiliary digraph is a robust outexpander with linear semidegrees
  have hResI (v : S) : γ * (Fintype.card S : ℝ) ≤ (inDegree (D \ H) v : ℝ) := by
    have hPay : (inDegree (D \ H) v : ℝ) + (inDegree H v : ℝ) = (inDegree D v : ℝ) := by
      exact_mod_cast (residual_semidegrees D H hHD v).1
    have hL : (inDegree H v : ℝ) ≤ k := by exact_mod_cast (hLoss v).1
    linarith only [hPay, hL, hIn v, hDeg]
  have hResO (v : S) : γ * (Fintype.card S : ℝ) ≤ (outDegree (D \ H) v : ℝ) := by
    have hPay : (outDegree (D \ H) v : ℝ) + (outDegree H v : ℝ) = (outDegree D v : ℝ) := by
      exact_mod_cast (residual_semidegrees D H hHD v).2
    have hL : (outDegree H v : ℝ) ≤ k := by exact_mod_cast (hLoss v).2
    linarith only [hPay, hL, hOut v, hDeg]
  let A := reindexSources D e.symm
  let B := reindexSources H e.symm
  have hAB : B ≤ A := fun _ _ h => hHD h
  have hRectA (S' T' : Finset S) (hs : ε * (Fintype.card S : ℝ) ≤ (S'.card : ℝ))
      (ht : ε * (Fintype.card S : ℝ) ≤ (T'.card : ℝ)) :
      d * (S'.card : ℝ) * (T'.card : ℝ) ≤ (incidences A S' T' : ℝ) := by
    have h := hRect (S'.image e.symm) T' (by rwa [card_image_of_injective _ e.symm.injective]) ht
    rw [card_image_of_injective _ e.symm.injective] at h
    rw [show A = reindexSources D e.symm from rfl, reindexSources_incidences]
    convert h
  have hR := real_robust_of_rectangles_after_deletion A B k hAB d ε ν τ hd hε hν.le
    hWidth hCost hOrder hRectA (fun v => by
      simpa only [B, (reindexSources_semidegrees H e.symm v).1] using (hLoss v).1)
  have hs : reindexSources (D \ H) e.symm = A \ B := by
    ext x y
    rfl
  -- the ordered Hamilton cycle of the auxiliary digraph
  have hnd' : (e x :: marks.map e).Nodup := by
    rw [← List.map_cons]
    exact hnd.map e.injective
  obtain ⟨Tord, hND, hAll, hHead, hChain, hSub⟩ := hN (reindexSources (D \ H) e.symm)
    ((le_max_left _ _).trans hn') (hs ▸ hR)
    (fun v => by rw [(reindexSources_semidegrees (D \ H) e.symm v).1]; exact hResI v)
    (fun v => by rw [(reindexSources_semidegrees (D \ H) e.symm v).2]; exact hResO (e.symm v))
    (e x) (marks.map e) hnd' (by rw [List.length_map]; exact hcount)
  obtain ⟨T', rfl⟩ : ∃ T', Tord = e x :: T' := by
    cases Tord with
    | nil => simp at hHead
    | cons y T' =>
      have : y = e x := by simpa using hHead
      exact ⟨T', by rw [this]⟩
  have hcyc : CycChain (reindexSources (D \ H) e.symm).Adj (e x :: T') := by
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
  · have hmap : (x :: marks).map Subtype.val =
        (e x :: marks.map e).map fun j => (P (e.symm j)).target := by
      simp only [List.map_cons, List.map_map]
      congr 1
      · rw [Equiv.symm_apply_apply, (hEnds x).1]
      · apply List.map_congr_left
        intro y _
        simp only [Function.comp_apply, Equiv.symm_apply_apply, (hEnds y).1]
    rw [hmap]
    exact (hSub.map _).trans (map_sublist_flatMap_of_mem _ _
      (fun j => List.mem_of_getLast? (P (e.symm j)).route.2) _)

end CKLOT
