/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.NonCrit16
public import CKLOTTwoCliques.TwoCliques.NonCrit6

/-!
# Lemma 2.7.3: the non-critical case with `e(A', B') ≥ D` (CKLOT, §3.2.5)

`lemma_2_7_3_core` (**Lemma 3.2.6 + proof of Lemma 2.7.3**): the exceptional graph
`G* = G - G[A] - G[B] - G₀` (given as `Gs`) decomposes into `K² L = (D - p)/2` edge-disjoint
Hamilton exceptional systems `J i i' s` (`s < L`, `L = L₁ + r`), whose paths are paths of `G*`,
such that for every `(i, i')` the systems `J i i' s` with `s < L₁` are `(i, i')`-localized, and
those with `s < t` have `ℓ = 1` (two `A'B'`-edges).

Steps: Lemma 3.2.1 (`lemma_3_2_1`) gives the slices and their pair sets; in every slice
`slice_systems` (Lemmas 3.2.3 and 3.2.4) gives `L` candidates, the first `L₁` of them extended to
localized systems; the remaining `K² r` candidates are extended by Lemma 3.2.5 (`lemma_3_2_5`)
with the unused own-side edges.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1000000 in
/-- **Lemma 2.7.3** (in terms of the exceptional graph `Gs = G*`; see the module docstring). -/
theorem lemma_2_7_3_core {G Gs : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Gs.Adj]
    {K m D p L L₁ r t θ Δ₀ δ η c₀ c₂ : ℕ} {ε₀ ε Smax : ℝ} {A₀ B₀ : Finset V}
    {Acl Bcl : Fin K → Finset V}
    (hK : 0 < K) (hS : IsExcScheme Gs K m ε₀ ε A₀ B₀ Acl Bcl)
    (hA₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ A₀ ∧ v ∈ A₀))
    (hB₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ B₀ ∧ v ∈ B₀))
    (hPG : #(pairs G (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)ᶜ) ≤
      #(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) + p)
    (hDle : D ≤ #(pairs G (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)ᶜ))
    (hdeg : ∀ v, edgeDeg (pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) v ≤
      crossDeg G (A₀ ∪ clusterUnion Acl) v)
    (hΔ : ∀ v, 2 * crossDeg G (A₀ ∪ clusterUnion Acl) v ≤ D)
    (hnc : ¬ IsCritical G (A₀ ∪ clusterUnion Acl) D)
    (hGA : ∀ w ∈ A₀, neighboursIn Gs (clusterUnion Acl) w +
      edgeDeg (pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) w = 2 * K ^ 2 * L)
    (hGB : ∀ w ∈ B₀, neighboursIn Gs (clusterUnion Bcl) w +
      edgeDeg (pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) w = 2 * K ^ 2 * L)
    (hev : Even #(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)))
    (hDL : D = p + 2 * K ^ 2 * L)
    (hεn : 4 * (K : ℝ) ^ 2 ≤ ε * Fintype.card V) (hε₀ : 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε ^ 2)
    (hε4 : 4 * ε < 1) (hδ : 4 * ε * Fintype.card V / K ^ 2 ≤ δ)
    (hLn : 2 * (K : ℝ) ^ 2 * L ≤ (1 - 4 * ε) * Fintype.card V)
    (hΔ₀ : ((D : ℝ) / 2 + 2 * ε * Fintype.card V) / K ^ 2 + #(A₀ ∪ B₀) + δ + 1 ≤ Δ₀)
    (hθ4 : 2 * L + 4 * (#(A₀ ∪ B₀) + 1) ≤ 4 * θ)
    (hSmax1 : (Fintype.card V : ℝ) ≤ Smax)
    (hSmax2 : (K : ℝ) ^ 2 * (2 * L + 3 * Δ₀ + 3 + K ^ 2 * (δ + 1)) ≤ (1 - 4 * ε) * Smax)
    (hθD : 11 * (D : ℝ) + 80 * ε * Fintype.card V + 40 * K ^ 2 * (#(A₀ ∪ B₀) + δ + 2) ≤
      40 * K ^ 2 * θ)
    (hD8 : 160 * ε * Smax + 40 * (K : ℝ) ^ 4 * (δ + 1) + 80 ≤ D)
    (hη : (#(A₀ ∪ B₀) + 4 * ε * Fintype.card V) / K ^ 2 + K ^ 2 * (δ + 1) ≤ η)
    (hε₀0 : 0 ≤ ε₀) (hε₀64 : ε₀ ≤ 1 / 64) (hc₀ : ε₀ * Fintype.card V ≤ c₀)
    (hθ : #(A₀ ∪ B₀) + 1 ≤ θ) (hc₀θ : c₀ ≤ θ)
    (hcap : Δ₀ + θ + 4 * c₀ + 2 * (t + r) ≤ 2 * L + 4)
    (hcount : 3 * (θ + 1) + 2 * (t + r) ≤ 2 * L)
    (hsize : (((#(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) + (θ + 1)) /
      (θ + 1) + 2 * #(A₀ ∪ B₀) : ℕ) : ℝ) ≤ √ε₀ * Fintype.card V / 2)
    (hL : L = L₁ + r) (htr : t + r ≤ L) (hδr : δ + 1 ≤ r)
    (hr : √ε₀ * Fintype.card V + η + (δ + 1) ≤ r)
    (hc₂ : 4 * #(A₀ ∪ B₀) + √ε₀ * Fintype.card V ≤ c₂)
    (hm : 2 * (#(A₀ ∪ B₀) + c₀) + (c₂ + 2 * #(A₀ ∪ B₀)) + K * K * (r + (δ + 1)) <
      2 * (K * K * r)) :
    ∃ J : Fin K → Fin K → ℕ → ExcSys V,
      (∀ i i', ∀ s < L, IsHES (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ ε₀
          (Fintype.card V) (J i i' s) ∧
        ∀ q ∈ (J i i' s).paths, Link Gs.Adj q.src q.inner q.tgt) ∧
      (∀ i i' j j', ∀ s < L, ∀ s' < L, (i, i', s) ≠ (j, j', s') →
        ∀ e ∈ (J i i' s).edges, e ∉ (J j j' s').edges) ∧
      (∀ u v, Gs.Adj u v → ∃ i i', ∃ s < L, s(u, v) ∈ (J i i' s).edges) ∧
      (∀ i i', ∀ s < L₁, (J i i' s).IsLocalized A₀ B₀ (Acl i) (Bcl i')) ∧
      (∀ i i', ∀ s < t, (J i i' s).ℓ = 1) ∧
      (∀ i i', ∀ s < t,
        ∃ p q : V × V, p ≠ q ∧ p.1 ∈ A₀ ∪ clusterUnion Acl ∧ p.2 ∈ B₀ ∪ clusterUnion Bcl ∧
          q.1 ∈ A₀ ∪ clusterUnion Acl ∧ q.2 ∈ B₀ ∪ clusterUnion Bcl ∧
          s(p.1, p.2) ∈ (J i i' s).edges ∧ s(q.1, q.2) ∈ (J i i' s).edges ∧
          ∀ a ∈ A₀ ∪ clusterUnion Acl, ∀ b ∈ B₀ ∪ clusterUnion Bcl,
            s(a, b) ∈ (J i i' s).edges → (a, b) = p ∨ (a, b) = q) := by
  classical
  set n := Fintype.card V with hn
  set A := clusterUnion Acl with hAdef
  set B := clusterUnion Bcl with hBdef
  set V₀ := A₀ ∪ B₀ with hV₀def
  set P := pairs Gs (A₀ ∪ A) (B₀ ∪ B) with hPdef
  have hPart := hS.partition
  have hST : Disjoint (A₀ ∪ A) (B₀ ∪ B) := partition_disjoint hPart
  have hAA₀ : Disjoint A A₀ := disjoint_left.mpr fun v h h' => by
    obtain ⟨j, hj⟩ := mem_clusterUnion.mp h
    exact disjoint_left.mp (hPart.disj_A_exc j) hj (mem_union_left _ h')
  have hBB₀ : Disjoint B B₀ := disjoint_left.mpr fun v h h' => by
    obtain ⟨j, hj⟩ := mem_clusterUnion.mp h
    exact disjoint_left.mp (hPart.disj_B_exc j) hj (mem_union_right _ h')
  have hParts : IsParts A A₀ B B₀ :=
    ⟨hAA₀, disjoint_left.mpr fun v h h' => disjoint_left.mp hST (mem_union_right _ h)
        (mem_union_right _ h'),
      disjoint_left.mpr fun v h h' => disjoint_left.mp hST (mem_union_right _ h)
        (mem_union_left _ h'),
      disjoint_left.mpr fun v h h' => disjoint_left.mp hST (mem_union_left _ h)
        (mem_union_right _ h'),
      hPart.disj_exc, hBB₀⟩
  have hSTP := hParts.ST
  have hV₀ : ((A₀ ∪ B₀).card : ℝ) ≤ ε₀ * n := hPart.card_exc
  have hPmem : ∀ q ∈ P, q.1 ∈ A ∪ A₀ ∧ q.2 ∈ B ∪ B₀ ∧ Gs.Adj q.1 q.2 := by
    intro q hq
    simp only [hPdef, pairs, mem_filter, mem_univ, true_and] at hq
    exact ⟨by rw [union_comm]; exact hq.1, by rw [union_comm]; exact hq.2.1, hq.2.2⟩
  -- cluster degrees in `P`
  have hPclu : ∀ x ∈ A ∪ B, edgeDeg P x ≤ c₀ := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · rw [edgeDeg_pairs_left _ hST (mem_union_right _ h)]
      have := hS.fewA x h
      have h2 : ((neighboursIn Gs (B₀ ∪ B) x : ℕ) : ℝ) < c₀ := by linarith
      exact_mod_cast h2.le
    · rw [edgeDeg_pairs_right _ hST (mem_union_right _ h)]
      have := hS.fewB x h
      have h2 : ((neighboursIn Gs (A₀ ∪ A) x : ℕ) : ℝ) < c₀ := by linarith
      exact_mod_cast h2.le
  -- Lemma 3.2.1
  have hV₀deg : ∀ v ∈ A₀ ∪ B₀, 2 * K ^ 2 * L ≤ neighboursIn Gs A v + neighboursIn Gs B v +
      #(A₀ ∪ B₀) := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · have e1 := hGA v h
      rw [edgeDeg_pairs_left _ hST (mem_union_left _ h),
        neighboursIn_union_of_disjoint _ hBB₀.symm] at e1
      have := (DenseHamDecomp.neighboursIn_le_card Gs B₀ v).trans
        (card_le_card (subset_union_right : B₀ ⊆ A₀ ∪ B₀))
      omega
    · have e1 := hGB v h
      rw [edgeDeg_pairs_right _ hST (mem_union_left _ h),
        neighboursIn_union_of_disjoint _ hAA₀.symm] at e1
      have := (DenseHamDecomp.neighboursIn_le_card Gs A₀ v).trans
        (card_le_card (subset_union_left : A₀ ⊆ A₀ ∪ B₀))
      omega
  obtain ⟨sl, κ₁, hsym, hloc, hb36, hb4, hb2, hb5A, hb5B⟩ := lemma_3_2_1 hK hS hA₀ hB₀ hPG
    hDle hdeg hΔ hnc hV₀deg hev hDL hεn hε₀ hε4 hδ hLn hΔ₀ hθ4 hSmax1 hSmax2 hθD hD8 hη
  -- Steps 2 and 3 in every slice
  have hslices : ∀ i i' : Fin K, ∃ (C : ℕ → Finset (V × V)) (F : ℕ → ExcCand V)
      (J : ℕ → ExcSys V),
      (∀ j < L, C j ⊆ P.filter fun q => κ₁ q = (i, i')) ∧
      (∀ q ∈ P.filter (fun q => κ₁ q = (i, i')), ∃ j < L, q ∈ C j) ∧
      (∀ j < L, ∀ j' < L, j ≠ j' → ∀ q ∈ C j, q ∉ C j') ∧
      (∀ j < L, IsESC A A₀ B B₀ ε₀ n (F j) ∧ 0 < (F j).ℓ) ∧
      (∀ j < L, ∀ e, (∃ l ∈ (F j).paths, e ∈ pathEdges l) ↔ ∃ q ∈ C j, e = s(q.1, q.2)) ∧
      (∀ j < L, ∀ l ∈ (F j).paths, l.IsChain fun u v => (u, v) ∈ C j ∨ (v, u) ∈ C j) ∧
      (∀ j < L₁, ∀ q ∈ C j, sl q.1 q.2 = (i, i')) ∧ (∀ j < t, (F j).ℓ = 1) ∧
      (∀ v ∈ A₀ ∪ B₀, ∑ j ∈ Ico L₁ L, edgeDeg (C j) v ≤ r + (δ + 1)) ∧
      (∀ j < L₁, IsSys324 (sliceGraph Gs sl i i') A A₀ B B₀ ε₀ (C j) (F j) (J j)) ∧
      (∀ j < L₁, ∀ j' < L₁, j ≠ j' → ∀ e ∈ (J j).edges, e ∉ (J j').edges) ∧
      (∀ j < t, #(C j) = 2) := by
    intro i i'
    have hXsub : P.filter (fun q => κ₁ q = (i, i')) ⊆ P := filter_subset _ _
    refine slice_systems hParts hε₀0 hε₀64 hV₀ (sliceGraph Gs sl i i')
      (fun q hq => ⟨(hPmem q (hXsub hq)).1, (hPmem q (hXsub hq)).2.1⟩)
      (fun q => sl q.1 q.2 = (i, i')) hL htr ?_ hδr (hb36 (i, i')).1
      (fun x hx => (edgeDeg_mono hXsub x).trans (hPclu x hx)) hθ hc₀θ
      (fun v hv => by
        have h4 : edgeDeg (P.filter fun q => κ₁ q = (i, i')) v ≤ Δ₀ := hb4 (i, i') v hv
        omega) hcount (hb36 (i, i')).2 ?_
      (hb5A i i') (hb5B i i') (by push_cast; exact hr)
    · rw [filter_filter]; exact hb2 (i, i')
    · refine le_trans ?_ hsize
      have h1 : #(P.filter fun q => κ₁ q = (i, i')) ≤ #P := card_le_card hXsub
      have h2 := Nat.div_le_div_right (c := θ + 1) (by omega :
        #(P.filter fun q => κ₁ q = (i, i')) + (θ + 1) ≤ #P + (θ + 1))
      exact_mod_cast (by omega : (#(P.filter fun q => κ₁ q = (i, i')) + (θ + 1)) / (θ + 1) +
        2 * #V₀ ≤ (#P + (θ + 1)) / (θ + 1) + 2 * #V₀)
  choose C F J3 hC using hslices
  have hCX : ∀ i i', ∀ j < L, C i i' j ⊆ P.filter fun q => κ₁ q = (i, i') :=
    fun i i' => (hC i i').1
  have hCcov : ∀ i i', ∀ q ∈ P.filter (fun q => κ₁ q = (i, i')), ∃ j < L, q ∈ C i i' j :=
    fun i i' => (hC i i').2.1
  have hCdisj : ∀ i i', ∀ j < L, ∀ j' < L, j ≠ j' → ∀ q ∈ C i i' j, q ∉ C i i' j' :=
    fun i i' => (hC i i').2.2.1
  have hFj : ∀ i i', ∀ j < L, IsESC A A₀ B B₀ ε₀ n (F i i' j) ∧ 0 < (F i i' j).ℓ :=
    fun i i' => (hC i i').2.2.2.1
  have hFE : ∀ i i', ∀ j < L, ∀ e, (∃ l ∈ (F i i' j).paths, e ∈ pathEdges l) ↔
      ∃ q ∈ C i i' j, e = s(q.1, q.2) := fun i i' => (hC i i').2.2.2.2.1
  have hch : ∀ i i', ∀ j < L, ∀ l ∈ (F i i' j).paths,
      l.IsChain fun u v => (u, v) ∈ C i i' j ∨ (v, u) ∈ C i i' j :=
    fun i i' => (hC i i').2.2.2.2.2.1
  have hCloc : ∀ i i', ∀ j < L₁, ∀ q ∈ C i i' j, sl q.1 q.2 = (i, i') :=
    fun i i' => (hC i i').2.2.2.2.2.2.1
  have hℓ1 : ∀ i i', ∀ j < t, (F i i' j).ℓ = 1 := fun i i' => (hC i i').2.2.2.2.2.2.2.1
  have hlast : ∀ i i', ∀ v ∈ A₀ ∪ B₀, ∑ j ∈ Ico L₁ L, edgeDeg (C i i' j) v ≤ r + (δ + 1) :=
    fun i i' => (hC i i').2.2.2.2.2.2.2.2.1
  have hJ : ∀ i i', ∀ j < L₁,
      IsSys324 (sliceGraph Gs sl i i') A A₀ B B₀ ε₀ (C i i' j) (F i i' j) (J3 i i' j) :=
    fun i i' => (hC i i').2.2.2.2.2.2.2.2.2.1
  have hJd : ∀ i i', ∀ j < L₁, ∀ j' < L₁, j ≠ j' → ∀ e ∈ (J3 i i' j).edges,
      e ∉ (J3 i i' j').edges := fun i i' => (hC i i').2.2.2.2.2.2.2.2.2.2.1
  have hC2 : ∀ i i', ∀ j < t, #(C i i' j) = 2 := fun i i' => (hC i i').2.2.2.2.2.2.2.2.2.2.2
  have hL₁L : L₁ ≤ L := by omega
  have hCP : ∀ i i', ∀ j < L, ∀ q ∈ C i i' j, q ∈ P ∧ κ₁ q = (i, i') :=
    fun i i' j hj q hq => mem_filter.mp (hCX i i' j hj hq)
  have hCE : ∀ i i', ∀ j < L, ∀ q ∈ C i i' j, q.1 ∈ A ∪ A₀ ∧ q.2 ∈ B ∪ B₀ :=
    fun i i' j hj q hq => ⟨(hPmem q (hCP i i' j hj q hq).1).1, (hPmem q (hCP i i' j hj q hq).1).2.1⟩
  -- pair sets of different candidates are disjoint
  have hCall : ∀ i i' k k', ∀ j < L, ∀ j' < L, (i, i', j) ≠ (k, k', j') →
      ∀ q ∈ C i i' j, q ∉ C k k' j' := by
    intro i i' k k' j hj j' hj' hne q hq hq'
    have h1 := (hCP i i' j hj q hq).2
    have h2 := (hCP k k' j' hj' q hq').2
    rw [h1] at h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact hCdisj i i' j hj j' hj' (fun h => hne (by rw [h])) q hq hq'
  have horient : ∀ q q' : V × V, q.1 ∈ A ∪ A₀ → q'.2 ∈ B ∪ B₀ →
      s(q.1, q.2) = s(q'.1, q'.2) → q = q' := by
    intro q q' h1 h2 h
    rcases Sym2.eq_iff.mp h with ⟨e1, e2⟩ | ⟨e1, _⟩
    · exact Prod.ext e1 e2
    · exact absurd (e1 ▸ h2) (disjoint_left.mp hSTP h1)
  -- the localized systems of all slices are edge-disjoint
  have hJ3d : ∀ i i' k k', ∀ j < L₁, ∀ j' < L₁, (i, i', j) ≠ (k, k', j') →
      ∀ e ∈ (J3 i i' j).edges, e ∉ (J3 k k' j').edges := by
    intro i i' k k' j hj j' hj' hne e he he'
    by_cases hσ : (i, i') = (k, k')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hσ
      exact hJd i i' j hj j' hj' (fun h => hne (by rw [h])) e he he'
    rcases (hJ i i' j hj).edges e he with ⟨q, hq, rfl⟩ | ⟨u, v, hn, rfl⟩ <;>
      rcases (hJ k k' j' hj').edges _ he' with ⟨q', hq', heq⟩ | ⟨u', v', hn', heq⟩
    · have := horient q q' (hCE i i' j (by omega) q hq).1 (hCE k k' j' (by omega) q' hq').2 heq
      subst this
      exact hσ ((hCP i i' j (by omega) q hq).2.symm.trans (hCP k k' j' (by omega) q hq').2)
    · exact sym2_eq_cross_false hSTP hn'.sides (hCE i i' j (by omega) q hq).1
        (hCE i i' j (by omega) q hq).2 heq.symm
    · exact sym2_eq_cross_false hSTP hn.sides (hCE k k' j' (by omega) q' hq').1
        (hCE k k' j' (by omega) q' hq').2 heq
    · have a := hn.1
      have b := hn'.1
      simp only [sliceGraph_adj] at a b
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hσ (a.2.1.symm.trans b.2.1)
      · exact hσ (a.2.1.symm.trans b.2.2)
  -- Step 4: the remaining candidates
  have hr0 : 0 < r := by omega
  let dec : ℕ → (Fin K × Fin K) × Fin r := fun t' =>
    if h : t' < K * K * r then (encodeR K r).symm ⟨t', h⟩ else ((⟨0, hK⟩, ⟨0, hK⟩), ⟨0, hr0⟩)
  have hdec : ∀ x, dec (encodeR K r x) = x := by
    intro x
    simp only [dec, (encodeR K r x).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  have henc : ∀ t' < K * K * r, ((encodeR K r (dec t') : Fin _) : ℕ) = t' := by
    intro t' h
    simp only [dec, h, ↓reduceDIte, Equiv.apply_symm_apply]
  have hj4 : ∀ t', L₁ + ((dec t').2 : ℕ) < L := fun t' => by
    have := (dec t').2.isLt; omega
  let F4 : ℕ → ExcCand V := fun t' => F (dec t').1.1 (dec t').1.2 (L₁ + (dec t').2)
  let E4 : ℕ → Finset (V × V) := fun t' => C (dec t').1.1 (dec t').1.2 (L₁ + (dec t').2)
  set R := (pairs Gs A₀ A ∪ pairs Gs B₀ B).filter
    (fun q => ∀ i i', ∀ j < L₁, s(q.1, q.2) ∉ (J3 i i' j).edges) with hRdef
  have hRmem : ∀ q ∈ R, ((q.1 ∈ A₀ ∧ q.2 ∈ A) ∨ (q.1 ∈ B₀ ∧ q.2 ∈ B)) ∧ Gs.Adj q.1 q.2 := by
    intro q hq
    have := (mem_filter.mp hq).1
    simp only [mem_union, pairs, mem_filter, mem_univ, true_and] at this
    rcases this with h | h
    · exact ⟨Or.inl ⟨h.1, h.2.1⟩, h.2.2⟩
    · exact ⟨Or.inr ⟨h.1, h.2.1⟩, h.2.2⟩
  have hE4disj : ∀ s < K * K * r, ∀ t' < K * K * r, s ≠ t' → ∀ q ∈ E4 s, q ∉ E4 t' := by
    intro s hs t' ht hst q hq hq'
    refine hCall _ _ _ _ _ (hj4 s) _ (hj4 t') (fun h => hst ?_) q hq hq'
    have : dec s = dec t' := by
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      exact Prod.ext (Prod.ext h1 h2) (Fin.ext (by omega))
    rw [← henc s hs, ← henc t' ht, this]
  have hd4 : ∀ w, ∑ t' ∈ range (K * K * r), edgeDeg (E4 t') w =
      ∑ σ : Fin K × Fin K, ∑ j ∈ Ico L₁ L, edgeDeg (C σ.1 σ.2 j) w := by
    intro w
    rw [sum_range_decode (fun t' => edgeDeg (E4 t') w)
      (fun σ j => edgeDeg (C σ.1 σ.2 (L₁ + j)) w) (fun x => by simp only [E4, hdec])]
    refine sum_congr rfl fun σ _ => ?_
    rw [sum_fin_shift (fun j => edgeDeg (C σ.1 σ.2 j) w) L₁ r, ← hL]
  have hd4le : ∀ w ∈ A₀ ∪ B₀, ∑ t' ∈ range (K * K * r), edgeDeg (E4 t') w ≤
      K * K * (r + (δ + 1)) := by
    intro w hw
    rw [hd4 w]
    have := sum_le_card_nsmul (univ : Finset (Fin K × Fin K))
      (fun σ => ∑ j ∈ Ico L₁ L, edgeDeg (C σ.1 σ.2 j) w) (r + (δ + 1))
      (fun σ _ => hlast σ.1 σ.2 w hw)
    simpa [Fintype.card_prod, Fintype.card_fin] using this
  -- the degree count of Lemma 3.2.5 (iv)
  have hdeg0 : ∀ w ∈ A₀ ∪ B₀, #(R.filter fun q => q.1 = w) +
      ∑ t' ∈ range (K * K * r), edgeDeg (E4 t') w = 2 * (K * K * r) := by
    intro w hw
    obtain ⟨X, Y, hw', hXside, hnbr⟩ : ∃ X Y : Finset V,
        ((w ∈ A₀ ∧ X = A ∧ Y = B ∪ B₀) ∨ (w ∈ B₀ ∧ X = B ∧ Y = A ∪ A₀)) ∧
        (∀ x ∈ X, (w ∈ A₀ ∧ x ∈ A) ∨ (w ∈ B₀ ∧ x ∈ B)) ∧
        neighboursIn Gs X w + edgeDeg P w = 2 * K ^ 2 * L := by
      rcases mem_union.mp hw with h | h
      · exact ⟨A, B ∪ B₀, Or.inl ⟨h, rfl, rfl⟩, fun x hx => Or.inl ⟨h, hx⟩, hGA w h⟩
      · exact ⟨B, A ∪ A₀, Or.inr ⟨h, rfl, rfl⟩, fun x hx => Or.inr ⟨h, hx⟩, hGB w h⟩
    set I3 := (univ : Finset (Fin K × Fin K)) ×ˢ range L₁ with hI3
    set own : (Fin K × Fin K) × ℕ → Finset V := fun x =>
      X.filter fun y => s(w, y) ∈ (J3 x.1.1 x.1.2 x.2).edges with hown
    have hi : ∀ x ∈ I3, #(own x) + edgeDeg (C x.1.1 x.1.2 x.2) w = 2 := by
      intro x hx
      have hx2 := mem_range.mp (mem_product.mp hx).2
      exact own_count_sys324 hParts (hJ _ _ _ hx2) (hCE _ _ _ (by omega)) hw'
    set U := I3.biUnion own with hU
    have hUc : #U = ∑ x ∈ I3, #(own x) := by
      rw [hU, card_biUnion]
      intro x hx x' hx' hxx
      refine disjoint_left.mpr fun y h1 h2 => ?_
      have a := mem_range.mp (mem_product.mp hx).2
      have b := mem_range.mp (mem_product.mp hx').2
      refine hJ3d _ _ _ _ _ a _ b (fun h => hxx ?_) _ (mem_filter.mp h1).2 (mem_filter.mp h2).2
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2
    -- own neighbours: used by localized systems or in `R`
    set NX := (Gs.neighborFinset w).filter (· ∈ X) with hNX
    have hUN : U ⊆ NX := by
      intro y hy
      obtain ⟨x, hx, hy⟩ := mem_biUnion.mp hy
      have hx2 := mem_range.mp (mem_product.mp hx).2
      obtain ⟨hyX, hye⟩ := mem_filter.mp hy
      have := host_adj_of_own hParts (hJ _ _ _ hx2) (hCE _ _ _ (by omega)) (hXside y hyX) hye
      exact mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr this.1, hyX⟩
    have hR : #(R.filter fun q => q.1 = w) = #(NX \ U) := by
      refine card_bij (fun q _ => q.2) (fun q hq => ?_) (fun q hq q' hq' h => ?_) (fun y hy => ?_)
      · obtain ⟨hqR, hqw⟩ := mem_filter.mp hq
        obtain ⟨hside, hadj⟩ := hRmem q hqR
        have hq2X : q.2 ∈ X := by
          rcases hw' with ⟨hwA, rfl, -⟩ | ⟨hwB, rfl, -⟩ <;> rcases hside with h | h
          · exact h.2
          · exact absurd (hqw ▸ h.1) (disjoint_left.mp hParts.hA₀B₀ hwA)
          · exact absurd hwB (disjoint_left.mp hParts.hA₀B₀ (hqw ▸ h.1))
          · exact h.2
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
          (hqw ▸ hadj), hq2X⟩, fun hU' => ?_⟩
        obtain ⟨x, hx, hy⟩ := mem_biUnion.mp hU'
        have hx2 := mem_range.mp (mem_product.mp hx).2
        exact (mem_filter.mp hqR).2 _ _ _ hx2 (by rw [hqw]; exact (mem_filter.mp hy).2)
      · exact Prod.ext ((mem_filter.mp hq).2.trans (mem_filter.mp hq').2.symm) h
      · obtain ⟨hyN, hyU⟩ := mem_sdiff.mp hy
        obtain ⟨hadj, hyX⟩ := mem_filter.mp hyN
        rw [SimpleGraph.mem_neighborFinset] at hadj
        refine ⟨(w, y), mem_filter.mpr ⟨mem_filter.mpr ⟨?_, fun i i' j hj he => hyU
          (mem_biUnion.mpr ⟨((i, i'), j), mem_product.mpr ⟨mem_univ _, mem_range.mpr hj⟩,
            mem_filter.mpr ⟨hyX, he⟩⟩)⟩, rfl⟩, rfl⟩
        simp only [mem_union, pairs, mem_filter, mem_univ, true_and]
        rcases hXside y hyX with h | h
        · exact Or.inl ⟨h.1, h.2, hadj⟩
        · exact Or.inr ⟨h.1, h.2, hadj⟩
    have hRU : #(R.filter fun q => q.1 = w) + #U = neighboursIn Gs X w := by
      rw [hR, card_sdiff_add_card_eq_card hUN]
      rfl
    -- the cross degree of `w`
    have hPw : edgeDeg P w = ∑ σ : Fin K × Fin K,
        (∑ j ∈ range L₁, edgeDeg (C σ.1 σ.2 j) w + ∑ j ∈ Ico L₁ L, edgeDeg (C σ.1 σ.2 j) w) := by
      rw [edgeDeg_eq_sum_of_partition univ (fun σ => P.filter fun q => κ₁ q = σ) P
        (fun σ _ σ' _ hσ => disjoint_filter.mpr fun q _ h1 h2 => hσ (h1.symm.trans h2))
        (fun σ _ => filter_subset _ _)
        (fun q hq => ⟨κ₁ q, mem_univ _, mem_filter.mpr ⟨hq, rfl⟩⟩) w]
      refine sum_congr rfl fun σ _ => ?_
      rw [sum_range_add_sum_Ico _ hL₁L]
      exact edgeDeg_eq_sum_of_partition (range L) (C σ.1 σ.2) _
        (fun j hj j' hj' hjj => disjoint_left.mpr fun q h1 h2 =>
          hCdisj σ.1 σ.2 j (mem_range.mp hj) j' (mem_range.mp hj') hjj q h1 h2)
        (fun j hj => hCX σ.1 σ.2 j (mem_range.mp hj))
        (fun q hq => by
          obtain ⟨j, hj, hqj⟩ := hCcov σ.1 σ.2 q hq
          exact ⟨j, mem_range.mpr hj, hqj⟩) w
    have hsum2 : ∑ x ∈ I3, #(own x) + ∑ σ : Fin K × Fin K, ∑ j ∈ range L₁,
        edgeDeg (C σ.1 σ.2 j) w = 2 * (K * K * L₁) := by
      have h1 : ∑ σ : Fin K × Fin K, ∑ j ∈ range L₁, edgeDeg (C σ.1 σ.2 j) w =
          ∑ x ∈ I3, edgeDeg (C x.1.1 x.1.2 x.2) w := by rw [hI3, sum_product]
      rw [h1, ← sum_add_distrib, sum_congr rfl hi, sum_const, hI3, card_product, card_univ,
        card_range, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
      ring
    rw [hd4 w]
    have e7 : 2 * K ^ 2 * L = 2 * (K * K * L₁) + 2 * (K * K * r) := by rw [hL]; ring
    rw [sum_add_distrib] at hPw
    omega
  obtain ⟨J4, hJ4, hRcov, hJ4d⟩ := lemma_3_2_5 (N := K * K * r) (F := F4) (E := E4) (R := R)
    (c₁ := #V₀ + c₀) (c₂ := c₂) hParts
    (fun t' _ => hFj _ _ _ (hj4 t')) (fun t' _ => hCE _ _ _ (hj4 t'))
    (fun t' _ => hFE _ _ _ (hj4 t')) (fun t' _ => hch _ _ _ (hj4 t')) hE4disj
    (fun q hq => (hRmem q hq).1)
    (fun x hx => by
      have h1 : #(R.filter fun q => q.2 = x) ≤ #V₀ := by
        refine card_le_card_of_injOn Prod.fst (fun q hq => ?_) (fun q hq q' hq' h => ?_)
        · rcases (hRmem q (mem_filter.mp hq).1).1 with h | h
          · exact mem_union_left _ h.1
          · exact mem_union_right _ h.1
        · exact Prod.ext h ((mem_filter.mp hq).2.trans (mem_filter.mp hq').2.symm)
      have h2 := sum_edgeDeg_le_of_disjoint (range (K * K * r)) E4 P
        (fun s hs t' ht hst => disjoint_left.mpr fun q h1 h2 =>
          hE4disj s (mem_range.mp hs) t' (mem_range.mp ht) hst q h1 h2)
        (fun t' _ q hq => (hCP _ _ _ (hj4 t') q hq).1) x
      have h3 := hPclu x hx
      omega)
    (fun t' _ => by
      have h1 := IsESC.card_clusters_le hParts (hFj (dec t').1.1 (dec t').1.2 _ (hj4 t')).1
      exact_mod_cast h1.trans hc₂)
    hdeg0
    (fun w hw => by
      have h1 := hdeg0 w hw
      have h2 := hd4le w hw
      have hV : #(A₀ ∪ B₀) = #V₀ := rfl
      omega)
  -- the final family
  let Jf : Fin K → Fin K → ℕ → ExcSys V := fun i i' s =>
    if s < L₁ then J3 i i' s else J4 (encodeR K r ((i, i'), ⟨(s - L₁) % r, Nat.mod_lt _ hr0⟩))
  have hJf3 : ∀ i i', ∀ s < L₁, Jf i i' s = J3 i i' s := fun i i' s hs => by
    simp only [Jf, hs, ↓reduceIte]
  set tOf : Fin K → Fin K → ℕ → ℕ := fun i i' s =>
    (encodeR K r ((i, i'), ⟨(s - L₁) % r, Nat.mod_lt _ hr0⟩) : ℕ) with htOf
  have hJf4 : ∀ i i' s, L₁ ≤ s → Jf i i' s = J4 (tOf i i' s) := fun i i' s hs => by
    simp only [Jf, show ¬ s < L₁ by omega, ↓reduceIte, htOf]
  have htlt : ∀ i i' s, tOf i i' s < K * K * r := fun i i' s => (encodeR K r _).isLt
  have hdecOf : ∀ i i' s, ∀ (h1 : L₁ ≤ s) (h2 : s < L),
      dec (tOf i i' s) = ((i, i'), ⟨s - L₁, Nat.sub_lt_left_of_lt_add h1 (hL ▸ h2)⟩) := by
    intro i i' s h1 h2
    simp only [htOf, hdec, Prod.mk.injEq, true_and, Fin.mk.injEq]
    exact Nat.mod_eq_of_lt (by omega)
  have hE4Of : ∀ i i' s, L₁ ≤ s → s < L → E4 (tOf i i' s) = C i i' s := by
    intro i i' s h1 h2
    simp only [E4, hdecOf i i' s h1 h2]
    congr 1
    omega
  have hJ4Of : ∀ t' < K * K * r, J4 t' = Jf (dec t').1.1 (dec t').1.2 (L₁ + (dec t').2) := by
    intro t' ht
    rw [hJf4 _ _ _ (by omega)]
    congr 1
    have e : (((dec t').1.1, (dec t').1.2),
        (⟨(L₁ + ((dec t').2 : ℕ) - L₁) % r, Nat.mod_lt _ hr0⟩ : Fin r)) = dec t' := by
      refine Prod.ext rfl (Fin.ext ?_)
      simp only [Nat.add_sub_cancel_left]
      exact Nat.mod_eq_of_lt (dec t').2.isLt
    simp only [htOf]
    rw [e]
    exact (henc t' ht).symm
  refine ⟨Jf, fun i i' s hs => ?_, fun i i' k k' s hs s' hs' hne e he he' => ?_,
    fun u v huv => ?_, fun i i' s hs v hv => ?_, fun i i' s hs => ?_, fun i i' s hs => ?_⟩
  · -- Hamilton exceptional systems with paths in `G*`
    by_cases h : s < L₁
    · rw [hJf3 i i' s h]
      refine ⟨(hJ i i' s h).hes, fun q hq => ((hJ i i' s h).link q hq).mono fun u v huv => ?_⟩
      rcases huv with h1 | h1 | h1
      · exact (hPmem _ (hCP i i' s (by omega) _ h1).1).2.2
      · exact (hPmem _ (hCP i i' s (by omega) _ h1).1).2.2.symm
      · exact h1.1.1
    · rw [hJf4 i i' s (by omega)]
      have ht := htlt i i' s
      refine ⟨(hJ4 _ ht).1, fun q hq => ((hJ4 _ ht).2.2.1 q hq).mono fun u v huv => ?_⟩
      have hE : ∀ q ∈ E4 (tOf i i' s), Gs.Adj q.1 q.2 := fun q hq =>
        (hPmem _ (hCP _ _ _ (hj4 _) q hq).1).2.2
      rcases huv with h1 | h1 | h1 | h1
      · exact hE _ h1
      · exact (hE _ h1).symm
      · exact (hRmem _ h1).2
      · exact (hRmem _ h1).2.symm
  · -- edge-disjointness
    by_cases h1 : s < L₁ <;> by_cases h2 : s' < L₁
    · rw [hJf3 i i' s h1] at he
      rw [hJf3 k k' s' h2] at he'
      exact hJ3d i i' k k' s h1 s' h2 hne e he he'
    · rw [hJf3 i i' s h1] at he
      rw [hJf4 k k' s' (by omega)] at he'
      have ht := htlt k k' s'
      rcases (hJ4 _ ht).2.2.2.1 e he' with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · rw [hE4Of k k' s' (by omega) hs'] at hq
        rcases (hJ i i' s h1).edges _ he with ⟨q', hq', heq⟩ | ⟨u, v, hn, heq⟩
        · have := horient q' q (hCE i i' s (by omega) q' hq').1 (hCE k k' s' hs' q hq).2 heq.symm
          subst this
          exact hCall i i' k k' s (by omega) s' hs' (fun h => by
            simp only [Prod.mk.injEq] at h; omega) q' hq' hq
        · exact sym2_eq_cross_false hSTP hn.sides (hCE k k' s' hs' q hq).1
            (hCE k k' s' hs' q hq).2 heq.symm
      · exact (mem_filter.mp hq).2 i i' s h1 he
    · rw [hJf4 i i' s (by omega)] at he
      rw [hJf3 k k' s' h2] at he'
      have ht := htlt i i' s
      rcases (hJ4 _ ht).2.2.2.1 e he with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · rw [hE4Of i i' s (by omega) hs] at hq
        rcases (hJ k k' s' h2).edges _ he' with ⟨q', hq', heq⟩ | ⟨u, v, hn, heq⟩
        · have := horient q' q (hCE k k' s' (by omega) q' hq').1 (hCE i i' s hs q hq).2 heq.symm
          subst this
          exact hCall k k' i i' s' (by omega) s hs (fun h => by
            simp only [Prod.mk.injEq] at h; omega) q' hq' hq
        · exact sym2_eq_cross_false hSTP hn.sides (hCE i i' s hs q hq).1
            (hCE i i' s hs q hq).2 heq.symm
      · exact (mem_filter.mp hq).2 k k' s' h2 he'
    · rw [hJf4 i i' s (by omega)] at he
      rw [hJf4 k k' s' (by omega)] at he'
      refine hJ4d _ (htlt i i' s) _ (htlt k k' s') (fun h => hne ?_) e he he'
      have := congrArg dec h
      rw [hdecOf i i' s (by omega) hs, hdecOf k k' s' (by omega) hs'] at this
      simp only [Prod.mk.injEq, Fin.mk.injEq] at this
      obtain ⟨⟨rfl, rfl⟩, h3⟩ := this
      simp only [Prod.mk.injEq, true_and]
      omega
  · -- every edge of `G*` is covered
    have hcov : ∀ x, x ∈ A₀ ∪ A ∨ x ∈ B₀ ∪ B := by
      intro x
      rcases hPart.cover x with h | h | ⟨j, h | h⟩
      · exact Or.inl (mem_union_left _ h)
      · exact Or.inr (mem_union_left _ h)
      · exact Or.inl (mem_union_right _ (mem_clusterUnion.mpr ⟨j, h⟩))
      · exact Or.inr (mem_union_right _ (mem_clusterUnion.mpr ⟨j, h⟩))
    -- cross edges
    have hcross : ∀ q ∈ P, ∃ i i', ∃ s < L, s(q.1, q.2) ∈ (Jf i i' s).edges := by
      intro q hq
      obtain ⟨j, hj, hqj⟩ := hCcov (κ₁ q).1 (κ₁ q).2 q (mem_filter.mpr ⟨hq, rfl⟩)
      refine ⟨(κ₁ q).1, (κ₁ q).2, j, hj, ?_⟩
      by_cases h : j < L₁
      · rw [hJf3 _ _ _ h]; exact (hJ _ _ _ h).cross q hqj
      · rw [hJf4 _ _ _ (by omega)]
        refine (hJ4 _ (htlt _ _ j)).2.2.2.2 q ?_
        rw [hE4Of _ _ _ (by omega) hj]; exact hqj
    -- own edges
    have hown : ∀ q ∈ pairs Gs A₀ A ∪ pairs Gs B₀ B, ∃ i i', ∃ s < L,
        s(q.1, q.2) ∈ (Jf i i' s).edges := by
      intro q hq
      by_cases hu : ∃ i i', ∃ j < L₁, s(q.1, q.2) ∈ (J3 i i' j).edges
      · obtain ⟨i, i', j, hj, he⟩ := hu
        exact ⟨i, i', j, by omega, by rw [hJf3 _ _ _ hj]; exact he⟩
      · push Not at hu
        obtain ⟨t', ht, he⟩ := hRcov q (mem_filter.mpr ⟨hq, hu⟩)
        exact ⟨_, _, _, hj4 t', by rw [← hJ4Of t' ht]; exact he⟩
    rcases hcov u with hu | hu <;> rcases hcov v with hv | hv
    · -- both in `A'`: an `A₀A`-edge
      have hnA := hS.noA u v huv
      have hnA₀ := hA₀ u v huv
      rcases mem_union.mp hu with hu' | hu' <;> rcases mem_union.mp hv with hv' | hv'
      · exact absurd ⟨hu', hv'⟩ hnA₀
      · obtain ⟨i, i', s, hs, he⟩ := hown (u, v) (mem_union_left _ (by
          simp only [pairs, mem_filter, mem_univ, true_and]; exact ⟨hu', hv', huv⟩))
        exact ⟨i, i', s, hs, he⟩
      · obtain ⟨i, i', s, hs, he⟩ := hown (v, u) (mem_union_left _ (by
          simp only [pairs, mem_filter, mem_univ, true_and]; exact ⟨hv', hu', huv.symm⟩))
        exact ⟨i, i', s, hs, by rw [Sym2.eq_swap]; exact he⟩
      · exact absurd ⟨hu', hv'⟩ hnA
    · obtain ⟨i, i', s, hs, he⟩ := hcross (u, v) (by
        simp only [hPdef, pairs, mem_filter, mem_univ, true_and]; exact ⟨hu, hv, huv⟩)
      exact ⟨i, i', s, hs, he⟩
    · obtain ⟨i, i', s, hs, he⟩ := hcross (v, u) (by
        simp only [hPdef, pairs, mem_filter, mem_univ, true_and]; exact ⟨hv, hu, huv.symm⟩)
      exact ⟨i, i', s, hs, by rw [Sym2.eq_swap]; exact he⟩
    · -- both in `B'`: a `B₀B`-edge
      have hnB := hS.noB u v huv
      have hnB₀ := hB₀ u v huv
      rcases mem_union.mp hu with hu' | hu' <;> rcases mem_union.mp hv with hv' | hv'
      · exact absurd ⟨hu', hv'⟩ hnB₀
      · obtain ⟨i, i', s, hs, he⟩ := hown (u, v) (mem_union_right _ (by
          simp only [pairs, mem_filter, mem_univ, true_and]; exact ⟨hu', hv', huv⟩))
        exact ⟨i, i', s, hs, he⟩
      · obtain ⟨i, i', s, hs, he⟩ := hown (v, u) (mem_union_right _ (by
          simp only [pairs, mem_filter, mem_univ, true_and]; exact ⟨hv', hu', huv.symm⟩))
        exact ⟨i, i', s, hs, by rw [Sym2.eq_swap]; exact he⟩
      · exact absurd ⟨hu', hv'⟩ hnB
  · -- localization
    rw [hJf3 i i' s hs] at hv
    obtain ⟨w, hw⟩ := ExcSys.exists_adj_of_mem_verts (hJ i i' s hs).link hv
    have hadj : (sliceGraph Gs sl i i').Adj v w := by
      have key : ∀ x y, (x, y) ∈ C i i' s → (sliceGraph Gs sl i i').Adj x y := by
        intro x y hxy
        have h1 := hCloc i i' s hs _ hxy
        have h2 := (hPmem _ (hCP i i' s (by omega) _ hxy).1).2.2
        exact ⟨h2, h1, (hsym x y h2) ▸ h1⟩
      rcases hw with (h | h | h) | (h | h | h)
      · exact key _ _ h
      · exact (key _ _ h).symm
      · exact h.1
      · exact (key _ _ h).symm
      · exact key _ _ h
      · exact h.1.symm
    exact hloc i i' v w hadj
  · rw [hJf3 i i' s (by omega), (hJ i i' s (by omega)).ell]
    exact hℓ1 i i' s hs
  · -- exactly two `A'B'`-edges (the "moreover" part of (b))
    have hs1 : s < L₁ := by omega
    rw [hJf3 i i' s hs1]
    obtain ⟨x, y, hxy, hCxy⟩ := card_eq_two.mp (hC2 i i' s hs)
    have hx : x ∈ C i i' s := by rw [hCxy]; exact mem_insert_self _ _
    have hy : y ∈ C i i' s := by rw [hCxy]; exact mem_insert_of_mem (mem_singleton_self _)
    have hxE := hCE i i' s (by omega) x hx
    have hyE := hCE i i' s (by omega) y hy
    refine ⟨x, y, hxy, by rw [union_comm]; exact hxE.1, by rw [union_comm]; exact hxE.2,
      by rw [union_comm]; exact hyE.1, by rw [union_comm]; exact hyE.2,
      (hJ i i' s hs1).cross x hx, (hJ i i' s hs1).cross y hy, fun a ha b hb he => ?_⟩
    have ha' : a ∈ A ∪ A₀ := by rw [union_comm]; exact ha
    rcases (hJ i i' s hs1).edges _ he with ⟨q, hq, heq⟩ | ⟨u, v, hn, heq⟩
    · have := horient (a, b) q ha' (hCE i i' s (by omega) q hq).2 heq
      rw [this]
      rw [hCxy] at hq
      rcases mem_insert.mp hq with h | h
      · exact Or.inl h
      · exact Or.inr (mem_singleton.mp h)
    · exact (sym2_eq_cross_false hSTP hn.sides ha' (by rw [union_comm]; exact hb)
        heq.symm).elim

end CKLOT
