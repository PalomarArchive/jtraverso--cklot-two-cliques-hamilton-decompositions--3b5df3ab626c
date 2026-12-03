/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.NonCritical

/-!
# Lemma 2.7.3 in the form of the memoir

`lemma_2_7_3`: `G` is `D`-regular and not critical, `D ≤ e_G(A', B')`, `Δ(G[A', B']) ≤ D/2`,
`G₀ ⊆ G` contains `G[A₀] + G[B₀]`, has at most `p` `A'B'`-edges and degree `p` on `V₀`
(`p = φn` of the memoir), and `G* = G - G[A] - G[B] - G₀` (given by its adjacency `Gs`) is an
exceptional scheme with `e_{G*}(A', B')` even. Then `G*` decomposes into `K² L = (D - p)/2`
edge-disjoint Hamilton exceptional systems as in `lemma_2_7_3_core`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem compl_side_eq {K m : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl) :
    (A₀ ∪ clusterUnion Acl)ᶜ = B₀ ∪ clusterUnion Bcl := by
  have hST := partition_disjoint hP
  ext x
  simp only [mem_compl]
  constructor
  · intro h
    rcases hP.cover x with h' | h' | ⟨j, h' | h'⟩
    · exact absurd (mem_union_left _ h') h
    · exact mem_union_left _ h'
    · exact absurd (mem_union_right _ (mem_clusterUnion.mpr ⟨j, h'⟩)) h
    · exact mem_union_right _ (mem_clusterUnion.mpr ⟨j, h'⟩)
  · intro h h'
    exact disjoint_left.mp hST h' h

set_option maxHeartbeats 400000 in
/-- **Lemma 2.7.3** (non-critical case, `e(A', B') ≥ D`). See the module docstring and
`lemma_2_7_3_core` for the numerical conditions (the memoir's `1/n ≪ ε₀ ≪ ε ≪ λ, 1/K ≪ 1`,
`0 ≤ φ ≪ 1`). The `K² L₁` systems `J i i' s` with `s < L₁` are `(i, i')`-localized, the remaining
`K² r` need not be; the `K² t` systems with `s < t` have `ℓ = 1`. -/
theorem lemma_2_7_3 {G G₀ Gs : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G₀.Adj]
    [DecidableRel Gs.Adj]
    {K m D p L L₁ r t θ Δ₀ δ η c₀ c₂ : ℕ} {ε₀ ε Smax : ℝ} {A₀ B₀ : Finset V}
    {Acl Bcl : Fin K → Finset V}
    (hK : 0 < K) (hreg : ∀ v, G.degree v = D)
    (hDle : D ≤ #(pairs G (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)))
    (hΔ : ∀ v, 2 * crossDeg G (A₀ ∪ clusterUnion Acl) v ≤ D)
    (hnc : ¬ IsCritical G (A₀ ∪ clusterUnion Acl) D)
    (hG₀ : G₀ ≤ G) (hG₀A₀ : ∀ u ∈ A₀, ∀ v ∈ A₀, G.Adj u v → G₀.Adj u v)
    (hG₀B₀ : ∀ u ∈ B₀, ∀ v ∈ B₀, G.Adj u v → G₀.Adj u v)
    (hG₀cross : #(pairs G₀ (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) ≤ p)
    (hG₀deg : ∀ v ∈ A₀ ∪ B₀, G₀.degree v = p)
    (hGs : ∀ u v, Gs.Adj u v ↔ G.Adj u v ∧ ¬ (u ∈ clusterUnion Acl ∧ v ∈ clusterUnion Acl) ∧
      ¬ (u ∈ clusterUnion Bcl ∧ v ∈ clusterUnion Bcl) ∧ ¬ G₀.Adj u v)
    (hS : IsExcScheme Gs K m ε₀ ε A₀ B₀ Acl Bcl)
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
  set A := clusterUnion Acl with hAdef
  set B := clusterUnion Bcl with hBdef
  have hPart := hS.partition
  have hST : Disjoint (A₀ ∪ A) (B₀ ∪ B) := partition_disjoint hPart
  have hcomp : (A₀ ∪ A)ᶜ = B₀ ∪ B := compl_side_eq hPart
  have hAA₀ : Disjoint A A₀ := disjoint_left.mpr fun v h h' => by
    obtain ⟨j, hj⟩ := mem_clusterUnion.mp h
    exact disjoint_left.mp (hPart.disj_A_exc j) hj (mem_union_left _ h')
  have hBB₀ : Disjoint B B₀ := disjoint_left.mpr fun v h h' => by
    obtain ⟨j, hj⟩ := mem_clusterUnion.mp h
    exact disjoint_left.mp (hPart.disj_B_exc j) hj (mem_union_right _ h')
  have hA₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ A₀ ∧ v ∈ A₀) := fun u v h ⟨hu, hv⟩ =>
    ((hGs u v).mp h).2.2.2 (hG₀A₀ u hu v hv ((hGs u v).mp h).1)
  have hB₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ B₀ ∧ v ∈ B₀) := fun u v h ⟨hu, hv⟩ =>
    ((hGs u v).mp h).2.2.2 (hG₀B₀ u hu v hv ((hGs u v).mp h).1)
  have hGsG : ∀ u v, Gs.Adj u v → G.Adj u v := fun u v h => ((hGs u v).mp h).1
  -- cross pairs of `G`
  have hPG : #(pairs G (A₀ ∪ A) (A₀ ∪ A)ᶜ) ≤ #(pairs Gs (A₀ ∪ A) (B₀ ∪ B)) + p := by
    rw [hcomp]
    refine (card_le_card (t := pairs Gs (A₀ ∪ A) (B₀ ∪ B) ∪ pairs G₀ (A₀ ∪ A) (B₀ ∪ B))
      fun q hq => ?_).trans ((card_union_le _ _).trans (add_le_add le_rfl hG₀cross))
    simp only [pairs, mem_union, mem_filter, mem_univ, true_and] at hq ⊢
    by_cases h0 : G₀.Adj q.1 q.2
    · exact Or.inr ⟨hq.1, hq.2.1, h0⟩
    · refine Or.inl ⟨hq.1, hq.2.1, (hGs _ _).mpr ⟨hq.2.2, fun h => ?_, fun h => ?_, h0⟩⟩
      · exact disjoint_left.mp hST (mem_union_right _ h.2) (mem_union.mpr hq.2.1)
      · exact disjoint_left.mp hST (mem_union.mpr hq.1) (mem_union_right _ h.1)
  have hdeg : ∀ v, edgeDeg (pairs Gs (A₀ ∪ A) (B₀ ∪ B)) v ≤ crossDeg G (A₀ ∪ A) v := by
    intro v
    unfold crossDeg
    rw [hcomp]
    refine edgeDeg_mono (fun q hq => ?_) v
    simp only [pairs, mem_filter, mem_univ, true_and] at hq ⊢
    exact ⟨hq.1, hq.2.1, hGsG _ _ hq.2.2⟩
  -- degrees of the exceptional vertices in `G*`
  have hGsdeg : ∀ w ∈ A₀ ∪ B₀, Gs.degree w = 2 * K ^ 2 * L := by
    intro w hw
    have hwn : w ∉ A ∧ w ∉ B := by
      rcases mem_union.mp hw with h | h
      · exact ⟨fun h' => disjoint_left.mp hAA₀ h' h,
          fun h' => disjoint_left.mp hST (mem_union_left _ h) (mem_union_right _ h')⟩
      · exact ⟨fun h' => disjoint_left.mp hST (mem_union_right _ h') (mem_union_left _ h),
          fun h' => disjoint_left.mp hBB₀ h' h⟩
    have hsplit : G.neighborFinset w = Gs.neighborFinset w ∪ G₀.neighborFinset w := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, mem_union, hGs]
      constructor
      · intro h
        by_cases h0 : G₀.Adj w x
        · exact Or.inr h0
        · exact Or.inl ⟨h, fun h' => hwn.1 h'.1, fun h' => hwn.2 h'.1, h0⟩
      · rintro (h | h)
        · exact h.1
        · exact hG₀ h
    have hdisj : Disjoint (Gs.neighborFinset w) (G₀.neighborFinset w) :=
      disjoint_left.mpr fun x h1 h2 => by
        rw [SimpleGraph.mem_neighborFinset, hGs] at h1
        exact h1.2.2.2 ((SimpleGraph.mem_neighborFinset _ _ _).mp h2)
    have := congrArg card hsplit
    rw [card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      hreg, hG₀deg w hw] at this
    omega
  have hGA : ∀ w ∈ A₀, neighboursIn Gs A w + edgeDeg (pairs Gs (A₀ ∪ A) (B₀ ∪ B)) w =
      2 * K ^ 2 * L := by
    intro w hw
    have h1 := degree_eq_add Gs (A₀ ∪ A) w
    rw [hcomp, neighboursIn_union_of_disjoint _ hAA₀.symm, hGsdeg w (mem_union_left _ hw)] at h1
    have h0 : neighboursIn Gs A₀ w = 0 := by
      unfold neighboursIn
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx hxA =>
        hA₀ w x ((SimpleGraph.mem_neighborFinset _ _ _).mp hx) ⟨hw, hxA⟩)
    rw [edgeDeg_pairs_left _ hST (mem_union_left _ hw)]
    omega
  have hGB : ∀ w ∈ B₀, neighboursIn Gs B w + edgeDeg (pairs Gs (A₀ ∪ A) (B₀ ∪ B)) w =
      2 * K ^ 2 * L := by
    intro w hw
    have h1 := degree_eq_add Gs (A₀ ∪ A) w
    rw [hcomp, neighboursIn_union_of_disjoint _ hBB₀.symm, hGsdeg w (mem_union_right _ hw),
      neighboursIn_union_of_disjoint _ hAA₀.symm] at h1
    have h0 : neighboursIn Gs B₀ w = 0 := by
      unfold neighboursIn
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx hxB =>
        hB₀ w x ((SimpleGraph.mem_neighborFinset _ _ _).mp hx) ⟨hw, hxB⟩)
    rw [edgeDeg_pairs_right _ hST (mem_union_left _ hw), neighboursIn_union_of_disjoint _
      hAA₀.symm]
    omega
  have hDle' : D ≤ #(pairs G (A₀ ∪ A) (A₀ ∪ A)ᶜ) := by rw [hcomp]; exact hDle
  exact lemma_2_7_3_core hK hS hA₀ hB₀ hPG hDle' hdeg hΔ hnc hGA hGB hev hDL hεn hε₀ hε4 hδ
    hLn hΔ₀ hθ4 hSmax1 hSmax2 hθD hD8 hη hε₀0 hε₀64 hc₀ hθ hc₀θ hcap hcount hsize hL htr hδr hr
    hc₂ hm

end CKLOT
