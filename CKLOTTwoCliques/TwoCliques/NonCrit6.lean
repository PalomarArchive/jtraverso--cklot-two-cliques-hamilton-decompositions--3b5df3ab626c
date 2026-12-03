/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.NonCrit5
public import CKLOTTwoCliques.TwoCliques.NonCritSlices

/-!
# The graphs `H(i, i')` (CKLOT, Lemma 3.2.1)

Let `(G*, P)` be the exceptional scheme of Lemma 2.7.3 (`G* = G - G[A] - G[B] - G₀`), `P` the set
of its `A'B'`-pairs. We slice `G*` by Lemma 2.5.2 (`exists_slices_symm`), and redistribute few
`A'B'`-pairs between the slices so that every slice `(i, i')` gets an even number `≥ 2L` of
pairs (`exists_balanced_assignment`); `X (i, i')` denotes the pairs assigned to `(i, i')` and the
own-side edges `A₀A_i`, `B₀B_{i'}` of the slice form `H°(i, i')`.

* `lemma_3_2_1` (**Lemma 3.2.1**): (b1) the slices are localized; (b3) `e(X(i,i'))` is even
  and, using that `G` is not critical, `2L + Σ_{v ∈ V₀} excess(v) ≤ e(X(i, i'))` (this is
  (b6): the subgraph of maximum degree `θ` obtained by removing the excess edges still has `2L`
  edges); (b4) `d_X(v) ≤ Δ₀` on `V₀`; (b2) at most `δ + 1` pairs of `X(i, i')` come from other
  slices; (b5) every `v ∈ A₀` has `d_{H°(i,i')}(v, A) + d_{X(i,i')}(v) ≥ 2L - η` (similarly for
  `B₀`).

All "`1/n ≪ ε₀ ≪ ε ≪ λ, 1/K ≪ 1`" requirements are explicit numerical hypotheses.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem edgeDeg_pairs_left (H : SimpleGraph V) [DecidableRel H.Adj] {S T : Finset V}
    (hST : Disjoint S T) {v : V} (hv : v ∈ S) : edgeDeg (pairs H S T) v = neighboursIn H T v := by
  have h : (pairs H S T).filter (fun p => p.1 = v ∨ p.2 = v) = pairs H {v} T := by
    ext p
    simp only [pairs, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨-, h2, h3⟩, h4 | h4⟩
      · exact ⟨h4, h2, h3⟩
      · exact absurd (h4 ▸ h2) (disjoint_left.mp hST hv)
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1 ▸ hv, h2, h3⟩, Or.inl h1⟩
  rw [edgeDeg, h, card_pairs, sum_singleton]

theorem edgeDeg_pairs_right (H : SimpleGraph V) [DecidableRel H.Adj] {S T : Finset V}
    (hST : Disjoint S T) {v : V} (hv : v ∈ T) : edgeDeg (pairs H S T) v = neighboursIn H S v := by
  have h : (pairs H S T).filter (fun p => p.1 = v ∨ p.2 = v) = pairs H S {v} := by
    ext p
    simp only [pairs, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨h1, -, h3⟩, h4 | h4⟩
      · exact absurd (h4 ▸ h1) (disjoint_right.mp hST hv)
      · exact ⟨h1, h4, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2 ▸ hv, h3⟩, Or.inr h2⟩
  rw [edgeDeg, h, card_pairs_comm, card_pairs, sum_singleton]

theorem edgeDeg_union_le (F₁ F₂ : Finset (V × V)) (v : V) :
    edgeDeg (F₁ ∪ F₂) v ≤ edgeDeg F₁ v + edgeDeg F₂ v := by
  unfold edgeDeg
  rw [filter_union]
  exact card_union_le _ _

theorem filter_pairs_slice {K : ℕ} (Gs : SimpleGraph V) [DecidableRel Gs.Adj]
    (sl : V → V → Fin K × Fin K) (hsym : ∀ u v, Gs.Adj u v → sl u v = sl v u)
    (S T : Finset V) (i i' : Fin K) :
    (pairs Gs S T).filter (fun p => sl p.1 p.2 = (i, i')) = pairs (sliceGraph Gs sl i i') S T := by
  ext p
  simp only [pairs, mem_filter, mem_univ, true_and, sliceGraph_adj]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4, (hsym _ _ h3) ▸ h4⟩
  · rintro ⟨h1, h2, h3, h4, -⟩
    exact ⟨⟨h1, h2, h3⟩, h4⟩

theorem partition_disjoint {K m : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl) :
    Disjoint (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl) := by
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  refine ⟨⟨hP.disj_exc, disjoint_left.mpr fun v hv h => ?_⟩,
    disjoint_left.mpr fun v h hv => ?_, disjoint_left.mpr fun v h h' => ?_⟩
  · obtain ⟨j, hj⟩ := mem_clusterUnion.mp h
    exact disjoint_left.mp (hP.disj_B_exc j) hj (mem_union_left _ hv)
  · obtain ⟨j, hj⟩ := mem_clusterUnion.mp h
    exact disjoint_left.mp (hP.disj_A_exc j) hj (mem_union_right _ hv)
  · obtain ⟨j, hj⟩ := mem_clusterUnion.mp h
    obtain ⟨k, hk⟩ := mem_clusterUnion.mp h'
    exact disjoint_left.mp (hP.disj_AB j k) hj hk


set_option maxHeartbeats 400000 in
/-- **Lemma 3.2.1.** Let `(G*, P)` be a `(K, m, ε₀, ε)`-exceptional scheme without edges inside
`A₀` or `B₀`, whose set of `A'B'`-pairs has even size `S`, and relate it to the `D`-regular graph
`G` (not critical with respect to `A'` and `D`, with `Δ(G[A', B']) ≤ D/2`) by: `G*[A', B'] ⊆ G`,
`D ≤ e_G(A', B') ≤ S + p`, `D = p + 2K²L`, and every `v ∈ V₀` has at least `2K²L - |V₀|`
neighbours in `A ∪ B` in `G*`. Under the explicit numerical conditions below, there are symmetric
localized slices `sl` (Lemma 2.5.2) and an assignment `κ₁` of the `A'B'`-pairs to the slices such
that `X(σ) = {p : κ₁ p = σ}` satisfies (b2)–(b6) (see the module docstring). -/
theorem lemma_3_2_1 {G Gs : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel Gs.Adj]
    {K m D p L θ Δ₀ δ η : ℕ} {ε₀ ε Smax : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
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
    (hV₀deg : ∀ v ∈ A₀ ∪ B₀, 2 * K ^ 2 * L ≤
      neighboursIn Gs (clusterUnion Acl) v + neighboursIn Gs (clusterUnion Bcl) v + #(A₀ ∪ B₀))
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
    (hη : (#(A₀ ∪ B₀) + 4 * ε * Fintype.card V) / K ^ 2 + K ^ 2 * (δ + 1) ≤ η) :
    ∃ (sl : V → V → Fin K × Fin K) (κ₁ : V × V → Fin K × Fin K),
      (∀ u v, Gs.Adj u v → sl u v = sl v u) ∧
      (∀ i i' u v, (sliceGraph Gs sl i i').Adj u v → u ∈ A₀ ∪ B₀ ∪ Acl i ∪ Bcl i') ∧
      (∀ σ, Even #((pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)).filter
          fun q => κ₁ q = σ) ∧
        2 * L + ∑ v ∈ A₀ ∪ B₀, excess ((pairs Gs (A₀ ∪ clusterUnion Acl)
          (B₀ ∪ clusterUnion Bcl)).filter fun q => κ₁ q = σ) θ v ≤
        #((pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)).filter
          fun q => κ₁ q = σ)) ∧
      (∀ σ, ∀ v ∈ A₀ ∪ B₀, edgeDeg ((pairs Gs (A₀ ∪ clusterUnion Acl)
        (B₀ ∪ clusterUnion Bcl)).filter fun q => κ₁ q = σ) v ≤ Δ₀) ∧
      (∀ σ, #((pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)).filter
        fun q => κ₁ q = σ ∧ sl q.1 q.2 ≠ σ) ≤ δ + 1) ∧
      (∀ i i', ∀ v ∈ A₀, 2 * L ≤ neighboursIn (sliceGraph Gs sl i i') (clusterUnion Acl) v +
        edgeDeg ((pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)).filter
          fun q => κ₁ q = (i, i')) v + η) ∧
      (∀ i i', ∀ v ∈ B₀, 2 * L ≤ neighboursIn (sliceGraph Gs sl i i') (clusterUnion Bcl) v +
        edgeDeg ((pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)).filter
          fun q => κ₁ q = (i, i')) v + η) := by
  classical
  set n := Fintype.card V with hn
  set A := clusterUnion Acl with hAdef
  set B := clusterUnion Bcl with hBdef
  set V₀ := A₀ ∪ B₀ with hV₀def
  set P := pairs Gs (A₀ ∪ A) (B₀ ∪ B) with hPdef
  set S := #P with hSdef
  have hPart := hS.partition
  have hST : Disjoint (A₀ ∪ A) (B₀ ∪ B) := partition_disjoint hPart
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hε : 0 < ε := by
    by_contra h
    push Not at h
    have : ε * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hn0
    linarith
  have hBB₀ : Disjoint B₀ B := disjoint_left.mpr fun v hv h => by
    obtain ⟨j, hj⟩ := mem_clusterUnion.mp h
    exact disjoint_left.mp (hPart.disj_B_exc j) hj (mem_union_right _ hv)
  have hAA₀ : Disjoint A₀ A := disjoint_left.mpr fun v hv h => by
    obtain ⟨j, hj⟩ := mem_clusterUnion.mp h
    exact disjoint_left.mp (hPart.disj_A_exc j) hj (mem_union_left _ hv)
  obtain ⟨sl, hsym, -, hloc, hpairs, hdegs⟩ := exists_slices_symm Gs hK hS hA₀ hB₀ hεn hε₀
  set σ₀ : V × V → Fin K × Fin K := fun q => sl q.1 q.2 with hσ₀
  have hslice : ∀ i i' : Fin K, P.filter (fun q => σ₀ q = (i, i')) =
      pairs (sliceGraph Gs sl i i') (A₀ ∪ A) (B₀ ∪ B) :=
    fun i i' => filter_pairs_slice Gs sl hsym _ _ i i'
  have hS2L : 2 * K ^ 2 * L ≤ S := by omega
  have hS2LR : 2 * (K : ℝ) ^ 2 * L ≤ S := by exact_mod_cast hS2L
  -- the deficit of a slice is at most `δ`
  have hdefect : ∀ σ : Fin K × Fin K, 2 * L ≤ #(P.filter fun q => σ₀ q = σ) + δ := by
    rintro ⟨i, i'⟩
    have h := hpairs i i'
    rw [← hslice i i'] at h
    set a := #(P.filter fun q => σ₀ q = (i, i')) with ha
    have h' : (S : ℝ) - 4 * ε * max (n : ℝ) S ≤ a * K ^ 2 := by
      rw [div_le_iff₀ hK2] at h; exact h
    have hδ' : 4 * ε * n ≤ δ * (K : ℝ) ^ 2 := by rw [div_le_iff₀ hK2] at hδ; exact hδ
    have key : (2 * L : ℝ) * K ^ 2 ≤ (a + δ) * K ^ 2 := by
      rcases le_total (S : ℝ) n with hSn | hSn
      · rw [max_eq_left hSn] at h'
        nlinarith
      · rw [max_eq_right hSn] at h'
        have : (1 - 4 * ε) * n ≤ (1 - 4 * ε) * S :=
          mul_le_mul_of_nonneg_left hSn (by linarith)
        have hδ0 : (0 : ℝ) ≤ δ * K ^ 2 := by positivity
        nlinarith
    have := le_of_mul_le_mul_right key hK2
    exact_mod_cast this
  have hbig : 2 * L * Fintype.card (Fin K × Fin K) ≤ #P := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have : 2 * L * (K * K) = 2 * K ^ 2 * L := by ring
    omega
  obtain ⟨κ₁, hcnt, hrec, hgiv⟩ := exists_balanced_assignment
    ((⟨0, hK⟩ : Fin K), (⟨0, hK⟩ : Fin K)) P σ₀ L hev hbig
  have hrec' : ∀ σ, #(P.filter fun q => κ₁ q = σ ∧ σ₀ q ≠ σ) ≤ δ + 1 := by
    intro σ
    have := hrec σ
    have := hdefect σ
    omega
  have hgiv' : ∀ σ, #(P.filter fun q => σ₀ q = σ ∧ κ₁ q ≠ σ) ≤ K ^ 2 * (δ + 1) := by
    intro σ
    refine (hgiv σ).trans ?_
    have := sum_le_card_nsmul (univ : Finset (Fin K × Fin K))
      (fun j => (2 * L - #(P.filter fun q => σ₀ q = j)) + 1) (δ + 1)
      (fun j _ => by have := hdefect j; omega)
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at this
    calc _ ≤ K * K * (δ + 1) := this
      _ = K ^ 2 * (δ + 1) := by ring
  -- the sets `X σ`
  have hXsub : ∀ σ, P.filter (fun q => κ₁ q = σ) ⊆
      P.filter (fun q => σ₀ q = σ) ∪ P.filter (fun q => κ₁ q = σ ∧ σ₀ q ≠ σ) := by
    intro σ q hq
    rw [mem_filter] at hq
    by_cases h : σ₀ q = σ
    · exact mem_union_left _ (mem_filter.mpr ⟨hq.1, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hq.1, hq.2, h⟩)
  have hSsub : ∀ σ, P.filter (fun q => σ₀ q = σ) ⊆
      P.filter (fun q => κ₁ q = σ) ∪ P.filter (fun q => σ₀ q = σ ∧ κ₁ q ≠ σ) := by
    intro σ q hq
    rw [mem_filter] at hq
    by_cases h : κ₁ q = σ
    · exact mem_union_left _ (mem_filter.mpr ⟨hq.1, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hq.1, hq.2, h⟩)
  have hdegX : ∀ σ v, edgeDeg (P.filter fun q => κ₁ q = σ) v ≤
      edgeDeg (P.filter fun q => σ₀ q = σ) v + (δ + 1) := by
    intro σ v
    have h1 := (edgeDeg_mono (hXsub σ) v).trans (edgeDeg_union_le _ _ v)
    have h2 := edgeDeg_le_card (P.filter fun q => κ₁ q = σ ∧ σ₀ q ≠ σ) v
    have := hrec' σ
    omega
  have hdegS : ∀ σ v, edgeDeg (P.filter fun q => σ₀ q = σ) v ≤
      edgeDeg (P.filter fun q => κ₁ q = σ) v + K ^ 2 * (δ + 1) := by
    intro σ v
    have h1 := (edgeDeg_mono (hSsub σ) v).trans (edgeDeg_union_le _ _ v)
    have h2 := edgeDeg_le_card (P.filter fun q => σ₀ q = σ ∧ κ₁ q ≠ σ) v
    have := hgiv' σ
    omega
  have hcardS : ∀ σ, #(P.filter fun q => σ₀ q = σ) ≤
      #(P.filter fun q => κ₁ q = σ) + K ^ 2 * (δ + 1) := by
    intro σ
    have := (card_le_card (hSsub σ)).trans (card_union_le _ _)
    have := hgiv' σ
    omega
  -- degrees of the exceptional vertices in the slices
  have hV₀card : ∀ X : Finset V, X ⊆ V₀ → #X ≤ #V₀ := fun X h => card_le_card h
  have hsl : ∀ i i' : Fin K, ∀ v ∈ V₀,
      (edgeDeg (P.filter fun q => σ₀ q = (i, i')) v : ℝ) ≤
        #V₀ + (edgeDeg P v + 2 * ε * n) / K ^ 2 ∧
      (neighboursIn Gs A v + neighboursIn Gs B v - 4 * ε * n) / K ^ 2 ≤
        (edgeDeg (P.filter fun q => σ₀ q = (i, i')) v : ℝ) +
          (if v ∈ A₀ then neighboursIn (sliceGraph Gs sl i i') A v
            else neighboursIn (sliceGraph Gs sl i i') B v) := by
    intro i i' v hv
    rw [hslice i i']
    obtain ⟨hdA, hdB⟩ := hdegs i i' v hv
    have hdA' := abs_le.mp hdA
    have hdB' := abs_le.mp hdB
    by_cases hA₀v : v ∈ A₀
    · simp only [hA₀v, ↓reduceIte]
      rw [edgeDeg_pairs_left _ hST (mem_union_left _ hA₀v),
        neighboursIn_union_of_disjoint _ hBB₀]
      have hP' : edgeDeg P v = neighboursIn Gs (B₀ ∪ B) v :=
        edgeDeg_pairs_left _ hST (mem_union_left _ hA₀v)
      rw [neighboursIn_union_of_disjoint _ hBB₀] at hP'
      have h1 : (neighboursIn (sliceGraph Gs sl i i') B₀ v : ℝ) ≤ #V₀ := by
        exact_mod_cast (DenseHamDecomp.neighboursIn_le_card _ B₀ v).trans
          (card_le_card subset_union_right)
      have h2 : (neighboursIn Gs B v : ℝ) ≤ edgeDeg P v := by rw [hP']; push_cast; linarith [
        (Nat.cast_nonneg (neighboursIn Gs B₀ v) : (0 : ℝ) ≤ _)]
      push_cast
      constructor
      · have : (neighboursIn Gs B v : ℝ) / K ^ 2 ≤ (edgeDeg P v : ℝ) / K ^ 2 :=
          div_le_div_of_nonneg_right h2 hK2.le
        have e : ((edgeDeg P v : ℝ) + 2 * ε * n) / K ^ 2 =
            (edgeDeg P v : ℝ) / K ^ 2 + 2 * ε * n / K ^ 2 := by ring
        rw [e]
        linarith
      · have e : ((neighboursIn Gs A v : ℝ) + neighboursIn Gs B v - 4 * ε * n) / K ^ 2 =
            (neighboursIn Gs A v : ℝ) / K ^ 2 - 2 * ε * n / K ^ 2 +
              ((neighboursIn Gs B v : ℝ) / K ^ 2 - 2 * ε * n / K ^ 2) := by ring
        rw [e]
        have h0 : (0 : ℝ) ≤ neighboursIn (sliceGraph Gs sl i i') B₀ v := Nat.cast_nonneg _
        linarith
    · have hB₀v : v ∈ B₀ := (mem_union.mp hv).resolve_left hA₀v
      simp only [hA₀v, ↓reduceIte]
      rw [edgeDeg_pairs_right _ hST (mem_union_left _ hB₀v),
        neighboursIn_union_of_disjoint _ hAA₀]
      have hP' : edgeDeg P v = neighboursIn Gs (A₀ ∪ A) v :=
        edgeDeg_pairs_right _ hST (mem_union_left _ hB₀v)
      rw [neighboursIn_union_of_disjoint _ hAA₀] at hP'
      have h1 : (neighboursIn (sliceGraph Gs sl i i') A₀ v : ℝ) ≤ #V₀ := by
        exact_mod_cast (DenseHamDecomp.neighboursIn_le_card _ A₀ v).trans
          (card_le_card subset_union_left)
      have h2 : (neighboursIn Gs A v : ℝ) ≤ edgeDeg P v := by rw [hP']; push_cast; linarith [
        (Nat.cast_nonneg (neighboursIn Gs A₀ v) : (0 : ℝ) ≤ _)]
      push_cast
      constructor
      · have : (neighboursIn Gs A v : ℝ) / K ^ 2 ≤ (edgeDeg P v : ℝ) / K ^ 2 :=
          div_le_div_of_nonneg_right h2 hK2.le
        have e : ((edgeDeg P v : ℝ) + 2 * ε * n) / K ^ 2 =
            (edgeDeg P v : ℝ) / K ^ 2 + 2 * ε * n / K ^ 2 := by ring
        rw [e]
        linarith
      · have e : ((neighboursIn Gs A v : ℝ) + neighboursIn Gs B v - 4 * ε * n) / K ^ 2 =
            (neighboursIn Gs A v : ℝ) / K ^ 2 - 2 * ε * n / K ^ 2 +
              ((neighboursIn Gs B v : ℝ) / K ^ 2 - 2 * ε * n / K ^ 2) := by ring
        rw [e]
        have h0 : (0 : ℝ) ≤ neighboursIn (sliceGraph Gs sl i i') A₀ v := Nat.cast_nonneg _
        linarith
  -- (b4) the maximum degree on `V₀`
  have hX_deg : ∀ σ : Fin K × Fin K, ∀ v ∈ V₀, (edgeDeg (P.filter fun q => κ₁ q = σ) v : ℝ) ≤
      #V₀ + (edgeDeg P v + 2 * ε * n) / K ^ 2 + δ + 1 := by
    rintro ⟨i, i'⟩ v hv
    have h1 := (hsl i i' v hv).1
    have h2 : (edgeDeg (P.filter fun q => κ₁ q = (i, i')) v : ℝ) ≤
        edgeDeg (P.filter fun q => σ₀ q = (i, i')) v + (δ + 1) := by
      exact_mod_cast hdegX (i, i') v
    linarith
  have hPdeg : ∀ v, (edgeDeg P v : ℝ) ≤ D / 2 := by
    intro v
    have h1 := hdeg v
    have h2 := hΔ v
    have : (2 * edgeDeg P v : ℝ) ≤ D := by exact_mod_cast (Nat.mul_le_mul_left 2 h1).trans h2
    linarith
  -- (b4)
  have hb4 : ∀ σ : Fin K × Fin K, ∀ v ∈ V₀, edgeDeg (P.filter fun q => κ₁ q = σ) v ≤ Δ₀ := by
    intro σ v hv
    have h1 := hX_deg σ v hv
    have h2 := hPdeg v
    have h3 : ((edgeDeg P v : ℝ) + 2 * ε * n) / K ^ 2 ≤ ((D : ℝ) / 2 + 2 * ε * n) / K ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) hK2.le
    have : (edgeDeg (P.filter fun q => κ₁ q = σ) v : ℝ) ≤ Δ₀ := by linarith
    exact_mod_cast this
  -- (b6): the non-critical argument
  have hlarge : ∀ σ : Fin K × Fin K, 2 * L + ∑ v ∈ V₀, excess (P.filter fun q => κ₁ q = σ) θ v ≤
      #(P.filter fun q => κ₁ q = σ) := by
    rintro ⟨i, i'⟩
    set X := P.filter fun q => κ₁ q = (i, i') with hXdef
    have hX2L := (hcnt (i, i')).2
    set Xs := V₀.filter fun v => θ < edgeDeg X v with hXsdef
    have hsumex : ∑ v ∈ V₀, excess X θ v = ∑ v ∈ Xs, (edgeDeg X v - θ + 1) := by
      rw [hXsdef, sum_filter]; rfl
    have hpt : ∑ v ∈ Xs, (edgeDeg X v - θ + 1) + #Xs * θ = ∑ v ∈ Xs, edgeDeg X v + #Xs := by
      have h1 : ∑ v ∈ Xs, ((edgeDeg X v - θ + 1) + θ) = ∑ v ∈ Xs, (edgeDeg X v + 1) :=
        sum_congr rfl fun v hv => by have := (mem_filter.mp hv).2; omega
      have h2 : ∑ v ∈ Xs, ((edgeDeg X v - θ + 1) + θ) =
          ∑ v ∈ Xs, (edgeDeg X v - θ + 1) + #Xs * θ := by
        rw [sum_add_distrib (f := fun v => edgeDeg X v - θ + 1) (g := fun _ => θ), sum_const,
          smul_eq_mul]
      have h3 : ∑ v ∈ Xs, (edgeDeg X v + 1) = ∑ v ∈ Xs, edgeDeg X v + #Xs := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      omega
    rw [hsumex]
    have hθV : #V₀ + 1 ≤ θ := by omega
    have hXsV : Xs ⊆ V₀ := filter_subset _ _
    rcases Nat.lt_or_ge #Xs 4 with hlt4 | h4
    · rcases Nat.eq_zero_or_pos #Xs with h0 | hpos
      · rw [card_eq_zero.mp h0, sum_empty]; omega
      -- one to three high vertices: use that `G` is not critical
      by_contra hcon
      push Not at hcon
      have hXs3 : #Xs ≤ 3 := by omega
      have hXsne : Xs.Nonempty := card_pos.mp hpos
      have hdu : ∀ u ∈ Xs, (K : ℝ) ^ 2 * edgeDeg X u ≤
          (K : ℝ) ^ 2 * (#V₀ + δ + 1) + edgeDeg P u + 2 * ε * n := by
        intro u hu
        have h1 := hX_deg (i, i') u (hXsV hu)
        have e : (K : ℝ) ^ 2 * ((#V₀ : ℝ) + (edgeDeg P u + 2 * ε * n) / K ^ 2 + δ + 1) =
            (K : ℝ) ^ 2 * (#V₀ + δ + 1) + edgeDeg P u + 2 * ε * n := by
          field_simp
          ring
        calc (K : ℝ) ^ 2 * edgeDeg X u
            ≤ (K : ℝ) ^ 2 * ((#V₀ : ℝ) + (edgeDeg P u + 2 * ε * n) / K ^ 2 + δ + 1) :=
              mul_le_mul_of_nonneg_left h1 hK2.le
          _ = _ := e
      have hhigh : ∀ u ∈ Xs, 11 * D ≤ 40 * crossDeg G (A₀ ∪ A) u := by
        intro u hu
        have h1 := hdu u hu
        have h2 : ((θ + 1 : ℕ) : ℝ) ≤ edgeDeg X u := by exact_mod_cast (mem_filter.mp hu).2
        have h3 : (edgeDeg P u : ℝ) ≤ crossDeg G (A₀ ∪ A) u := by exact_mod_cast hdeg u
        have h4 : (K : ℝ) ^ 2 * ((θ + 1 : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 * edgeDeg X u :=
          mul_le_mul_of_nonneg_left h2 hK2.le
        push_cast at h4
        have : (11 * D : ℝ) ≤ 40 * crossDeg G (A₀ ∪ A) u := by
          linarith only [h1, h3, h4, hθD, hK2]
        exact_mod_cast this
      have hnb := noncrit_bound G hnc hXsne hXs3 hhigh
      have hnbR : (41 * D : ℝ) + 40 * ∑ u ∈ Xs, (crossDeg G (A₀ ∪ A) u : ℝ) <
          40 * #(pairs G (A₀ ∪ A) (A₀ ∪ A)ᶜ) + 11 * #Xs * D + 80 := by exact_mod_cast hnb
      have hPGR : (#(pairs G (A₀ ∪ A) (A₀ ∪ A)ᶜ) : ℝ) ≤ S + p := by exact_mod_cast hPG
      have hsum_cross : ∑ u ∈ Xs, (edgeDeg P u : ℝ) ≤ ∑ u ∈ Xs, (crossDeg G (A₀ ∪ A) u : ℝ) :=
        sum_le_sum fun u _ => by exact_mod_cast hdeg u
      have hsumdu : (K : ℝ) ^ 2 * ∑ u ∈ Xs, (edgeDeg X u : ℝ) ≤ ∑ u ∈ Xs, (edgeDeg P u : ℝ) +
          #Xs * ((K : ℝ) ^ 2 * (#V₀ + δ + 1) + 2 * ε * n) := by
        rw [mul_sum]
        calc ∑ u ∈ Xs, (K : ℝ) ^ 2 * edgeDeg X u
            ≤ ∑ u ∈ Xs, ((edgeDeg P u : ℝ) + ((K : ℝ) ^ 2 * (#V₀ + δ + 1) + 2 * ε * n)) :=
              sum_le_sum fun u hu => by linarith [hdu u hu]
          _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      have hconR : (#X : ℝ) + #Xs * θ < 2 * L + ∑ u ∈ Xs, (edgeDeg X u : ℝ) + #Xs := by
        have : #X + #Xs * θ < 2 * L + ∑ u ∈ Xs, edgeDeg X u + #Xs := by omega
        exact_mod_cast this
      -- the lower bound for `e(X)` from the slice
      have haσ := hpairs i i'
      rw [← hslice i i'] at haσ
      set a := #(P.filter fun q => σ₀ q = (i, i')) with ha
      have h1 : (S : ℝ) - 4 * ε * max (n : ℝ) S ≤ a * K ^ 2 := (div_le_iff₀ hK2).mp haσ
      have h2 : (a : ℝ) ≤ #X + K ^ 2 * (δ + 1) := by exact_mod_cast hcardS (i, i')
      have hdX : ∑ u ∈ Xs, (edgeDeg X u : ℝ) ≤ 3 * Δ₀ := by
        have : ∑ u ∈ Xs, edgeDeg X u ≤ #Xs * Δ₀ := by
          have := sum_le_card_nsmul Xs (fun u => edgeDeg X u) Δ₀
            (fun u hu => hb4 (i, i') u (hXsV hu))
          simpa using this
        have h' : #Xs * Δ₀ ≤ 3 * Δ₀ := Nat.mul_le_mul_right _ hXs3
        exact_mod_cast this.trans h'
      have hXsθ : (0 : ℝ) ≤ #Xs * θ := by positivity
      have hXs3R : (#Xs : ℝ) ≤ 3 := by exact_mod_cast hXs3
      have hM : max (n : ℝ) S ≤ Smax := by
        rcases le_total (S : ℝ) n with hSn | hSn
        · rw [max_eq_left hSn]; exact hSmax1
        · rw [max_eq_right hSn] at h1 ⊢
          have hXlt : (#X : ℝ) < 2 * L + 3 * Δ₀ + 3 := by
            linarith only [hconR, hdX, hXsθ, hXs3R]
          have e2 : (a : ℝ) * K ^ 2 ≤ (#X + K ^ 2 * (δ + 1)) * K ^ 2 :=
            mul_le_mul_of_nonneg_right h2 hK2.le
          have e3 : ((#X : ℝ) + K ^ 2 * (δ + 1)) * K ^ 2 <
              (2 * L + 3 * Δ₀ + 3 + K ^ 2 * (δ + 1)) * K ^ 2 :=
            mul_lt_mul_of_pos_right (by linarith only [hXlt]) hK2
          have e4 : (1 - 4 * ε) * (S : ℝ) < (1 - 4 * ε) * Smax := by
            linarith only [h1, e2, e3, hSmax2]
          exact (lt_of_mul_lt_mul_left e4 (by linarith only [hε4])).le
      have hεM : ε * max (n : ℝ) S ≤ ε * Smax := mul_le_mul_of_nonneg_left hM hε.le
      have hxsθ : (#Xs : ℝ) * (11 * D + 80 * ε * n + 40 * K ^ 2 * (#V₀ + δ + 2)) ≤
          #Xs * (40 * K ^ 2 * θ) := mul_le_mul_of_nonneg_left hθD (Nat.cast_nonneg _)
      have hK4 : (K : ℝ) ^ 4 = (K : ℝ) ^ 2 * (K : ℝ) ^ 2 := by ring
      have hDLR : (D : ℝ) = p + 2 * K ^ 2 * L := by exact_mod_cast hDL
      have hconK : (K : ℝ) ^ 2 * ((#X : ℝ) + #Xs * θ) <
          (K : ℝ) ^ 2 * (2 * L + ∑ u ∈ Xs, (edgeDeg X u : ℝ) + #Xs) :=
        mul_lt_mul_of_pos_left hconR hK2
      have h2K : (a : ℝ) * K ^ 2 ≤ (#X + K ^ 2 * (δ + 1)) * K ^ 2 :=
        mul_le_mul_of_nonneg_right h2 hK2.le
      linarith only [hconK, hsumdu, h1, h2K, hnbR, hPGR, hsum_cross, hεM, hxsθ, hD8, hK4, hDLR]
    -- four or more high vertices
    have hloopX : ∀ q ∈ X, q.1 ≠ q.2 := by
      intro q hq h
      have hqP := (mem_filter.mp hq).1
      simp only [hPdef, pairs, mem_filter, mem_univ, true_and] at hqP
      exact disjoint_left.mp hST hqP.1 (h ▸ hqP.2.1)
    have hs := sum_edgeDeg_eq_touch_add_inner X hloopX Xs
    have ht : #(X.filter fun q => q.1 ∈ Xs ∨ q.2 ∈ Xs) ≤ #X := card_filter_le _ _
    have hi : #(X.filter fun q => q.1 ∈ Xs ∧ q.2 ∈ Xs) ≤ #Xs * #V₀ := by
      rw [← card_product]
      exact card_le_card fun q hq => by
        have := (mem_filter.mp hq).2
        exact mem_product.mpr ⟨this.1, hXsV this.2⟩
    have hmul : 4 * (θ - 1 - #V₀) ≤ #Xs * (θ - 1 - #V₀) := Nat.mul_le_mul_right _ h4
    have hsplit : #Xs * θ = #Xs * (θ - 1 - #V₀) + #Xs * #V₀ + #Xs := by
      have e : θ = (θ - 1 - #V₀) + #V₀ + 1 := by omega
      conv_lhs => rw [e]
      ring
    omega
  -- (b5)
  have hb5 : ∀ i i' : Fin K, ∀ v ∈ V₀, (2 * L : ℝ) ≤
      (if v ∈ A₀ then neighboursIn (sliceGraph Gs sl i i') A v
        else neighboursIn (sliceGraph Gs sl i i') B v) +
      edgeDeg (P.filter fun q => κ₁ q = (i, i')) v + η := by
    intro i i' v hv
    have h1 := (hsl i i' v hv).2
    have h2 : (edgeDeg (P.filter fun q => σ₀ q = (i, i')) v : ℝ) ≤
        edgeDeg (P.filter fun q => κ₁ q = (i, i')) v + K ^ 2 * (δ + 1) := by
      exact_mod_cast hdegS (i, i') v
    have h3 : (2 * K ^ 2 * L : ℝ) ≤ neighboursIn Gs A v + neighboursIn Gs B v + #V₀ := by
      exact_mod_cast hV₀deg v hv
    have h4 : (2 * L : ℝ) - (#V₀ + 4 * ε * n) / K ^ 2 ≤
        (neighboursIn Gs A v + neighboursIn Gs B v - 4 * ε * n) / K ^ 2 := by
      have e : (2 * L : ℝ) - (#V₀ + 4 * ε * n) / K ^ 2 =
          (2 * K ^ 2 * L - #V₀ - 4 * ε * n) / K ^ 2 := by
        field_simp
        ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) hK2.le
    linarith [hη]
  refine ⟨sl, κ₁, hsym, hloc, fun σ => ⟨(hcnt σ).1, hlarge σ⟩, hb4, fun σ => hrec' σ, ?_, ?_⟩
  · intro i i' v hv
    have := hb5 i i' v (mem_union_left _ hv)
    simp only [hv, ↓reduceIte] at this
    exact_mod_cast this
  · intro i i' v hv
    have hvA : v ∉ A₀ := fun h => disjoint_left.mp hPart.disj_exc h hv
    have := hb5 i i' v (mem_union_right _ hv)
    simp only [hvA, ↓reduceIte] at this
    exact_mod_cast this

end CKLOT
