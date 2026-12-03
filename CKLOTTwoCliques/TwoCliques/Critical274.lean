/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CritSys
public import CKLOTTwoCliques.TwoCliques.CritFacts
public import CKLOTTwoCliques.TwoCliques.NonCrit16

/-!
# Lemma 2.7.4: the critical case with `e(A', B') ≥ D` (CKLOT, §3.3.3)

`lemma_2_7_4_core` (**proof of Lemma 2.7.4**, in terms of the exceptional graph
`G* = G - G[A] - G[B] - G₀`, given as `Gs`): `G*` decomposes into `K² L = (D - p)/2` edge-disjoint
Hamilton exceptional systems `J i i' s` (`s < L`, `L = L₁ + r`) with `ℓ = 1` (exactly two
`A'B'`-edges, (b1)), whose paths are paths of `G*`, such that for every `(i, i')` the systems
`J i i' s` with `s < L₁` are `(i, i')`-localized, and those with `s < t` have exactly one
`A'B'`-edge at every vertex of `Wb` ((b2)).

The degree conditions on the high-degree vertices are the global conditions `CritCaseOne` /
`CritCaseTwo` (one, resp. two or three, vertices of high `A'B'`-degree).

Steps: Lemma 3.3.1 (`lemma_3_3_1`) gives the slices, their pair sets and the exact degrees of
`w₁, w₂` in them; in every slice `crit_slice_classes` (Lemma 3.3.3) gives `L` classes and
`crit_slice_systems` turns them into candidates with `ℓ = 1`, the first `L₁` of them extended to
localized systems (Lemma 3.2.4); the remaining `K² r` candidates are extended by Lemma 3.2.5
(`lemma_3_2_5`) with the unused own-side edges.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore Crit

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 4000000 in
/-- **Lemma 2.7.4** (in terms of the exceptional graph `Gs = G*`; see the module docstring). -/
theorem lemma_2_7_4_core {Gs : SimpleGraph V} [DecidableRel Gs.Adj]
    {K m L L₁ r t δ₁ η ζ₀ ζu c₀ c₂ : ℕ} {ε₀ ε : ℝ} {A₀ B₀ : Finset V}
    {Acl Bcl : Fin K → Finset V}
    (hK : 0 < K) (hS : IsExcScheme Gs K m ε₀ ε A₀ B₀ Acl Bcl)
    (hA₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ A₀ ∧ v ∈ A₀))
    (hB₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ B₀ ∧ v ∈ B₀))
    (hGA : ∀ w ∈ A₀, neighboursIn Gs (clusterUnion Acl) w +
      edgeDeg (pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) w = 2 * K ^ 2 * L)
    (hGB : ∀ w ∈ B₀, neighboursIn Gs (clusterUnion Bcl) w +
      edgeDeg (pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) w = 2 * K ^ 2 * L)
    (hev : Even #(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)))
    (hεn : 4 * (K : ℝ) ^ 2 ≤ ε * Fintype.card V) (hε₀ : 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε ^ 2)
    (hε₀0 : 0 ≤ ε₀) (hε₀64 : ε₀ ≤ 1 / 64) (hsq : (8 : ℝ) ≤ √ε₀ * Fintype.card V)
    (hc₀ : ε₀ * Fintype.card V ≤ c₀)
    (hPn : #(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) ≤ Fintype.card V)
    (hP2 : 2 * K ^ 2 * L ≤ #(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)))
    (hζ₀ : 4 * ε * Fintype.card V ≤ K ^ 2 * ζ₀)
    (hδ₁ : 2 * (#(A₀ ∪ B₀) + ζ₀ + c₀) + ζ₀ + 4 ≤ δ₁)
    (hζu : #(A₀ ∪ B₀) + ζ₀ + δ₁ ≤ ζu) (hη : ζ₀ + K ^ 2 * ζu ≤ η)
    (hL : L = L₁ + r) (htr : t + r ≤ L) (hδr : δ₁ ≤ r)
    (hr : √ε₀ * Fintype.card V + η + δ₁ ≤ r)
    (hc₂ : 4 * #(A₀ ∪ B₀) + √ε₀ * Fintype.card V ≤ c₂)
    (hm : 2 * (#(A₀ ∪ B₀) + c₀) + (c₂ + 2 * #(A₀ ∪ B₀)) + K * K * (r + δ₁) <
      2 * (K * K * r))
    (w₁ w₂ : V) (hw₁ : w₁ ∈ A₀ ∪ B₀) (hw₁₂ : w₁ ≠ w₂)
    (hd₂ : 2 * edgeDeg (pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) w₂ ≤
      #(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)))
    (hfrozen : (∀ p ∈ pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl),
        (p.1 = w₁ ∨ p.2 = w₁) → (p.1 = w₂ ∨ p.2 = w₂) → False) ∨
      K ^ 2 ≤ edgeDeg (pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) w₂)
    (Wb W₃ : Finset V)
    (hcase : (Wb = {w₁} ∧ CritCaseOne (A₀ ∪ B₀)
        (edgeDeg (pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl))) (K ^ 2)
        #(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) L t r c₀ ζu w₁) ∨
      (Wb = {w₁, w₂} ∧ CritCaseTwo (A₀ ∪ B₀)
        (edgeDeg (pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl))) (K ^ 2)
        #(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) L t r c₀ ζu (K ^ 2 * ζu)
        w₁ w₂ W₃)) :
    ∃ J : Fin K → Fin K → ℕ → ExcSys V,
      (∀ i i', ∀ s < L, IsHES (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ ε₀
          (Fintype.card V) (J i i' s) ∧
        ∀ q ∈ (J i i' s).paths, Link Gs.Adj q.src q.inner q.tgt) ∧
      (∀ i i' j j', ∀ s < L, ∀ s' < L, (i, i', s) ≠ (j, j', s') →
        ∀ e ∈ (J i i' s).edges, e ∉ (J j j' s').edges) ∧
      (∀ u v, Gs.Adj u v → ∃ i i', ∃ s < L, s(u, v) ∈ (J i i' s).edges) ∧
      (∀ i i', ∀ s < L₁, (J i i' s).IsLocalized A₀ B₀ (Acl i) (Bcl i')) ∧
      (∀ i i', ∀ s < L, (J i i' s).ℓ = 1) ∧
      (∀ i i', ∀ s < t, ∀ w ∈ Wb,
        edgeDeg ((pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)).filter
          fun p => s(p.1, p.2) ∈ (J i i' s).edges) w = 1) ∧
      (∀ i i', ∀ s < t,
        ∃ p q : V × V, p ≠ q ∧ p.1 ∈ A₀ ∪ clusterUnion Acl ∧ p.2 ∈ B₀ ∪ clusterUnion Bcl ∧
          q.1 ∈ A₀ ∪ clusterUnion Acl ∧ q.2 ∈ B₀ ∪ clusterUnion Bcl ∧
          s(p.1, p.2) ∈ (J i i' s).edges ∧ s(q.1, q.2) ∈ (J i i' s).edges ∧
          ∀ a ∈ A₀ ∪ clusterUnion Acl, ∀ b ∈ B₀ ∪ clusterUnion Bcl,
            s(a, b) ∈ (J i i' s).edges → (a, b) = p ∨ (a, b) = q) := by
  classical
  -- Lemma 3.3.1
  have htop₁ : edgeDeg (pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) w₁ ≤
      K ^ 2 * L := by
    rcases hcase with ⟨-, h⟩ | ⟨-, h⟩
    · exact h.top
    · exact h.top₁
  have hd₁ : 2 * edgeDeg (pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) w₁ ≤
      #(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) := by nlinarith
  have hboth := card_both_le_one (S := A₀ ∪ clusterUnion Acl) (T := B₀ ∪ clusterUnion Bcl)
    (partition_disjoint hS.partition) (X := pairs Gs (A₀ ∪ clusterUnion Acl)
      (B₀ ∪ clusterUnion Bcl)) (fun p hp => by
        simp only [pairs, mem_filter, mem_univ, true_and] at hp
        exact ⟨hp.1, hp.2.1⟩) hw₁₂
  obtain ⟨sl, κ, hsym, hloc, ha3, ha4, hfilt, hsize, hdeg₁, hdeg₂, -, hin⟩ :=
    lemma_3_3_1 Gs hK hS hA₀ hB₀ hεn hε₀ hev w₁ w₂ hd₁ hd₂ hfrozen hboth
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
  have hAV : Disjoint (A ∪ B) V₀ := by
    refine disjoint_left.mpr fun v h h' => ?_
    rcases mem_union.mp h with h | h
    · obtain ⟨j, hj⟩ := mem_clusterUnion.mp h
      exact disjoint_left.mp (hPart.disj_A_exc j) hj h'
    · obtain ⟨j, hj⟩ := mem_clusterUnion.mp h
      exact disjoint_left.mp (hPart.disj_B_exc j) hj h'
  have hcov : ∀ x, x ∈ V₀ ∨ x ∈ A ∪ B := by
    intro x
    rcases hPart.cover x with h | h | ⟨j, h | h⟩
    · exact Or.inl (mem_union_left _ h)
    · exact Or.inl (mem_union_right _ h)
    · exact Or.inr (mem_union_left _ (mem_clusterUnion.mpr ⟨j, h⟩))
    · exact Or.inr (mem_union_right _ (mem_clusterUnion.mpr ⟨j, h⟩))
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
  -- the arithmetic of the slices
  have hK2 : 0 < K ^ 2 := by positivity
  have hcard : Fintype.card (Fin K × Fin K) = K ^ 2 := by simp [sq]
  have hcpos : 0 < Fintype.card (Fin K × Fin K) := by rw [hcard]; exact hK2
  have hεn0 : 0 ≤ ε * n := le_trans (by positivity) hεn
  have hx2e : 2 * ε * n ≤ (K : ℝ) ^ 2 * ζ₀ := by
    have : (4 * ε * n : ℝ) ≤ ((K ^ 2 * ζ₀ : ℕ) : ℝ) := by exact_mod_cast hζ₀
    push_cast at this
    nlinarith
  have hSPP : ∀ i i', pairs (sliceGraph Gs sl i i') (A₀ ∪ A) (B₀ ∪ B) ⊆ P := fun i i' => by
    rw [← hfilt i i']; exact filter_subset _ _
  have hx2 : ∀ i i', 2 * L ≤ #(P.filter fun q => κ q = (i, i')) := fun i i' => by
    rw [hsize]
    exact two_mul_le_sliceSize hcpos (by rw [hcard]; exact hP2) _
  have hxev : ∀ i i', Even #(P.filter fun q => κ q = (i, i')) := fun i i' => by
    rw [hsize]; exact even_sliceSize _ _
  have hxup : ∀ i i', K ^ 2 * #(P.filter fun q => κ q = (i, i')) ≤ #P + 2 * K ^ 2 := fun i i' => by
    rw [hsize]
    have := mul_sliceSize_le (I := Fin K × Fin K) #P (i, i')
    rwa [hcard] at this
  have hxlo : ∀ i i', #P < K ^ 2 * #(P.filter fun q => κ q = (i, i')) + 2 * K ^ 2 := fun i i' => by
    rw [hsize]
    have := lt_mul_sliceSize hcpos #P (i, i')
    rwa [hcard] at this
  have hT₁ : ∀ i i', K ^ 2 * edgeDeg (P.filter fun q => κ q = (i, i')) w₁ < edgeDeg P w₁ + K ^ 2 ∧
      edgeDeg P w₁ < K ^ 2 * edgeDeg (P.filter fun q => κ q = (i, i')) w₁ + K ^ 2 := fun i i' => by
    rw [hdeg₁]
    have h1 := mul_degTarget_lt hcpos (edgeDeg P w₁) (i, i')
    have h2 := lt_mul_degTarget hcpos (edgeDeg P w₁) (i, i')
    rw [hcard] at h1 h2
    exact ⟨h1, h2⟩
  have hT₂ : ∀ i i', K ^ 2 * edgeDeg (P.filter fun q => κ q = (i, i')) w₂ < edgeDeg P w₂ + K ^ 2 ∧
      edgeDeg P w₂ < K ^ 2 * edgeDeg (P.filter fun q => κ q = (i, i')) w₂ + K ^ 2 := fun i i' => by
    rw [hdeg₂]
    have h1 := mul_degTarget_lt hcpos (edgeDeg P w₂) (i, i')
    have h2 := lt_mul_degTarget hcpos (edgeDeg P w₂) (i, i')
    rw [hcard] at h1 h2
    exact ⟨h1, h2⟩
  -- degrees of the vertices of `V₀` in the slice graphs
  have hsd : ∀ i i', ∀ v ∈ V₀, K ^ 2 * edgeDeg (pairs (sliceGraph Gs sl i i') (A₀ ∪ A) (B₀ ∪ B)) v ≤
        edgeDeg P v + K ^ 2 * (#V₀ + ζ₀) ∧
      edgeDeg P v ≤
        K ^ 2 * (edgeDeg (pairs (sliceGraph Gs sl i i') (A₀ ∪ A) (B₀ ∪ B)) v + #V₀ + ζ₀) := by
    intro i i' v hv
    rcases mem_union.mp hv with h | h
    · rw [hPdef, edgeDeg_pairs_left _ hST (mem_union_left _ h),
        edgeDeg_pairs_left _ hST (mem_union_left _ h)]
      obtain ⟨a, b⟩ := nbr_approx Gs (sliceGraph Gs sl i i') hBB₀.symm v hK
        (ha4 i i' v hv).2 hx2e
      have hc : #B₀ ≤ #V₀ := card_le_card subset_union_right
      have hc' := Nat.mul_le_mul_left (K ^ 2) hc
      constructor <;> nlinarith
    · rw [hPdef, edgeDeg_pairs_right _ hST (mem_union_left _ h),
        edgeDeg_pairs_right _ hST (mem_union_left _ h)]
      obtain ⟨a, b⟩ := nbr_approx Gs (sliceGraph Gs sl i i') hAA₀.symm v hK
        (ha4 i i' v hv).1 hx2e
      have hc : #A₀ ≤ #V₀ := card_le_card subset_union_left
      have hc' := Nat.mul_le_mul_left (K ^ 2) hc
      constructor <;> nlinarith
  -- the pairs which changed slice
  have hbad : ∀ i i',
      #((P.filter fun q => κ q = (i, i')).filter fun q => ¬ sl q.1 q.2 = (i, i')) ≤ δ₁ := by
    intro i i'
    have h := hin (i, i')
    dsimp only at h
    rw [filter_filter]
    refine h.trans ?_
    have happ : ∀ w, (K ^ 2 * edgeDeg (pairs (sliceGraph Gs sl i i') (A₀ ∪ A) (B₀ ∪ B)) w ≤
          edgeDeg P w + K ^ 2 * (#V₀ + ζ₀) ∧
        edgeDeg P w ≤
          K ^ 2 * (edgeDeg (pairs (sliceGraph Gs sl i i') (A₀ ∪ A) (B₀ ∪ B)) w + (#V₀ + ζ₀))) ∨
        (edgeDeg P w ≤ c₀ ∧
          edgeDeg (pairs (sliceGraph Gs sl i i') (A₀ ∪ A) (B₀ ∪ B)) w ≤ edgeDeg P w) := by
      intro w
      rcases hcov w with hw | hw
      · left
        obtain ⟨a, b⟩ := hsd i i' w hw
        exact ⟨a, by rw [← add_assoc]; exact b⟩
      · exact Or.inr ⟨hPclu w hw, edgeDeg_mono (hSPP i i') w⟩
    have e1 := diff_le_of_approx (a := degTarget (edgeDeg P w₁) (i, i')) hK2 (by
      have := mul_degTarget_lt hcpos (edgeDeg P w₁) (i, i'); rwa [hcard] at this)
      (by have := lt_mul_degTarget hcpos (edgeDeg P w₁) (i, i'); rwa [hcard] at this)
      (happ w₁)
    have e2 := diff_le_of_approx (a := degTarget (edgeDeg P w₂) (i, i')) hK2 (by
      have := mul_degTarget_lt hcpos (edgeDeg P w₂) (i, i'); rwa [hcard] at this)
      (by have := lt_mul_degTarget hcpos (edgeDeg P w₂) (i, i'); rwa [hcard] at this)
      (happ w₂)
    -- the size of the slice graph
    have e3 : sliceSize #P (i, i') ≤
        #(pairs (sliceGraph Gs sl i i') (A₀ ∪ A) (B₀ ∪ B)) + ζ₀ + 2 := by
      have h3 := ha3 i i'
      have hmax : max (n : ℝ) (#P : ℝ) = n := max_eq_left (by exact_mod_cast hPn)
      rw [hmax] at h3
      have hK2r : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
      rw [div_le_iff₀ hK2r] at h3
      have h4 : (#P : ℝ) ≤
          ((K ^ 2 * (#(pairs (sliceGraph Gs sl i i') (A₀ ∪ A) (B₀ ∪ B)) + ζ₀) : ℕ) : ℝ) := by
        have : (4 * ε * n : ℝ) ≤ ((K ^ 2 * ζ₀ : ℕ) : ℝ) := by exact_mod_cast hζ₀
        push_cast at this ⊢
        nlinarith
      have h5 : #P ≤ K ^ 2 * (#(pairs (sliceGraph Gs sl i i') (A₀ ∪ A) (B₀ ∪ B)) + ζ₀) := by
        exact_mod_cast h4
      have h6 := mul_sliceSize_le (I := Fin K × Fin K) #P (i, i')
      rw [hcard] at h6
      exact le_of_mul_lt_mul_succ (k := K ^ 2) (by nlinarith)
    omega
  -- upper bounds for the degrees in the slices
  have hup : ∀ i i', ∀ v ∈ V₀,
      K ^ 2 * edgeDeg (P.filter fun q => κ q = (i, i')) v ≤ edgeDeg P v + K ^ 2 * ζu := by
    intro i i' v hv
    have h1 : edgeDeg (P.filter fun q => κ q = (i, i')) v ≤
        edgeDeg (pairs (sliceGraph Gs sl i i') (A₀ ∪ A) (B₀ ∪ B)) v + δ₁ := by
      have e : (P.filter fun q => κ q = (i, i')) =
          (P.filter fun q => κ q = (i, i')).filter (fun q => sl q.1 q.2 = (i, i')) ∪
          (P.filter fun q => κ q = (i, i')).filter (fun q => ¬ sl q.1 q.2 = (i, i')) :=
        (filter_union_filter_not_eq _ _).symm
      have a := edgeDeg_union_le
        ((P.filter fun q => κ q = (i, i')).filter (fun q => sl q.1 q.2 = (i, i')))
        ((P.filter fun q => κ q = (i, i')).filter (fun q => ¬ sl q.1 q.2 = (i, i'))) v
      rw [← e] at a
      have b :
          edgeDeg ((P.filter fun q => κ q = (i, i')).filter (fun q => sl q.1 q.2 = (i, i'))) v ≤
          edgeDeg (pairs (sliceGraph Gs sl i i') (A₀ ∪ A) (B₀ ∪ B)) v := by
        refine edgeDeg_mono ?_ v
        intro q hq
        obtain ⟨hqX, hqs⟩ := mem_filter.mp hq
        rw [← hfilt i i']
        exact mem_filter.mpr ⟨(mem_filter.mp hqX).1, hqs⟩
      have c := (edgeDeg_le_card _ v).trans (hbad i i')
      omega
    obtain ⟨a, -⟩ := hsd i i' v hv
    nlinarith
  -- lower bounds for the degrees in the slices
  have hlo : ∀ i i', ∀ v ∈ V₀,
      edgeDeg P v ≤ K ^ 2 * (edgeDeg (P.filter fun q => κ q = (i, i')) v + K ^ 2 * ζu) := by
    intro i i' v hv
    refine le_mul_of_sum (fun σ : Fin K × Fin K => edgeDeg (P.filter fun q => κ q = σ) v) hcard ?_
      (fun σ => hup σ.1 σ.2 v hv) (i, i')
    exact (edgeDeg_eq_sum_of_partition univ (fun σ : Fin K × Fin K => P.filter fun q => κ q = σ) P
      (fun σ _ σ' _ hσ => disjoint_filter.mpr fun q _ h1 h2 => hσ (h1.symm.trans h2))
      (fun σ _ => filter_subset _ _)
      (fun q hq => ⟨κ q, mem_univ _, mem_filter.mpr ⟨hq, rfl⟩⟩) v).symm
  -- the degree conditions of Lemma 3.2.4
  have hb5 : ∀ i i', ∀ (Y : Finset V) (v : V), v ∈ V₀ →
      neighboursIn Gs Y v + edgeDeg P v = 2 * K ^ 2 * L →
      |(neighboursIn (sliceGraph Gs sl i i') Y v : ℝ) - neighboursIn Gs Y v / (K : ℝ) ^ 2| ≤
        2 * ε * n / (K : ℝ) ^ 2 →
      2 * L ≤ neighboursIn (sliceGraph Gs sl i i') Y v +
        edgeDeg (P.filter fun q => κ q = (i, i')) v + η := by
    intro i i' Y v hv hG happ
    obtain ⟨-, b⟩ := nbr_approx Gs (sliceGraph Gs sl i i') (disjoint_empty_left Y) v hK happ hx2e
    simp only [empty_union, card_empty, add_zero] at b
    have c := hlo i i' v hv
    have : K ^ 2 * (2 * L) ≤ K ^ 2 * (neighboursIn (sliceGraph Gs sl i i') Y v +
        edgeDeg (P.filter fun q => κ q = (i, i')) v + η) := by
      nlinarith [Nat.mul_le_mul_left (K ^ 2) hη]
    exact Nat.le_of_mul_le_mul_left this hK2
  -- Lemma 3.3.3 and Steps 2 and 3 in every slice
  have hslices : ∀ i i' : Fin K, ∃ (C : ℕ → Finset (V × V)) (F : ℕ → ExcCand V)
      (J : ℕ → ExcSys V),
      (∀ j < L, C j ⊆ (P.filter fun q => κ q = (i, i'))) ∧
      (∀ q ∈ (P.filter fun q => κ q = (i, i')), ∃ j < L, q ∈ C j) ∧
      (∀ j < L, ∀ j' < L, j ≠ j' → ∀ q ∈ C j, q ∉ C j') ∧
      (∀ j < L, IsESC A A₀ B B₀ ε₀ n (F j) ∧ (F j).ℓ = 1) ∧
      (∀ j < L, ∀ e, (∃ l ∈ (F j).paths, e ∈ pathEdges l) ↔ ∃ q ∈ C j, e = s(q.1, q.2)) ∧
      (∀ j < L, ∀ l ∈ (F j).paths, l.IsChain fun u v => (u, v) ∈ C j ∨ (v, u) ∈ C j) ∧
      (∀ j < L₁, ∀ q ∈ C j, sl q.1 q.2 = (i, i')) ∧ (∀ j < t, ∀ w ∈ Wb, edgeDeg (C j) w = 1) ∧
      (∀ v ∈ A₀ ∪ B₀, ∑ j ∈ Ico L₁ L, edgeDeg (C j) v ≤ r + δ₁) ∧
      (∀ j < L₁, IsSys324 (sliceGraph Gs sl i i') A A₀ B B₀ ε₀ (C j) (F j) (J j)) ∧
      (∀ j < L₁, ∀ j' < L₁, j ≠ j' → ∀ e ∈ (J j).edges, e ∉ (J j').edges) ∧
      (∀ j < t, #(C j) = 2) := by
    intro i i'
    have hXsub : (P.filter fun q => κ q = (i, i')) ⊆ P := filter_subset _ _
    have hXE : ∀ q ∈ (P.filter fun q => κ q = (i, i')), q.1 ∈ A ∪ A₀ ∧ q.2 ∈ B ∪ B₀ := fun q hq =>
      ⟨(hPmem q (hXsub hq)).1, (hPmem q (hXsub hq)).2.1⟩
    have hends : ∀ q ∈ (P.filter fun q => κ q = (i, i')),
        (q.1 ∈ A ∪ B ∨ q.1 ∈ V₀) ∧ (q.2 ∈ A ∪ B ∨ q.2 ∈ V₀) := by
      intro q hq
      obtain ⟨h1, h2⟩ := hXE q hq
      refine ⟨?_, ?_⟩
      · rcases mem_union.mp h1 with h | h
        · exact Or.inl (mem_union_left _ h)
        · exact Or.inr (mem_union_left _ h)
      · rcases mem_union.mp h2 with h | h
        · exact Or.inl (mem_union_right _ h)
        · exact Or.inr (mem_union_right _ h)
    have hcls := crit_slice_classes hSTP (P.filter fun q => κ q = (i, i')) hXE hends hAV
      (edgeDeg P) hK2
      (hx2 i i') (hxev i i') (hxup i i') (hxlo i i') (hup i i') (hlo i i')
      (fun x hx => (edgeDeg_mono hXsub x).trans (hPclu x hx)) w₁ w₂ hw₁
      (hT₁ i i').1 (hT₁ i i').2 (hT₂ i i').1 (hT₂ i i').2 Wb W₃ hcase
    exact crit_slice_systems hParts hε₀0 hε₀64 hV₀ hsq (sliceGraph Gs sl i i') hXE
      (fun q => sl q.1 q.2 = (i, i')) hL htr (hbad i i') hδr Wb hcls
      (fun v hv => hb5 i i' A v (mem_union_left _ hv) (hGA v hv) (ha4 i i' v
        (mem_union_left _ hv)).1)
      (fun v hv => hb5 i i' B v (mem_union_right _ hv) (hGB v hv) (ha4 i i' v
        (mem_union_right _ hv)).2) hr
  choose C F J3 hC using hslices
  have hCX : ∀ i i', ∀ j < L, C i i' j ⊆ P.filter fun q => κ q = (i, i') :=
    fun i i' => (hC i i').1
  have hCcov : ∀ i i', ∀ q ∈ P.filter (fun q => κ q = (i, i')), ∃ j < L, q ∈ C i i' j :=
    fun i i' => (hC i i').2.1
  have hCdisj : ∀ i i', ∀ j < L, ∀ j' < L, j ≠ j' → ∀ q ∈ C i i' j, q ∉ C i i' j' :=
    fun i i' => (hC i i').2.2.1
  have hFj : ∀ i i', ∀ j < L, IsESC A A₀ B B₀ ε₀ n (F i i' j) ∧ (F i i' j).ℓ = 1 :=
    fun i i' => (hC i i').2.2.2.1
  have hFE : ∀ i i', ∀ j < L, ∀ e, (∃ l ∈ (F i i' j).paths, e ∈ pathEdges l) ↔
      ∃ q ∈ C i i' j, e = s(q.1, q.2) := fun i i' => (hC i i').2.2.2.2.1
  have hch : ∀ i i', ∀ j < L, ∀ l ∈ (F i i' j).paths,
      l.IsChain fun u v => (u, v) ∈ C i i' j ∨ (v, u) ∈ C i i' j :=
    fun i i' => (hC i i').2.2.2.2.2.1
  have hCloc : ∀ i i', ∀ j < L₁, ∀ q ∈ C i i' j, sl q.1 q.2 = (i, i') :=
    fun i i' => (hC i i').2.2.2.2.2.2.1
  have hWb : ∀ i i', ∀ j < t, ∀ w ∈ Wb, edgeDeg (C i i' j) w = 1 :=
    fun i i' => (hC i i').2.2.2.2.2.2.2.1
  have hlast : ∀ i i', ∀ v ∈ A₀ ∪ B₀, ∑ j ∈ Ico L₁ L, edgeDeg (C i i' j) v ≤ r + δ₁ :=
    fun i i' => (hC i i').2.2.2.2.2.2.2.2.1
  have hJ : ∀ i i', ∀ j < L₁,
      IsSys324 (sliceGraph Gs sl i i') A A₀ B B₀ ε₀ (C i i' j) (F i i' j) (J3 i i' j) :=
    fun i i' => (hC i i').2.2.2.2.2.2.2.2.2.1
  have hJd : ∀ i i', ∀ j < L₁, ∀ j' < L₁, j ≠ j' → ∀ e ∈ (J3 i i' j).edges,
      e ∉ (J3 i i' j').edges := fun i i' => (hC i i').2.2.2.2.2.2.2.2.2.2.1
  have hC2 : ∀ i i', ∀ j < t, #(C i i' j) = 2 := fun i i' => (hC i i').2.2.2.2.2.2.2.2.2.2.2
  have hL₁L : L₁ ≤ L := by omega
  have hCP : ∀ i i', ∀ j < L, ∀ q ∈ C i i' j, q ∈ P ∧ κ q = (i, i') :=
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
  have hr0 : 0 < r := by
    have : (0 : ℝ) < r := lt_of_lt_of_le (by
      have := Real.sqrt_nonneg ε₀
      have h8 : (0 : ℝ) < √ε₀ * n := by linarith
      have : (0 : ℝ) ≤ η := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ δ₁ := Nat.cast_nonneg _
      linarith) hr
    exact_mod_cast this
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
      K * K * (r + δ₁) := by
    intro w hw
    rw [hd4 w]
    have := sum_le_card_nsmul (univ : Finset (Fin K × Fin K))
      (fun σ => ∑ j ∈ Ico L₁ L, edgeDeg (C σ.1 σ.2 j) w) (r + δ₁)
      (fun σ _ => hlast σ.1 σ.2 w hw)
    simpa [Fintype.card_prod, Fintype.card_fin] using this
  -- the degree count of Lemma 3.2.5 (iv)
  have hdeg0 : ∀ w ∈ A₀ ∪ B₀, #(R.filter fun q => q.1 = w) +
      ∑ t' ∈ range (K * K * r), edgeDeg (E4 t') w = 2 * (K * K * r) := by
    intro w hw
    obtain ⟨Xs, Y, hw', hXside, hnbr⟩ : ∃ Xs Y : Finset V,
        ((w ∈ A₀ ∧ Xs = A ∧ Y = B ∪ B₀) ∨ (w ∈ B₀ ∧ Xs = B ∧ Y = A ∪ A₀)) ∧
        (∀ x ∈ Xs, (w ∈ A₀ ∧ x ∈ A) ∨ (w ∈ B₀ ∧ x ∈ B)) ∧
        neighboursIn Gs Xs w + edgeDeg P w = 2 * K ^ 2 * L := by
      rcases mem_union.mp hw with h | h
      · exact ⟨A, B ∪ B₀, Or.inl ⟨h, rfl, rfl⟩, fun x hx => Or.inl ⟨h, hx⟩, hGA w h⟩
      · exact ⟨B, A ∪ A₀, Or.inr ⟨h, rfl, rfl⟩, fun x hx => Or.inr ⟨h, hx⟩, hGB w h⟩
    set I3 := (univ : Finset (Fin K × Fin K)) ×ˢ range L₁ with hI3
    set own : (Fin K × Fin K) × ℕ → Finset V := fun x =>
      Xs.filter fun y => s(w, y) ∈ (J3 x.1.1 x.1.2 x.2).edges with hown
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
    set NX := (Gs.neighborFinset w).filter (· ∈ Xs) with hNX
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
        have hq2X : q.2 ∈ Xs := by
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
    have hRU : #(R.filter fun q => q.1 = w) + #U = neighboursIn Gs Xs w := by
      rw [hR, card_sdiff_add_card_eq_card hUN]
      rfl
    -- the cross degree of `w`
    have hPw : edgeDeg P w = ∑ σ : Fin K × Fin K,
        (∑ j ∈ range L₁, edgeDeg (C σ.1 σ.2 j) w + ∑ j ∈ Ico L₁ L, edgeDeg (C σ.1 σ.2 j) w) := by
      rw [edgeDeg_eq_sum_of_partition univ (fun σ => P.filter fun q => κ q = σ) P
        (fun σ _ σ' _ hσ => disjoint_filter.mpr fun q _ h1 h2 => hσ (h1.symm.trans h2))
        (fun σ _ => filter_subset _ _)
        (fun q hq => ⟨κ q, mem_univ _, mem_filter.mpr ⟨hq, rfl⟩⟩) w]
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
    (fun t' _ => ⟨(hFj _ _ _ (hj4 t')).1, by rw [(hFj _ _ _ (hj4 t')).2]; exact one_pos⟩)
    (fun t' _ => hCE _ _ _ (hj4 t'))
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
  have hF4Of : ∀ i i' s, L₁ ≤ s → s < L → F4 (tOf i i' s) = F i i' s := by
    intro i i' s h1 h2
    simp only [F4, hdecOf i i' s h1 h2]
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
    fun u v huv => ?_, fun i i' s hs v hv => ?_, fun i i' s hs => ?_, fun i i' s hs w hw => ?_,
    fun i i' s hs => ?_⟩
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
      obtain ⟨j, hj, hqj⟩ := hCcov (κ q).1 (κ q).2 q (mem_filter.mpr ⟨hq, rfl⟩)
      refine ⟨(κ q).1, (κ q).2, j, hj, ?_⟩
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
  · -- `ℓ = 1`
    by_cases h : s < L₁
    · rw [hJf3 i i' s h, (hJ i i' s h).ell]
      exact (hFj i i' s hs).2
    · rw [hJf4 i i' s (by omega), (hJ4 _ (htlt i i' s)).2.1, hF4Of i i' s (by omega) hs]
      exact (hFj i i' s hs).2
  · -- degree one at the vertices of `Wb`
    have hs1 : s < L₁ := by omega
    have heq : P.filter (fun p => s(p.1, p.2) ∈ (J3 i i' s).edges) = C i i' s := by
      ext p
      constructor
      · intro hp
        obtain ⟨hpP, he⟩ := mem_filter.mp hp
        rcases (hJ i i' s hs1).edges _ he with ⟨q, hq, heq⟩ | ⟨u, v, hn, heq⟩
        · have := horient p q (hPmem p hpP).1 (hCE i i' s (by omega) q hq).2 heq
          rw [this]; exact hq
        · exact (sym2_eq_cross_false hSTP hn.sides (hPmem p hpP).1 (hPmem p hpP).2.1
            heq.symm).elim
      · intro hq
        exact mem_filter.mpr ⟨(hCP i i' s (by omega) p hq).1, (hJ i i' s hs1).cross p hq⟩
    show edgeDeg (P.filter fun p => s(p.1, p.2) ∈ (Jf i i' s).edges) w = 1
    rw [hJf3 i i' s hs1, heq]
    exact hWb i i' s hs w hw

  · -- exactly two `A'B'`-edges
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
