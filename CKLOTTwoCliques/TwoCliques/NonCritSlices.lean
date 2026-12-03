/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Slices

/-!
# Symmetric slices (CKLOT, Lemma 2.5.2 with every edge in a slice)

`exists_slices` (Lemma 2.5.2, `Slices.lean`) does not state that every edge of `G` lies in some
slice. Its slice index `sliceIdx` is symmetric on the edges of `G` when there are no edges inside
`A₀`, inside `B₀`, inside `A` or inside `B` (`sliceIdx_symm`), so every edge lies in exactly one
slice. `exists_slices_symm` is `exists_slices` with this additional conclusion (same proof).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore OverfullWork.UniformSubsetSampling

section SymmSlices

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {K m : ℕ} {ε₀ ε : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}

omit [DecidableRel G.Adj] in
/-- The slice index is symmetric on the edges of `G`. -/
theorem sliceIdx_symm (d0 : Fin K) (D : SliceData V K) (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl)
    (noA : ∀ u v, G.Adj u v → ¬ (u ∈ clusterUnion Acl ∧ v ∈ clusterUnion Acl))
    (noB : ∀ u v, G.Adj u v → ¬ (u ∈ clusterUnion Bcl ∧ v ∈ clusterUnion Bcl))
    (hA₀ : ∀ u v, G.Adj u v → ¬ (u ∈ A₀ ∧ v ∈ A₀))
    (hB₀ : ∀ u v, G.Adj u v → ¬ (u ∈ B₀ ∧ v ∈ B₀)) {u v : V} (h : G.Adj u v) :
    sliceIdx A₀ B₀ Acl Bcl d0 D u v = sliceIdx A₀ B₀ Acl Bcl d0 D v u := by
  by_cases hu : u ∈ A₀
  · have hv : v ∉ A₀ := fun hv => hA₀ u v h ⟨hu, hv⟩
    have := sliceIdx_A₀ (B₀ := B₀) (Acl := Acl) (Bcl := Bcl) d0 D hu hv
    rw [this.1, this.2]
  by_cases hv : v ∈ A₀
  · have := sliceIdx_A₀ (B₀ := B₀) (Acl := Acl) (Bcl := Bcl) d0 D hv hu
    rw [this.1, this.2]
  by_cases hu' : u ∈ B₀
  · have hv' : v ∉ B₀ := fun hv' => hB₀ u v h ⟨hu', hv'⟩
    have := sliceIdx_B₀ d0 D hP hu' hv hv'
    rw [this.1, this.2]
  by_cases hv' : v ∈ B₀
  · have := sliceIdx_B₀ d0 D hP hv' hu hu'
    rw [this.1, this.2]
  rcases hP.cover u with h1 | h1 | ⟨i, hi | hi⟩
  · exact absurd h1 hu
  · exact absurd h1 hu'
  · rcases hP.cover v with h2 | h2 | ⟨j, hj | hj⟩
    · exact absurd h2 hv
    · exact absurd h2 hv'
    · exact absurd ⟨mem_clusterUnion.mpr ⟨i, hi⟩, mem_clusterUnion.mpr ⟨j, hj⟩⟩ (noA u v h)
    · have := sliceIdx_AB d0 D hP hi hj
      rw [this.1, this.2]
  · rcases hP.cover v with h2 | h2 | ⟨j, hj | hj⟩
    · exact absurd h2 hv
    · exact absurd h2 hv'
    · have := sliceIdx_AB d0 D hP hj hi
      rw [this.1, this.2]
    · exact absurd ⟨mem_clusterUnion.mpr ⟨i, hi⟩, mem_clusterUnion.mpr ⟨j, hj⟩⟩ (noB u v h)

/-- **Lemma 2.5.2 with symmetric slices.** As `exists_slices` (same hypotheses plus no edges inside
`B₀`), and moreover `σ u v = σ v u` for every edge `uv` of `G`, so that every edge of `G` lies in
exactly one slice. -/
theorem exists_slices_symm (hK : 0 < K) (hS : IsExcScheme G K m ε₀ ε A₀ B₀ Acl Bcl)
    (hA₀ : ∀ u v, G.Adj u v → ¬ (u ∈ A₀ ∧ v ∈ A₀))
    (hB₀ : ∀ u v, G.Adj u v → ¬ (u ∈ B₀ ∧ v ∈ B₀))
    (hεn : 4 * (K : ℝ) ^ 2 ≤ ε * Fintype.card V) (hε₀ : 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε ^ 2) :
    ∃ σ : V → V → Fin K × Fin K, (∀ u v, G.Adj u v → σ u v = σ v u) ∧
      (∀ i i' j j' u v, (sliceGraph G σ i i').Adj u v → (sliceGraph G σ j j').Adj u v →
        i = j ∧ i' = j') ∧
      (∀ i i' u v, (sliceGraph G σ i i').Adj u v → u ∈ A₀ ∪ B₀ ∪ Acl i ∪ Bcl i') ∧
      (∀ i i', ((#(pairs G (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) : ℝ) -
          4 * ε * max (Fintype.card V : ℝ)
            (#(pairs G (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)))) / K ^ 2 ≤
        #(pairs (sliceGraph G σ i i') (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl))) ∧
      (∀ i i', ∀ v ∈ A₀ ∪ B₀,
        |(neighboursIn (sliceGraph G σ i i') (clusterUnion Acl) v : ℝ) -
          neighboursIn G (clusterUnion Acl) v / K ^ 2| ≤ 2 * ε * Fintype.card V / K ^ 2 ∧
        |(neighboursIn (sliceGraph G σ i i') (clusterUnion Bcl) v : ℝ) -
          neighboursIn G (clusterUnion Bcl) v / K ^ 2| ≤ 2 * ε * Fintype.card V / K ^ 2) := by
  classical
  set n := Fintype.card V with hn
  have hP := hS.partition
  set d0 : Fin K := ⟨0, hK⟩
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hεn0 : 0 < ε * n := by nlinarith
  have hε : 0 < ε := by
    by_contra h
    push Not at h
    nlinarith
  set t : ℝ := ε * n / (2 * (K : ℝ) ^ 2) with ht_def
  have ht2 : 2 ≤ t := by
    rw [ht_def, le_div_iff₀ (by positivity)]; linarith
  have ht1 : 1 < t := by linarith
  have htK : t + 1 ≤ ε * n / (K : ℝ) ^ 2 := by
    have : ε * n / (K : ℝ) ^ 2 = 2 * t := by rw [ht_def]; field_simp
    rw [this]; linarith
  have hcheb : ∀ X ⊆ A₀ ∪ B₀, (#X : ℝ) * n < t ^ 2 := by
    intro X hX
    have h1 : (#X : ℝ) ≤ ε₀ * n :=
      le_trans (by exact_mod_cast card_le_card hX) hP.card_exc
    have hε₀' : ε₀ ≤ ε ^ 2 / (8 * (K : ℝ) ^ 4) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : ε₀ * n * n ≤ t ^ 2 / 2 := by
      have e : t ^ 2 / 2 = ε ^ 2 / (8 * (K : ℝ) ^ 4) * (n * n) := by
        rw [ht_def]; field_simp; ring
      rw [e, mul_assoc]
      exact mul_le_mul_of_nonneg_right hε₀' (by positivity)
    have h3 : 0 < t ^ 2 := by positivity
    calc (#X : ℝ) * n ≤ ε₀ * n * n := mul_le_mul_of_nonneg_right h1 hn0
      _ ≤ t ^ 2 / 2 := h2
      _ < t ^ 2 := by linarith
  have hA₀sub : A₀ ⊆ A₀ ∪ B₀ := subset_union_left
  have hB₀sub : B₀ ⊆ A₀ ∪ B₀ := subset_union_right
  -- the random choices
  have hρA : ∀ i : Fin K, ∃ ρ : V × V → Fin K,
      (∀ j, #(pairs G A₀ (Acl i)) / K ≤ #((pairs G A₀ (Acl i)).filter fun p => ρ p = j)) ∧
      ∀ x ∈ A₀, ∀ j, |(#((G.neighborFinset x).filter fun w => w ∈ Acl i ∧ ρ (x, w) = j) : ℝ) -
        neighboursIn G (Acl i) x / K| < t + 1 := fun i => by
    obtain ⟨ρ, h1, h2⟩ := exists_split_pairs G A₀ (Acl i) d0 ht1 (hcheb A₀ hA₀sub)
    exact ⟨ρ, by simpa using h1, by simpa using h2⟩
  have hρAB : ∀ i' : Fin K, ∃ ρ : V × V → Fin K,
      (∀ j, #(pairs G A₀ (Bcl i')) / K ≤ #((pairs G A₀ (Bcl i')).filter fun p => ρ p = j)) ∧
      ∀ x ∈ A₀, ∀ j, |(#((G.neighborFinset x).filter fun w => w ∈ Bcl i' ∧ ρ (x, w) = j) : ℝ) -
        neighboursIn G (Bcl i') x / K| < t + 1 := fun i' => by
    obtain ⟨ρ, h1, h2⟩ := exists_split_pairs G A₀ (Bcl i') d0 ht1 (hcheb A₀ hA₀sub)
    exact ⟨ρ, by simpa using h1, by simpa using h2⟩
  have hρB : ∀ i' : Fin K, ∃ ρ : V × V → Fin K,
      (∀ j, #(pairs G B₀ (Bcl i')) / K ≤ #((pairs G B₀ (Bcl i')).filter fun p => ρ p = j)) ∧
      ∀ x ∈ B₀, ∀ j, |(#((G.neighborFinset x).filter fun w => w ∈ Bcl i' ∧ ρ (x, w) = j) : ℝ) -
        neighboursIn G (Bcl i') x / K| < t + 1 := fun i' => by
    obtain ⟨ρ, h1, h2⟩ := exists_split_pairs G B₀ (Bcl i') d0 ht1 (hcheb B₀ hB₀sub)
    exact ⟨ρ, by simpa using h1, by simpa using h2⟩
  have hρBA : ∀ i : Fin K, ∃ ρ : V × V → Fin K,
      (∀ j, #(pairs G B₀ (Acl i)) / K ≤ #((pairs G B₀ (Acl i)).filter fun p => ρ p = j)) ∧
      ∀ x ∈ B₀, ∀ j, |(#((G.neighborFinset x).filter fun w => w ∈ Acl i ∧ ρ (x, w) = j) : ℝ) -
        neighboursIn G (Acl i) x / K| < t + 1 := fun i => by
    obtain ⟨ρ, h1, h2⟩ := exists_split_pairs G B₀ (Acl i) d0 ht1 (hcheb B₀ hB₀sub)
    exact ⟨ρ, by simpa using h1, by simpa using h2⟩
  obtain ⟨ρU, hU1, -⟩ := exists_split_pairs G A₀ B₀ (d0, d0) ht1 (hcheb A₀ hA₀sub)
  choose ρA hA1 hA2 using hρA
  choose ρAB hAB1 hAB2 using hρAB
  choose ρB hB1 hB2 using hρB
  choose ρBA hBA1 hBA2 using hρBA
  obtain ⟨D, hDA, hDAB, hDB, hDBA, hDU⟩ : ∃ D : SliceData V K, D.ρA = ρA ∧ D.ρAB = ρAB ∧
      D.ρB = ρB ∧ D.ρBA = ρBA ∧ D.U = ρU := ⟨⟨ρA, ρAB, ρB, ρBA, ρU⟩, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨sliceIdx A₀ B₀ Acl Bcl d0 D,
    fun u v h => sliceIdx_symm G d0 D hP hS.noA hS.noB hA₀ hB₀ h, ?_, ?_, ?_, ?_⟩
  · intro i i' j j' u v h1 h2
    have := h1.2.1.symm.trans h2.2.1
    exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩
  · intro i i' u v h
    exact slice_loc hP hS.noA hS.noB h
  · intro i i'
    have mem_pairs : ∀ {S T : Finset V} {p : V × V}, p ∈ pairs G S T ↔
        p.1 ∈ S ∧ p.2 ∈ T ∧ G.Adj p.1 p.2 := by
      intro S T p; simp [pairs]
    have hAA₀ : Disjoint A₀ (clusterUnion Acl) := disjoint_left.mpr fun v hv h => by
      obtain ⟨j, hj⟩ := mem_clusterUnion.mp h; exact notMem_A₀_of_Acl hP hj hv
    have hBB₀ : Disjoint B₀ (clusterUnion Bcl) := disjoint_left.mpr fun v hv h => by
      obtain ⟨j, hj⟩ := mem_clusterUnion.mp h; exact notMem_B₀_of_Bcl hP hj hv
    set S1 := pairs G (Acl i) (Bcl i') with hS1
    set S2 := (pairs G A₀ (Bcl i')).filter fun p => ρAB i' p = i with hS2
    set S3 := (pairs G (Acl i) B₀).filter fun p => ρBA i (p.2, p.1) = i' with hS3
    set S4 := (pairs G A₀ B₀).filter fun p => ρU p = (i, i') with hS4
    have hsub : S1 ∪ S2 ∪ S3 ∪ S4 ⊆ pairs (sliceGraph G (sliceIdx A₀ B₀ Acl Bcl d0 D) i i')
        (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl) := by
      intro p hp
      simp only [pairs, mem_filter, mem_univ, true_and, sliceGraph_adj]
      simp only [mem_union] at hp
      rcases hp with ((h | h) | h) | h
      · rw [hS1, mem_pairs] at h
        obtain ⟨h1, h2⟩ := sliceIdx_AB d0 D hP h.1 h.2.1
        exact ⟨mem_union_right _ (mem_clusterUnion.mpr ⟨i, h.1⟩),
          mem_union_right _ (mem_clusterUnion.mpr ⟨i', h.2.1⟩), h.2.2, h1, h2⟩
      · rw [hS2, mem_filter, mem_pairs] at h
        obtain ⟨h1, h2⟩ := sliceIdx_A₀ d0 D h.1.1 (notMem_A₀_of_Bcl hP h.1.2.1)
        rw [h1, h2, sliceA₀_B d0 D hP h.1.2.1, hDAB, Prod.mk.eta, h.2]
        exact ⟨mem_union_left _ h.1.1, mem_union_right _ (mem_clusterUnion.mpr ⟨i', h.1.2.1⟩),
          h.1.2.2, rfl, rfl⟩
      · rw [hS3, mem_filter, mem_pairs] at h
        obtain ⟨h1, h2⟩ := sliceIdx_B₀ d0 D hP h.1.2.1 (notMem_A₀_of_Acl hP h.1.1)
          (notMem_B₀_of_Acl hP h.1.1)
        rw [h1, h2, sliceB₀_A d0 D hP h.1.1, hDBA, h.2]
        exact ⟨mem_union_right _ (mem_clusterUnion.mpr ⟨i, h.1.1⟩), mem_union_left _ h.1.2.1,
          h.1.2.2, rfl, rfl⟩
      · rw [hS4, mem_filter, mem_pairs] at h
        have hn0 : p.2 ∉ A₀ := fun h' => disjoint_left.mp hP.disj_exc h' h.1.2.1
        obtain ⟨h1, h2⟩ := sliceIdx_A₀ d0 D h.1.1 hn0
        rw [h1, h2, sliceA₀_B₀ d0 D h.1.2.1, hDU, Prod.mk.eta, h.2]
        exact ⟨mem_union_left _ h.1.1, mem_union_left _ h.1.2.1, h.1.2.2, rfl, rfl⟩
    have d12 : Disjoint S1 S2 := disjoint_left.mpr fun p h1 h2 => by
      rw [hS1, mem_pairs] at h1; rw [hS2, mem_filter, mem_pairs] at h2
      exact notMem_A₀_of_Acl hP h1.1 h2.1.1
    have d3 : Disjoint (S1 ∪ S2) S3 := disjoint_left.mpr fun p h12 h3 => by
      rw [hS3, mem_filter, mem_pairs] at h3
      rcases mem_union.mp h12 with h | h
      · rw [hS1, mem_pairs] at h; exact notMem_B₀_of_Bcl hP h.2.1 h3.1.2.1
      · rw [hS2, mem_filter, mem_pairs] at h; exact notMem_B₀_of_Bcl hP h.1.2.1 h3.1.2.1
    have d4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := disjoint_left.mpr fun p h123 h4 => by
      rw [hS4, mem_filter, mem_pairs] at h4
      rcases mem_union.mp h123 with h12 | h
      · rcases mem_union.mp h12 with h | h
        · rw [hS1, mem_pairs] at h; exact notMem_A₀_of_Acl hP h.1 h4.1.1
        · rw [hS2, mem_filter, mem_pairs] at h; exact notMem_B₀_of_Bcl hP h.1.2.1 h4.1.2.1
      · rw [hS3, mem_filter, mem_pairs] at h; exact notMem_A₀_of_Acl hP h.1.1 h4.1.1
    have hcard : #(S1 ∪ S2 ∪ S3 ∪ S4) = #S1 + #S2 + #S3 + #S4 := by
      rw [card_union_of_disjoint d4, card_union_of_disjoint d3, card_union_of_disjoint d12]
    have c3 : #S3 = #((pairs G B₀ (Acl i)).filter fun p => ρBA i p = i') := by
      refine card_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_) (fun p _ q _ h => ?_)
        (fun q hq => ?_)
      · rw [hS3, mem_filter, mem_pairs] at hp
        rw [mem_filter, mem_pairs]
        exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
      · simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · rw [mem_filter, mem_pairs] at hq
        refine ⟨(q.2, q.1), ?_, rfl⟩
        rw [hS3, mem_filter, mem_pairs]
        exact ⟨⟨hq.1.2.1, hq.1.1, hq.1.2.2.symm⟩, hq.2⟩
    -- the numbers
    have h1 := card_pairs_union_left G hAA₀ (B₀ ∪ clusterUnion Bcl)
    have h2 := card_pairs_union_right G A₀ hBB₀
    have h3 := card_pairs_union_right G (clusterUnion Acl) hBB₀
    have h4 := card_pairs_comm G (clusterUnion Acl) B₀
    have h5 := card_pairs_mono G (subset_union_right : clusterUnion Acl ⊆ A₀ ∪ clusterUnion Acl)
      (subset_union_left : B₀ ⊆ B₀ ∪ clusterUnion Bcl)
    set eAB := #(pairs G (clusterUnion Acl) (clusterUnion Bcl)) with heAB
    set eA₀B := #(pairs G A₀ (clusterUnion Bcl)) with heA₀B
    set eB₀A := #(pairs G B₀ (clusterUnion Acl)) with heB₀A
    set eA₀B₀ := #(pairs G A₀ B₀) with heA₀B₀
    set e := #(pairs G (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) with he_def
    set M := max (n : ℝ) (e : ℝ) with hM
    have hen : e = eA₀B₀ + eA₀B + (eB₀A + eAB) := by omega
    have he : (e : ℝ) = eA₀B₀ + eA₀B + (eB₀A + eAB) := by exact_mod_cast hen
    have hle : ∀ x : ℕ, x ≤ e → ε * max (n : ℝ) x / K ^ 2 ≤ ε * M / K ^ 2 := by
      intro x hx
      apply div_le_div_of_nonneg_right _ hK2.le
      apply mul_le_mul_of_nonneg_left _ hε.le
      exact max_le_max le_rfl (by exact_mod_cast hx)
    have hAB_le : eAB ≤ e := card_pairs_mono G subset_union_right subset_union_right
    have hA₀B_le : eA₀B ≤ e := card_pairs_mono G subset_union_left subset_union_right
    have hB₀A_le : eB₀A ≤ e := by omega
    have hM3 : 3 ≤ ε * M / (K : ℝ) ^ 2 := by
      have h1 : ε * n ≤ ε * M := mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le
      rw [le_div_iff₀ hK2]
      linarith
    -- the four parts
    have b1 : (eAB : ℝ) / K ^ 2 - ε * max (n : ℝ) eAB / K ^ 2 ≤ #S1 := by
      have := (abs_le.mp (hS.e_AB i i')).1
      linarith
    have b2 : (eA₀B : ℝ) / K ^ 2 - ε * max (n : ℝ) eA₀B / K ^ 2 - 1 ≤ #S2 := by
      have h1 := lb_div_sq hKR (hS.e_A₀B i')
      have h2 := le_nat_div_add_one_mul (N := #(pairs G A₀ (Bcl i'))) hK
      have h3 : ((#(pairs G A₀ (Bcl i')) / K : ℕ) : ℝ) ≤ #S2 := by exact_mod_cast hAB1 i' i
      have h4 : (#(pairs G A₀ (Bcl i')) : ℝ) / K ≤ #S2 + 1 := by
        rw [div_le_iff₀ hKR]
        calc (#(pairs G A₀ (Bcl i')) : ℝ) ≤ ((#(pairs G A₀ (Bcl i')) / K : ℕ) + 1) * K := h2
          _ ≤ (#S2 + 1) * K := mul_le_mul_of_nonneg_right (by linarith) hKR.le
      linarith
    have b3 : (eB₀A : ℝ) / K ^ 2 - ε * max (n : ℝ) eB₀A / K ^ 2 - 1 ≤ #S3 := by
      have h1 := lb_div_sq hKR (hS.e_B₀A i)
      have h2 := le_nat_div_add_one_mul (N := #(pairs G B₀ (Acl i))) hK
      have h3 : ((#(pairs G B₀ (Acl i)) / K : ℕ) : ℝ) ≤ #S3 := by
        rw [c3]; exact_mod_cast hBA1 i i'
      have h4 : (#(pairs G B₀ (Acl i)) : ℝ) / K ≤ #S3 + 1 := by
        rw [div_le_iff₀ hKR]
        calc (#(pairs G B₀ (Acl i)) : ℝ) ≤ ((#(pairs G B₀ (Acl i)) / K : ℕ) + 1) * K := h2
          _ ≤ (#S3 + 1) * K := mul_le_mul_of_nonneg_right (by linarith) hKR.le
      linarith
    have b4 : (eA₀B₀ : ℝ) / K ^ 2 - 1 ≤ #S4 := by
      have hKK : 0 < K * K := Nat.mul_pos hK hK
      have h2 := le_nat_div_add_one_mul (N := eA₀B₀) hKK
      have h3 : ((eA₀B₀ / (K * K) : ℕ) : ℝ) ≤ #S4 := by
        have := hU1 (i, i')
        simp only [Fintype.card_prod, Fintype.card_fin] at this
        exact_mod_cast this
      rw [sub_le_iff_le_add, div_le_iff₀ hK2]
      push_cast at h2
      calc (eA₀B₀ : ℝ) ≤ ((eA₀B₀ / (K * K) : ℕ) + 1) * ((K : ℝ) * K) := h2
        _ ≤ (#S4 + 1) * ((K : ℝ) * K) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (#S4 + 1) * K ^ 2 := by ring
    have hX : ((#S1 + #S2 + #S3 + #S4 : ℕ) : ℝ) ≤
        #(pairs (sliceGraph G (sliceIdx A₀ B₀ Acl Bcl d0 D) i i')
          (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) := by
      rw [← hcard]; exact_mod_cast card_le_card hsub
    push_cast at hX
    have hL : ((e : ℝ) - 4 * ε * M) / K ^ 2 = (eA₀B₀ : ℝ) / K ^ 2 + eA₀B / K ^ 2 +
        eB₀A / K ^ 2 + eAB / K ^ 2 - 4 * (ε * M / K ^ 2) := by
      rw [he]; ring
    rw [hL]
    have := hle eAB hAB_le
    have := hle eA₀B hA₀B_le
    have := hle eB₀A hB₀A_le
    linarith
  · intro i i' v hv
    rcases mem_union.mp hv with hv | hv
    · constructor
      · rw [nIn_slice_eq (P := fun w => w ∈ Acl i ∧ D.ρA i (v, w) = i')
          (nbrs_slice_A_of_A₀ hP hA₀ hv i i'), hDA]
        exact abs_combine hKR (hA2 i v hv i') (hS.degA v i) htK |>.trans_eq (by ring)
      · rw [nIn_slice_eq (P := fun w => w ∈ Bcl i' ∧ D.ρAB i' (v, w) = i)
          (nbrs_slice_B_of_A₀ hP hA₀ hv i i'), hDAB]
        exact abs_combine hKR (hAB2 i' v hv i) (hS.degB v i') htK |>.trans_eq (by ring)
    · constructor
      · rw [nIn_slice_eq (P := fun w => w ∈ Acl i ∧ D.ρBA i (v, w) = i')
          (nbrs_slice_A_of_B₀ hP hv i i'), hDBA]
        exact abs_combine hKR (hBA2 i v hv i') (hS.degA v i) htK |>.trans_eq (by ring)
      · rw [nIn_slice_eq (P := fun w => w ∈ Bcl i' ∧ D.ρB i' (v, w) = i)
          (nbrs_slice_B_of_B₀ hP hv i i'), hDB]
        exact abs_combine hKR (hB2 i' v hv i) (hS.degB v i') htK |>.trans_eq (by ring)

end SymmSlices

end CKLOT
