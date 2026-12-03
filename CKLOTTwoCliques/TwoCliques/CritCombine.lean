/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CritOne

/-!
# Lemma 3.3.3 (CKLOT): reserved classes plus the core

`crit_classes_combine`: let `Q 0, …, Q (K-1)` be pairwise disjoint matchings of two pairs of `E`
(the special candidates of the first step of the proof of Lemma 3.3.3, which also absorb the
edges between the high-degree vertices and `V₀`). If the remaining pairs `E₁` consist of pairs at
the rows `w i` with cluster ends `nb i` and pairs `E'` avoiding the rows, and the numerical
conditions of `exists_crit_classes` hold for `E₁` with `r = N - K`, then `E` decomposes into `N`
classes (`IsClass`): `Q k` for `k < K` and the classes of the core, exactly `Tt` of them with a
cherry.
-/

@[expose] public section

namespace CKLOT

namespace Crit

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem card_edgesW {S Acl : Finset V} {w : Fin 3 → V} {nb : Fin 3 → Finset V}
    (hnbcl : ∀ i, nb i ⊆ Acl) (hwcl : ∀ i, w i ∉ Acl)
    (hwinj : ∀ i i', (nb i).Nonempty → (nb i').Nonempty → w i = w i' → i = i') :
    #(edgesW S w nb) = ∑ i, #(nb i) := by
  unfold edgesW
  rw [card_biUnion]
  · refine sum_congr rfl fun i _ => card_image_of_injOn fun v hv v' hv' he => ?_
    exact (rowPair_inj (hwcl i) (hwcl i) (hnbcl i hv) (hnbcl i hv') he).2
  · intro i _ i' _ hii
    simp only [Function.onFun]
    rw [disjoint_left]
    intro p hp hp'
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    obtain ⟨v', hv', he⟩ := mem_image.mp hp'
    obtain ⟨hw, -⟩ := rowPair_inj (hwcl i') (hwcl i) (hnbcl i' hv') (hnbcl i hv) he
    exact hii (hwinj i i' ⟨v, hv⟩ ⟨v', hv'⟩ hw.symm)

/-- **Combining reserved classes with the core of Lemma 3.3.3.** -/
theorem crit_classes_combine {S T Acl : Finset V} (hST : Disjoint S T)
    (hcol : EquitableMatchings S T) (E : Finset (V × V)) (hE : ∀ p ∈ E, p.1 ∈ S ∧ p.2 ∈ T)
    {K N Tt : ℕ} (hKN : K ≤ N) (Q : ℕ → Finset (V × V))
    (hQsub : ∀ k < K, Q k ⊆ E) (hQ2 : ∀ k < K, #(Q k) = 2)
    (hQm : ∀ k < K, ∀ p ∈ Q k, ∀ p' ∈ Q k, p ≠ p' → p.1 ≠ p'.1 ∧ p.2 ≠ p'.2)
    (hQdisj : ∀ k < K, ∀ k' < K, k ≠ k' → Disjoint (Q k) (Q k'))
    (w : Fin 3 → V) (nb : Fin 3 → Finset V)
    (hside : ∀ i, (w i ∈ S ∧ nb i ⊆ T) ∨ (w i ∈ T ∧ nb i ⊆ S))
    (hnbcl : ∀ i, nb i ⊆ Acl) (hwcl : ∀ i, w i ∉ Acl)
    (hwinj : ∀ i i', (nb i).Nonempty → (nb i').Nonempty → w i = w i' → i = i')
    (hnbE : ∀ i, ∀ v ∈ nb i, rowPair S (w i) v ∈ E \ (range K).biUnion Q)
    (hE₁w : ∀ p ∈ E \ (range K).biUnion Q, p ∉ edgesW S w nb →
      ∀ i, (nb i).Nonempty → p.1 ≠ w i ∧ p.2 ≠ w i)
    (hEcard : #E = 2 * N + 2 * Tt) (hTt : Tt + K ≤ N)
    (hdeg : ∀ v, edgeDeg ((E \ (range K).biUnion Q) \ edgesW S w nb) v + 1 ≤ N - K)
    (hload : ∀ i, ∀ v ∈ nb i, 2 * edgeDeg E v + 8 ≤ #(nb i))
    (hnum2 : ∑ i, #(nb i) % 2 + #((E \ (range K).biUnion Q) \ edgesW S w nb) ≤ 2 * (N - K))
    (hnum3 : ∑ i, (#(nb i) - (N - K)) ≤ Tt) :
    ∃ (Mc : ℕ → Finset (V × V)) (Cc : ℕ → Finset (V × V × V)),
      (∀ s < N, IsClass S T Acl (Mc s) (Cc s)) ∧
      (∀ s < N, Mc s ∪ chPairs S (Cc s) ⊆ E) ∧
      (∀ p ∈ E, ∃ s < N, p ∈ Mc s ∪ chPairs S (Cc s)) ∧
      (∀ s < N, ∀ s' < N, ∀ p, p ∈ Mc s ∪ chPairs S (Cc s) → p ∈ Mc s' ∪ chPairs S (Cc s') →
        s = s') ∧
      (∀ k < K, Mc k = Q k ∧ Cc k = ∅) ∧
      #((range N).filter fun s => (Cc s).Nonempty) = Tt := by
  classical
  set R := (range K).biUnion Q with hR
  set E₁ := E \ R with hE₁
  set EW := edgesW S w nb with hEW
  set E' := E₁ \ EW with hE'
  set r := N - K with hr
  have hRcard : #R = 2 * K := by
    rw [hR, card_biUnion fun k hk k' hk' h => hQdisj k (mem_range.mp hk) k' (mem_range.mp hk') h]
    rw [sum_congr rfl fun k hk => hQ2 k (mem_range.mp hk)]
    simp [mul_comm]
  have hRE : R ⊆ E := fun p hp => by
    obtain ⟨k, hk, hp⟩ := mem_biUnion.mp hp
    exact hQsub k (mem_range.mp hk) hp
  have hE₁card : #E₁ + 2 * K = #E := by
    rw [hE₁, card_sdiff_of_subset hRE, hRcard]
    have := card_le_card hRE
    rw [hRcard] at this
    omega
  have hEWsub : EW ⊆ E₁ := by
    intro p hp
    obtain ⟨i, -, hp⟩ := mem_biUnion.mp hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    exact hnbE i v hv
  have hEWcard : #EW = ∑ i, #(nb i) := card_edgesW hnbcl hwcl hwinj
  have hE'card : #E' + ∑ i, #(nb i) = #E₁ := by
    rw [hE', card_sdiff_of_subset hEWsub, ← hEWcard]
    have := card_le_card hEWsub
    omega
  have hE'sub : E' ⊆ E := fun p hp => (mem_sdiff.mp (mem_sdiff.mp hp).1).1
  have hE'w : ∀ p ∈ E', ∀ i, (nb i).Nonempty → p.1 ≠ w i ∧ p.2 ≠ w i :=
    fun p hp => hE₁w p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
  obtain ⟨col, hcolsub, hcoldisj, hcolcov, hcolm, hcol2, hcoleq⟩ :=
    hcol E' r (fun p hp => hE p (hE'sub hp)) hdeg (by omega)
  obtain ⟨x, G, hA, hcount⟩ := exists_crit_classes hST Acl (r := r) (Tt := Tt) E'
    (fun p hp => hE p (hE'sub hp)) col hcolsub hcoldisj hcolcov hcolm hcol2 hcoleq w nb
    hside hnbcl hwcl hwinj hE'w
    (fun i v hv => by
      have := hload i v hv
      have := edgeDeg_mono hE'sub v
      omega)
    (by omega) (by omega) hnum2 hnum3
  have hrN : ∀ s, K ≤ s → s < N → s - K < r := fun s h1 h2 => by omega
  set Mc : ℕ → Finset (V × V) := fun s =>
    if h₀ : s < K then Q s
    else if h : s < N then Ms S col w x G ⟨s - K, by omega⟩ else ∅ with hMc
  set Cc : ℕ → Finset (V × V × V) := fun s =>
    if h₀ : s < K then ∅ else if h : s < N then cherries w x G ⟨s - K, by omega⟩ else ∅
    with hCc
  have hMs : ∀ s < K, Mc s = Q s := fun s hs => by simp [hMc, hs]
  have hCs : ∀ s < K, Cc s = ∅ := fun s hs => by simp [hCc, hs]
  have hMcore : ∀ s, (h1 : K ≤ s) → (hs : s < N) →
      Mc s = Ms S col w x G ⟨s - K, hrN s h1 hs⟩ := fun s h1 hs => by
    simp [hMc, show ¬ s < K by omega, hs]
  have hCcore : ∀ s, (h1 : K ≤ s) → (hs : s < N) →
      Cc s = cherries w x G ⟨s - K, hrN s h1 hs⟩ := fun s h1 hs => by
    simp [hCc, show ¬ s < K by omega, hs]
  have hclsK : ∀ s, (h1 : K ≤ s) → (hs : s < N) → Mc s ∪ chPairs S (Cc s) =
      classEdges S col w x G ⟨s - K, hrN s h1 hs⟩ := fun s h1 hs => by
    rw [hMcore s h1 hs, hCcore s h1 hs]; rfl
  have hspec : ∀ s < K, Mc s ∪ chPairs S (Cc s) = Q s := fun s hs => by
    rw [hMs s hs, hCs s hs]; simp [chPairs]
  have hcls_sub : ∀ j : Fin r, classEdges S col w x G j ⊆ E₁ := by
    intro j p hp
    rcases mem_union.mp (hA.cls_sub j hp) with h | h
    · exact (mem_sdiff.mp h).1
    · exact hEWsub h
  refine ⟨Mc, Cc, fun s hs => ?_, fun s hs => ?_, fun p hp => ?_, fun s hs s' hs' p hp hp' => ?_,
    fun k hk => ⟨hMs k hk, hCs k hk⟩, ?_⟩
  · by_cases hsK : s < K
    · rw [hMs s hsK, hCs s hsK]
      exact ⟨hQ2 s hsK, fun p hp => hE p (hQsub s hsK hp), hQm s hsK, by simp, by simp⟩
    · rw [hMcore s (by omega) hs, hCcore s (by omega) hs]
      exact hA.isClass _
  · by_cases hsK : s < K
    · rw [hspec s hsK]; exact hQsub s hsK
    · rw [hclsK s (by omega) hs]
      exact (hcls_sub _).trans sdiff_subset
  · by_cases hpR : p ∈ R
    · obtain ⟨k, hk, hpk⟩ := mem_biUnion.mp hpR
      have hk' := mem_range.mp hk
      exact ⟨k, by omega, by rw [hspec k hk']; exact hpk⟩
    · obtain ⟨j, hj⟩ := hA.cls_cover p (by
        by_cases hpW : p ∈ EW
        · exact mem_union_right _ hpW
        · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hp, hpR⟩, hpW⟩))
      refine ⟨j.val + K, by omega, ?_⟩
      rw [hclsK _ (by omega) (by omega)]
      convert hj using 2
      ext; simp
  · have hnotcore : ∀ t < K, ∀ q ∈ Q t, ∀ j : Fin r, q ∉ classEdges S col w x G j := by
      intro t ht q hq j hqj
      have := hcls_sub j hqj
      exact (mem_sdiff.mp this).2 (mem_biUnion.mpr ⟨t, mem_range.mpr ht, hq⟩)
    by_cases hsK : s < K <;> by_cases hsK' : s' < K
    · rw [hspec s hsK] at hp
      rw [hspec s' hsK'] at hp'
      by_contra hne
      exact disjoint_left.mp (hQdisj s hsK s' hsK' hne) hp hp'
    · rw [hspec s hsK] at hp
      rw [hclsK s' (by omega) hs'] at hp'
      exact absurd hp' (hnotcore s hsK p hp _)
    · rw [hspec s' hsK'] at hp'
      rw [hclsK s (by omega) hs] at hp
      exact absurd hp (hnotcore s' hsK' p hp' _)
    · rw [hclsK s (by omega) hs] at hp
      rw [hclsK s' (by omega) hs'] at hp'
      have := hA.cls_disj _ _ p hp hp'
      simp only [Fin.mk.injEq] at this
      omega
  · rw [← hcount]
    have : (range N).filter (fun s => (Cc s).Nonempty) =
        (univ.filter fun j : Fin r => ∃ i, x i j = 2).map
          ⟨fun j => j.val + K, fun a b h => Fin.ext (by simpa using h)⟩ := by
      ext s
      simp only [mem_filter, mem_range, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hs, hne⟩
        have hsK : ¬ s < K := fun h => by rw [hCs s h] at hne; simp at hne
        rw [hCcore s (by omega) hs] at hne
        obtain ⟨ch, hch⟩ := hne
        obtain ⟨i, hi, -⟩ := hA.mem_cherries.mp hch
        exact ⟨⟨s - K, by omega⟩, ⟨i, hi⟩, by show s - K + K = s; omega⟩
      · rintro ⟨j, ⟨i, hi⟩, hjs⟩
        have hj := j.isLt
        have hs : s = j.val + K := hjs.symm
        subst hs
        refine ⟨by omega, ?_⟩
        rw [hCcore _ (by omega) (by omega)]
        refine ⟨_, hA.mem_cherries.mpr ⟨i, ?_, rfl⟩⟩
        simpa using hi
    rw [this, card_map]

end Crit

end CKLOT
