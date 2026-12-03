/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.NonCrit3

/-!
# Decomposing a slice into Hamilton exceptional system candidates (CKLOT, Lemma 3.2.3)

Let `X` be a set of `A'B'`-pairs (`A' = A ∪ A₀`, `B' = B ∪ B₀`) with `e(X)` even, in which the
cluster vertices have degree at most `c₀`. Every exceptional vertex `v` of degree `d > θ` gives
`2⌊(d - θ + 1)/2⌋` of its edges to cluster vertices, paired into *cherries* centred at `v`; the
rest `H'` has maximum degree at most `θ`, is decomposed into `L` even matchings
(`exists_even_matchings`), and the cherries are added greedily (`exists_cherry_assignment`).

* `excess X θ v`: `d_X(v) - θ + 1` if `d_X(v) > θ`, else `0`;
* `exists_slice_candidates` (**Lemma 3.2.3**): if `2L + Σ_{v ∈ V₀} excess(v) ≤ e(X)` (this is
  where the non-criticality enters, see Lemma 3.2.1(b6)), then `X` decomposes into `L` Hamilton
  exceptional system candidates `F s` (`s < L`), classified by `κ : V × V → ℕ`, and the first `T₂`
  of them consist of two disjoint `A'B'`-edges.
-/

@[expose] public section

namespace CKLOT

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The excess of `v` over the degree bound `θ`. -/
def excess (X : Finset (V × V)) (θ : ℕ) (v : V) : ℕ :=
  if θ < edgeDeg X v then edgeDeg X v - θ + 1 else 0

/-- The pair between the exceptional vertex `v` and `x`, oriented from `A'` to `B'`. -/
def ori (A₀ : Finset V) (v x : V) : V × V := if v ∈ A₀ then (v, x) else (x, v)

theorem exists_inj_into (N : Finset V) {k : ℕ} (hk : k ≤ #N) (d : V) :
    ∃ f : ℕ → V, (∀ i < k, f i ∈ N) ∧ ∀ i < k, ∀ j < k, f i = f j → i = j := by
  refine ⟨fun i => N.toList.getD i d, fun i hi => ?_, fun i hi j hj h => ?_⟩
  · have : i < N.toList.length := by rw [length_toList]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this, Option.getD_some]
    exact mem_toList.mp (List.getElem_mem _)
  · have h1 : i < N.toList.length := by rw [length_toList]; omega
    have h2 : j < N.toList.length := by rw [length_toList]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, Option.getD_some] at h
    exact (List.Nodup.getElem_inj_iff (nodup_toList N)).mp h

theorem edgeDeg_sdiff_add {X R : Finset (V × V)} (hR : R ⊆ X) (v : V) :
    edgeDeg (X \ R) v + edgeDeg R v = edgeDeg X v := by
  rw [← edgeDeg_union disjoint_sdiff_self_left, sdiff_union_of_subset hR]

section Slice

variable {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀)
include hP

theorem IsParts.V₀_not_cluster {v : V} (hv : v ∈ A₀ ∪ B₀) : v ∉ A ∧ v ∉ B := by
  rcases mem_union.mp hv with h | h
  · exact ⟨fun h' => disjoint_left.mp hP.hAA₀ h' h, fun h' => disjoint_left.mp hP.hA₀B h h'⟩
  · exact ⟨fun h' => disjoint_left.mp hP.hAB₀ h' h, fun h' => disjoint_left.mp hP.hBB₀ h' h⟩

/-- The pairs `ori v x` determine `v` and `x` for `v ∈ V₀` and `x` in the clusters. -/
theorem ori_inj {v v' x x' : V} (hv : v ∈ A₀ ∪ B₀) (hv' : v' ∈ A₀ ∪ B₀) (hx : x ∈ A ∪ B)
    (hx' : x' ∈ A ∪ B) (h : ori A₀ v x = ori A₀ v' x') : v = v' ∧ x = x' := by
  have nv := hP.V₀_not_cluster hv
  have nv' := hP.V₀_not_cluster hv'
  have hxA : ∀ y, y ∈ A ∪ B → y ∉ A₀ ∪ B₀ := fun y h h' => by
    rcases mem_union.mp h with h1 | h1
    · exact (hP.V₀_not_cluster h').1 h1
    · exact (hP.V₀_not_cluster h').2 h1
  unfold ori at h
  split_ifs at h with h1 h2 h2
  · exact ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
  · have e := (Prod.mk.inj h).1
    exact absurd (mem_union_left B₀ (e ▸ h1)) (hxA x' hx')
  · have e := (Prod.mk.inj h).1
    exact absurd (mem_union_left B₀ (e.symm ▸ h2)) (hxA x hx)
  · exact ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩

theorem ori_touch {v x w : V} (hv : v ∈ A₀ ∪ B₀) (hx : x ∈ A ∪ B) (hw : w ∈ A₀ ∪ B₀)
    (h : (ori A₀ v x).1 = w ∨ (ori A₀ v x).2 = w) : v = w := by
  have hxw : x ≠ w := fun h' => by
    rcases mem_union.mp hx with h1 | h1
    · exact (hP.V₀_not_cluster hw).1 (h' ▸ h1)
    · exact (hP.V₀_not_cluster hw).2 (h' ▸ h1)
  unfold ori at h
  split_ifs at h <;> simp only at h <;> rcases h with h | h
  · exact h
  · exact absurd h hxw
  · exact absurd h hxw
  · exact h

end Slice

/-- The edges of `X` at an exceptional vertex `v ∈ A₀` go to `B ∪ B₀`; those to `B₀` are at most
`|V₀|`, so `d_X(v) ≤ |N_v| + |V₀|` where `N_v` are the cluster neighbours. -/
theorem edgeDeg_le_clusterNbrs {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀)
    {X : Finset (V × V)} (hX : ∀ p ∈ X, p.1 ∈ A ∪ A₀ ∧ p.2 ∈ B ∪ B₀) {v : V}
    (hv : v ∈ A₀ ∪ B₀) :
    edgeDeg X v ≤ #(if v ∈ A₀ then (X.filter fun p => p.1 = v ∧ p.2 ∈ B).image Prod.snd
      else (X.filter fun p => p.2 = v ∧ p.1 ∈ A).image Prod.fst) + #(A₀ ∪ B₀) := by
  unfold edgeDeg
  split_ifs with hA₀
  · have hsub : X.filter (fun p => p.1 = v ∨ p.2 = v) ⊆
        (X.filter fun p => p.1 = v ∧ p.2 ∈ B) ∪ (X.filter fun p => p.1 = v ∧ p.2 ∈ B₀) := by
      intro p hp
      rw [mem_filter] at hp
      have h2 := (hX p hp.1).2
      have h1 : p.1 = v := hp.2.resolve_right fun h => by
        rcases mem_union.mp h2 with h' | h'
        · exact disjoint_left.mp hP.hA₀B hA₀ (h ▸ h')
        · exact disjoint_left.mp hP.hA₀B₀ hA₀ (h ▸ h')
      rcases mem_union.mp h2 with h' | h'
      · exact mem_union_left _ (mem_filter.mpr ⟨hp.1, h1, h'⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp.1, h1, h'⟩)
    have e1 : #((X.filter fun p => p.1 = v ∧ p.2 ∈ B).image Prod.snd) =
        #(X.filter fun p => p.1 = v ∧ p.2 ∈ B) := by
      refine card_image_of_injOn fun p hp p' hp' h => ?_
      have a := (mem_filter.mp hp).2.1; have b := (mem_filter.mp hp').2.1
      exact Prod.ext (a.trans b.symm) h
    have e2 : #(X.filter fun p => p.1 = v ∧ p.2 ∈ B₀) ≤ #(A₀ ∪ B₀) := by
      refine (card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p hp p' hp' h => ?_)).trans
        (card_le_card subset_union_right)
      · exact (mem_filter.mp hp).2.2
      · have a := (mem_filter.mp hp).2.1; have b := (mem_filter.mp hp').2.1
        exact Prod.ext (a.trans b.symm) h
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega
  · have hB₀ : v ∈ B₀ := (mem_union.mp hv).resolve_left hA₀
    have hsub : X.filter (fun p => p.1 = v ∨ p.2 = v) ⊆
        (X.filter fun p => p.2 = v ∧ p.1 ∈ A) ∪ (X.filter fun p => p.2 = v ∧ p.1 ∈ A₀) := by
      intro p hp
      rw [mem_filter] at hp
      have h2 := (hX p hp.1).1
      have h1 : p.2 = v := hp.2.resolve_left fun h => by
        rcases mem_union.mp h2 with h' | h'
        · exact disjoint_left.mp hP.hAB₀ (h ▸ h') hB₀
        · exact disjoint_left.mp hP.hA₀B₀ (h ▸ h') hB₀
      rcases mem_union.mp h2 with h' | h'
      · exact mem_union_left _ (mem_filter.mpr ⟨hp.1, h1, h'⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp.1, h1, h'⟩)
    have e1 : #((X.filter fun p => p.2 = v ∧ p.1 ∈ A).image Prod.fst) =
        #(X.filter fun p => p.2 = v ∧ p.1 ∈ A) := by
      refine card_image_of_injOn fun p hp p' hp' h => ?_
      have a := (mem_filter.mp hp).2.1; have b := (mem_filter.mp hp').2.1
      exact Prod.ext h (a.trans b.symm)
    have e2 : #(X.filter fun p => p.2 = v ∧ p.1 ∈ A₀) ≤ #(A₀ ∪ B₀) := by
      refine (card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp p' hp' h => ?_)).trans
        (card_le_card subset_union_left)
      · exact (mem_filter.mp hp).2.2
      · have a := (mem_filter.mp hp).2.1; have b := (mem_filter.mp hp').2.1
        exact Prod.ext h (a.trans b.symm)
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega

/-- **Lemma 3.2.3.** Let `X` be a set of `A'B'`-pairs with `e(X)` even, cluster degrees at most
`c₀`, and let `θ ≥ |V₀| + 1`, `c₀ ≤ θ`, `d_X(v) + θ + 4c₀ + 2T₂ ≤ 2L + 4` for `v ∈ V₀`,
`3(θ + 1) + 2T₂ ≤ 2L` and `2L + Σ_{v ∈ V₀} excess(v) ≤ e(X)`. Then there are `κ : V × V → ℕ` and
Hamilton exceptional system candidates `F s` (`s < L`) with parameter `ε₀` (as soon as
`⌈e(X)/(θ + 1)⌉ + 2|V₀| ≤ √ε₀ n / 2`) such that the edges of `F s` are exactly the pairs `p ∈ X`
with `κ p = s`, the paths of `F s` follow `X`, every vertex of `F s` is in `V₀` or an end of one of
its pairs, and for `s < T₂` the candidate `F s` has `ℓ = 1` and consists of two disjoint pairs. -/
theorem exists_slice_candidates {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀)
    {X : Finset (V × V)} (hX : ∀ p ∈ X, p.1 ∈ A ∪ A₀ ∧ p.2 ∈ B ∪ B₀) {ε₀ : ℝ}
    {L θ c₀ T₂ : ℕ} (hXev : Even #X) (hclu : ∀ x ∈ A ∪ B, edgeDeg X x ≤ c₀)
    (hθ : #(A₀ ∪ B₀) + 1 ≤ θ) (hc₀ : c₀ ≤ θ)
    (hcap : ∀ v ∈ A₀ ∪ B₀, edgeDeg X v + θ + 4 * c₀ + 2 * T₂ ≤ 2 * L + 4)
    (hcount : 3 * (θ + 1) + 2 * T₂ ≤ 2 * L)
    (hlarge : 2 * L + ∑ v ∈ A₀ ∪ B₀, excess X θ v ≤ #X)
    (hsize : (((#X + (θ + 1)) / (θ + 1) + 2 * #(A₀ ∪ B₀) : ℕ) : ℝ) ≤
      √ε₀ * Fintype.card V / 2) :
    ∃ (κ : V × V → ℕ) (F : ℕ → ExcCand V),
      (∀ p ∈ X, κ p < L) ∧
      (∀ s < L, IsESC A A₀ B B₀ ε₀ (Fintype.card V) (F s) ∧ 0 < (F s).ℓ) ∧
      (∀ s < L, ∀ e : Sym2 V, (∃ l ∈ (F s).paths, e ∈ pathEdges l) ↔
        ∃ p ∈ X, κ p = s ∧ e = s(p.1, p.2)) ∧
      (∀ s < L, ∀ l ∈ (F s).paths, l.IsChain fun u v => (u, v) ∈ X ∨ (v, u) ∈ X) ∧
      (∀ s < L, ∀ v ∈ (F s).verts, v ∈ A₀ ∪ B₀ ∨ ∃ p ∈ X, κ p = s ∧ (v = p.1 ∨ v = p.2)) ∧
      (∀ s < T₂, (F s).ℓ = 1 ∧ (∀ p ∈ X, ∀ p' ∈ X, κ p = s → κ p' = s → p ≠ p' →
        p.1 ≠ p'.1 ∧ p.2 ≠ p'.2) ∧ #(X.filter fun p => κ p = s) = 2) := by
  classical
  set V₀ := A₀ ∪ B₀ with hV₀
  have hST := hP.ST
  -- cluster neighbours
  set Nv : V → Finset V := fun v => if v ∈ A₀ then
    (X.filter fun p => p.1 = v ∧ p.2 ∈ B).image Prod.snd
    else (X.filter fun p => p.2 = v ∧ p.1 ∈ A).image Prod.fst with hNv
  have hNv : ∀ v ∈ V₀, ∀ x ∈ Nv v, x ∈ A ∪ B ∧ ori A₀ v x ∈ X ∧ (v ∈ A₀ → x ∈ B) ∧
      (v ∈ B₀ → x ∈ A) := by
    intro v hv x hx
    by_cases hA₀ : v ∈ A₀
    · simp only [hNv, hA₀, ↓reduceIte, mem_image, mem_filter] at hx
      obtain ⟨p, ⟨hp, rfl, hpB⟩, rfl⟩ := hx
      refine ⟨mem_union_right _ hpB, by simpa [ori, hA₀] using hp, fun _ => hpB, fun h => ?_⟩
      exact absurd h (disjoint_left.mp hP.hA₀B₀ hA₀)
    · simp only [hNv, hA₀, ↓reduceIte, mem_image, mem_filter] at hx
      obtain ⟨p, ⟨hp, rfl, hpA⟩, rfl⟩ := hx
      refine ⟨mem_union_left _ hpA, by simpa [ori, hA₀] using hp, fun h => absurd h hA₀,
        fun _ => hpA⟩
  have hNvc : ∀ v ∈ V₀, edgeDeg X v ≤ #(Nv v) + #V₀ := fun v hv =>
    edgeDeg_le_clusterNbrs hP hX hv
  -- the number of cherries at `v`
  set cv : V → ℕ := fun v => if θ < edgeDeg X v then (edgeDeg X v - θ + 1) / 2 else 0 with hcvdef
  have hcv : ∀ v, (cv v = 0 ∨ θ < edgeDeg X v) ∧ edgeDeg X v ≤ θ + 2 * cv v ∧
      2 * cv v ≤ excess X θ v ∧ 2 * cv v ≤ edgeDeg X v - θ + 1 := by
    intro v
    simp only [hcvdef, excess]
    split_ifs with h <;> omega
  have hcvN : ∀ v ∈ V₀, 2 * cv v ≤ #(Nv v) := by
    intro v hv
    have h1 := hNvc v hv
    obtain ⟨h0, -, -, h3⟩ := hcv v
    rcases h0 with h0 | h0 <;> omega
  -- the cherry ends
  have hfex : ∀ v, ∃ g : ℕ → V, v ∈ V₀ → (∀ i < 2 * cv v, g i ∈ Nv v) ∧
      ∀ i < 2 * cv v, ∀ j < 2 * cv v, g i = g j → i = j := by
    intro v
    by_cases hv : v ∈ V₀
    · obtain ⟨g, hg⟩ := exists_inj_into (Nv v) (hcvN v hv) v
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun _ => v, fun h => absurd h hv⟩
  choose f hf using hfex
  set Ch : Finset (V × V × V) := V₀.biUnion fun v =>
    (range (cv v)).image fun j => (v, f v (2 * j), f v (2 * j + 1)) with hChdef
  set R : Finset (V × V) := V₀.biUnion fun v =>
    (range (2 * cv v)).image fun i => ori A₀ v (f v i) with hRdef
  set H' := X \ R with hH'def
  have mem_Ch : ∀ ch, ch ∈ Ch ↔ ∃ v ∈ V₀, ∃ j < cv v, ch = (v, f v (2 * j), f v (2 * j + 1)) := by
    intro ch
    simp only [hChdef, mem_biUnion, mem_image, mem_range]
    constructor
    · rintro ⟨v, hv, j, hj, rfl⟩; exact ⟨v, hv, j, hj, rfl⟩
    · rintro ⟨v, hv, j, hj, rfl⟩; exact ⟨v, hv, j, hj, rfl⟩
  have mem_R : ∀ p, p ∈ R ↔ ∃ v ∈ V₀, ∃ i < 2 * cv v, p = ori A₀ v (f v i) := by
    intro p
    simp only [hRdef, mem_biUnion, mem_image, mem_range]
    constructor
    · rintro ⟨v, hv, i, hi, rfl⟩; exact ⟨v, hv, i, hi, rfl⟩
    · rintro ⟨v, hv, i, hi, rfl⟩; exact ⟨v, hv, i, hi, rfl⟩
  have hfN : ∀ v ∈ V₀, ∀ i < 2 * cv v, f v i ∈ Nv v := fun v hv i hi => (hf v hv).1 i hi
  have hfinj : ∀ v ∈ V₀, ∀ i < 2 * cv v, ∀ j < 2 * cv v, f v i = f v j → i = j :=
    fun v hv => (hf v hv).2
  have hfcl : ∀ v ∈ V₀, ∀ i < 2 * cv v, f v i ∈ A ∪ B := fun v hv i hi =>
    (hNv v hv _ (hfN v hv i hi)).1
  have hRX : R ⊆ X := by
    intro p hp
    obtain ⟨v, hv, i, hi, rfl⟩ := (mem_R p).mp hp
    exact (hNv v hv _ (hfN v hv i hi)).2.1
  -- degrees of `R`
  have hRdeg : ∀ w ∈ V₀, edgeDeg R w = 2 * cv w := by
    intro w hw
    unfold edgeDeg
    have : R.filter (fun p => p.1 = w ∨ p.2 = w) =
        (range (2 * cv w)).image fun i => ori A₀ w (f w i) := by
      ext p
      simp only [mem_filter, mem_image, mem_range]
      constructor
      · rintro ⟨hp, ht⟩
        obtain ⟨v, hv, i, hi, rfl⟩ := (mem_R p).mp hp
        have := ori_touch hP hv (hfcl v hv i hi) hw ht
        subst this
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        refine ⟨(mem_R _).mpr ⟨w, hw, i, hi, rfl⟩, ?_⟩
        unfold ori; split_ifs <;> simp
    rw [this, card_image_of_injOn, card_range]
    intro i hi j hj h
    exact hfinj w hw i (mem_range.mp hi) j (mem_range.mp hj)
      (ori_inj hP hw hw (hfcl w hw i (mem_range.mp hi)) (hfcl w hw j (mem_range.mp hj)) h).2
  have hRcard : #R = ∑ v ∈ V₀, 2 * cv v := by
    rw [hRdef, card_biUnion]
    · refine sum_congr rfl fun v hv => ?_
      rw [card_image_of_injOn, card_range]
      intro i hi j hj h
      exact hfinj v hv i (mem_range.mp hi) j (mem_range.mp hj)
        (ori_inj hP hv hv (hfcl v hv i (mem_range.mp hi)) (hfcl v hv j (mem_range.mp hj)) h).2
    · intro v hv v' hv' hvv
      refine disjoint_left.mpr fun p hp hp' => ?_
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      obtain ⟨j, hj, h⟩ := mem_image.mp hp'
      exact hvv (ori_inj hP hv' hv (hfcl v' hv' j (mem_range.mp hj))
        (hfcl v hv i (mem_range.mp hi)) h).1.symm
  have hH'card : #H' + #R = #X := card_sdiff_add_card_eq_card hRX
  have hsumex : ∑ v ∈ V₀, 2 * cv v ≤ ∑ v ∈ V₀, excess X θ v :=
    sum_le_sum fun v _ => (hcv v).2.2.1
  have hH'L : 2 * L ≤ #H' := by omega
  have hH'ev : Even #H' := by
    have h2 : #R = 2 * ∑ v ∈ V₀, cv v := by rw [hRcard, mul_sum]
    obtain ⟨k, hk⟩ := hXev
    exact ⟨k - ∑ v ∈ V₀, cv v, by omega⟩
  have hH'X : H' ⊆ X := sdiff_subset
  have hH'pair : ∀ p ∈ H', p.1 ∈ A ∪ A₀ ∧ p.2 ∈ B ∪ B₀ := fun p hp => hX p (hH'X hp)
  have hH'deg : ∀ v, edgeDeg H' v ≤ θ := by
    intro v
    by_cases hv : v ∈ V₀
    · have : edgeDeg H' v + edgeDeg R v = edgeDeg X v := edgeDeg_sdiff_add hRX v
      rw [hRdeg v hv] at this
      have := (hcv v).2.1
      omega
    · by_cases hc : v ∈ A ∪ B
      · exact (edgeDeg_mono hH'X v).trans ((hclu v hc).trans hc₀)
      · have : edgeDeg X v = 0 := by
          refine edgeDeg_eq_zero fun p hp => ⟨fun h => ?_, fun h => ?_⟩
          · subst h
            rcases mem_union.mp (hX p hp).1 with h' | h'
            · exact hc (mem_union_left _ h')
            · exact hv (mem_union_left _ h')
          · subst h
            rcases mem_union.mp (hX p hp).2 with h' | h'
            · exact hc (mem_union_right _ h')
            · exact hv (mem_union_right _ h')
        have := edgeDeg_mono hH'X v
        omega
  obtain ⟨c, hcL, hcM, hcs, hcT⟩ := exists_even_matchings hST hH'pair hH'deg hH'ev hcount hH'L
  -- facts on the cherries
  have hChmem : ∀ ch ∈ Ch, ch.1 ∈ V₀ ∧ ch.2.1 ∈ Nv ch.1 ∧ ch.2.2 ∈ Nv ch.1 ∧
      ch.2.1 ≠ ch.2.2 ∧ 0 < cv ch.1 := by
    intro ch hch
    obtain ⟨v, hv, j, hj, rfl⟩ := (mem_Ch ch).mp hch
    refine ⟨hv, hfN v hv _ (by omega), hfN v hv _ (by omega), fun h => ?_,
      by show 0 < cv v; omega⟩
    have := hfinj v hv _ (by omega) _ (by omega) h
    omega
  have hChcl : ∀ ch ∈ Ch, ch.2.1 ∈ A ∪ B ∧ ch.2.2 ∈ A ∪ B := fun ch hch =>
    ⟨(hNv _ (hChmem ch hch).1 _ (hChmem ch hch).2.1).1,
      (hNv _ (hChmem ch hch).1 _ (hChmem ch hch).2.2.1).1⟩
  have hcen : ∀ ch ∈ Ch, ∀ ch' ∈ Ch, ¬ IsEnd ch.1 ch' := by
    intro ch hch ch' hch' h
    have h1 := (hChmem ch hch).1
    have h2 := hChcl ch' hch'
    have hn := hP.V₀_not_cluster h1
    rcases h with h | h <;> [rcases mem_union.mp h2.1 with h' | h';
      rcases mem_union.mp h2.2 with h' | h']
    · exact hn.1 (h ▸ h')
    · exact hn.2 (h ▸ h')
    · exact hn.1 (h ▸ h')
    · exact hn.2 (h ▸ h')
  -- a cherry is determined by its centre and one end
  have hch_eq : ∀ ch ∈ Ch, ∀ ch' ∈ Ch, ∀ x, ch.1 = ch'.1 → IsEnd x ch → IsEnd x ch' →
      ch = ch' := by
    intro ch hch ch' hch' x hcc hx hx'
    obtain ⟨v, hv, j, hj, rfl⟩ := (mem_Ch ch).mp hch
    obtain ⟨v', hv', j', hj', rfl⟩ := (mem_Ch ch').mp hch'
    simp only at hcc
    subst hcc
    have key : ∀ a < 2 * cv v, ∀ b < 2 * cv v, f v a = f v b → a = b := hfinj v hv
    unfold IsEnd at hx hx'
    simp only at hx hx'
    have : j = j' := by
      rcases hx with rfl | rfl <;> rcases hx' with h | h
      · have := key _ (by omega) _ (by omega) h; omega
      · have := key _ (by omega) _ (by omega) h; omega
      · have := key _ (by omega) _ (by omega) h; omega
      · have := key _ (by omega) _ (by omega) h; omega
    rw [this]
  have hcentre_le : ∀ w ∈ V₀, #(Ch.filter fun ch => ch.1 = w) ≤ cv w := by
    intro w hw
    refine (card_le_card (s := Ch.filter fun ch => ch.1 = w)
      (t := (range (cv w)).image fun j => (w, f w (2 * j), f w (2 * j + 1))) ?_).trans
      (card_image_le.trans (by simp))
    intro ch hch
    rw [mem_filter] at hch
    obtain ⟨v, hv, j, hj, rfl⟩ := (mem_Ch ch).mp hch.1
    simp only at hch
    obtain ⟨-, rfl⟩ := hch
    exact mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩
  have hchR : ∀ ch ∈ Ch, ori A₀ ch.1 ch.2.1 ∈ R ∧ ori A₀ ch.1 ch.2.2 ∈ R := by
    intro ch hch
    obtain ⟨v, hv, j, hj, rfl⟩ := (mem_Ch ch).mp hch
    exact ⟨(mem_R _).mpr ⟨v, hv, 2 * j, by omega, rfl⟩,
      (mem_R _).mpr ⟨v, hv, 2 * j + 1, by omega, rfl⟩⟩
  have hend_le : ∀ x ∈ A ∪ B, #(Ch.filter fun ch => IsEnd x ch) ≤ edgeDeg R x := by
    intro x hx
    unfold edgeDeg
    refine card_le_card_of_injOn (fun ch => ori A₀ ch.1 x) ?_ ?_
    · intro ch hch
      have hch' := mem_filter.mp hch
      simp only [coe_filter, Set.mem_setOf_eq]
      refine ⟨?_, ?_⟩
      · rcases hch'.2 with h | h
        · rw [h]; exact (hchR ch hch'.1).1
        · rw [h]; exact (hchR ch hch'.1).2
      · unfold ori; split_ifs <;> simp
    · intro ch hch ch' hch' h
      have a := mem_filter.mp hch
      have b := mem_filter.mp hch'
      have := ori_inj hP (hChmem ch a.1).1 (hChmem ch' b.1).1 hx hx h
      exact hch_eq ch a.1 ch' b.1 x this.1 a.2 b.2
  have hcount' : ∀ ch ∈ Ch, edgeDeg H' ch.1 + edgeDeg H' ch.2.1 + edgeDeg H' ch.2.2 +
      #(Ch.filter fun ch' => ch'.1 = ch.1) + #(Ch.filter fun ch' => IsEnd ch.2.1 ch') +
      #(Ch.filter fun ch' => IsEnd ch.2.2 ch') + T₂ ≤ L + 2 := by
    intro ch hch
    obtain ⟨hw, -, -, -, hpos⟩ := hChmem ch hch
    have e1 : edgeDeg H' ch.1 + edgeDeg R ch.1 = edgeDeg X ch.1 := edgeDeg_sdiff_add hRX _
    rw [hRdeg _ hw] at e1
    have e2 : edgeDeg H' ch.2.1 + edgeDeg R ch.2.1 = edgeDeg X ch.2.1 :=
      edgeDeg_sdiff_add hRX _
    have e3 : edgeDeg H' ch.2.2 + edgeDeg R ch.2.2 = edgeDeg X ch.2.2 :=
      edgeDeg_sdiff_add hRX _
    have f2 := hend_le _ (hChcl ch hch).1
    have f3 := hend_le _ (hChcl ch hch).2
    have g2 := hclu _ (hChcl ch hch).1
    have g3 := hclu _ (hChcl ch hch).2
    have h1 := hcentre_le _ hw
    have h2 := hcap _ hw
    obtain ⟨h0, h4, -, h5⟩ := hcv ch.1
    rcases h0 with h0 | h0
    · omega
    · omega
  obtain ⟨τ, hτL, hτM, hτC⟩ := exists_cherry_assignment (H := H') (c := c) (L := L) (T₂ := T₂)
    Ch hcen hcount'
  -- the classes
  set M : ℕ → Finset (V × V) := fun s => cls H' c s with hMdef
  set C : ℕ → Finset (V × V × V) := fun s => Ch.filter fun ch => τ ch = s with hCdef
  have hD : ∀ s, IsClassData A A₀ B B₀ (M s) (C s) := by
    intro s
    refine ⟨hP, fun p hp => hH'pair p (mem_cls.mp hp).1, fun p hp p' hp' hpp => ?_,
      fun ch hch => ?_, fun ch hch => (hChmem ch (mem_filter.mp hch).1).2.2.2.1,
      fun ch hch x hx hxM => ?_, fun ch hch ch' hch' hcc => ?_⟩
    · have a := mem_cls.mp hp; have b := mem_cls.mp hp'
      exact hcM p a.1 p' b.1 (a.2.trans b.2.symm) hpp
    · have hch' := (mem_filter.mp hch).1
      obtain ⟨hw, h1, h2, -, -⟩ := hChmem ch hch'
      by_cases hA₀ : ch.1 ∈ A₀
      · exact Or.inl ⟨hA₀, (hNv _ hw _ h1).2.2.1 hA₀, (hNv _ hw _ h2).2.2.1 hA₀⟩
      · have hB₀ : ch.1 ∈ B₀ := (mem_union.mp hw).resolve_left hA₀
        exact Or.inr ⟨hB₀, (hNv _ hw _ h1).2.2.2 hB₀, (hNv _ hw _ h2).2.2.2 hB₀⟩
    · obtain ⟨p, hp, hxp⟩ := mem_pairVerts.mp hxM
      have a := mem_cls.mp hp
      have b := mem_filter.mp hch
      have := hτM ch b.1 p a.1 (a.2.trans b.2.symm) x hx
      rcases hxp with rfl | rfl
      · exact this.1 rfl
      · exact this.2 rfl
    · have a := mem_filter.mp hch; have b := mem_filter.mp hch'
      exact hτC ch a.1 ch' b.1 hcc (a.2.trans b.2.symm)
  have hev : ∀ s < L, Even #(M s) := fun s hs => (hcs s hs).1
  have hCcard : ∀ s, #(C s) ≤ #V₀ := by
    intro s
    refine card_le_card_of_injOn (fun ch => ch.1) (fun ch hch => ?_) (fun ch hch ch' hch' h => ?_)
    · exact (hChmem ch (mem_filter.mp hch).1).1
    · by_contra hne
      have a := mem_filter.mp hch; have b := mem_filter.mp hch'
      exact hτC ch a.1 ch' b.1 hne (a.2.trans b.2.symm) ch.1 (by simp [mem_cherryVerts])
        (by rw [mem_cherryVerts]; exact Or.inl h)
  have hMcard : ∀ s < L, #(M s) ≤ (#X + (θ + 1)) / (θ + 1) := by
    intro s hs
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    have := (hcs s hs).2.2
    have h' : #H' ≤ #X := card_le_card hH'X
    simp only [hMdef]
    omega
  -- the classifying function
  set chOf : V × V → V × V × V := fun p =>
    if h : ∃ ch ∈ Ch, p = ori A₀ ch.1 ch.2.1 ∨ p = ori A₀ ch.1 ch.2.2 then h.choose
    else (p.1, p.1, p.1) with hchOf
  have hchOf : ∀ ch ∈ Ch, ∀ x, IsEnd x ch → chOf (ori A₀ ch.1 x) = ch := by
    intro ch hch x hx
    have hex : ∃ ch' ∈ Ch, ori A₀ ch.1 x = ori A₀ ch'.1 ch'.2.1 ∨
        ori A₀ ch.1 x = ori A₀ ch'.1 ch'.2.2 := ⟨ch, hch, hx.imp (congrArg _) (congrArg _)⟩
    simp only [hchOf, hex, ↓reduceDIte]
    obtain ⟨h1, h2⟩ := hex.choose_spec
    have hxc : x ∈ A ∪ B := by
      rcases hx with rfl | rfl
      · exact (hChcl ch hch).1
      · exact (hChcl ch hch).2
    rcases h2 with h2 | h2
    · have := ori_inj hP (hChmem ch hch).1 (hChmem _ h1).1 hxc (hChcl _ h1).1 h2
      exact (hch_eq ch hch _ h1 x this.1 hx (Or.inl this.2)).symm
    · have := ori_inj hP (hChmem ch hch).1 (hChmem _ h1).1 hxc (hChcl _ h1).2 h2
      exact (hch_eq ch hch _ h1 x this.1 hx (Or.inr this.2)).symm
  have hRch : ∀ p ∈ R, ∃ ch ∈ Ch, ∃ x, IsEnd x ch ∧ p = ori A₀ ch.1 x := by
    intro p hp
    obtain ⟨v, hv, i, hi, rfl⟩ := (mem_R p).mp hp
    refine ⟨(v, f v (2 * (i / 2)), f v (2 * (i / 2) + 1)), (mem_Ch _).mpr
      ⟨v, hv, i / 2, by omega, rfl⟩, f v i, ?_, rfl⟩
    unfold IsEnd
    simp only
    rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; congr 1; omega
    · right; congr 1; omega
  set κ : V × V → ℕ := fun p => if p ∈ H' then c p else τ (chOf p) with hκdef
  have hκR : ∀ ch ∈ Ch, ∀ x, IsEnd x ch → κ (ori A₀ ch.1 x) = τ ch ∧ ori A₀ ch.1 x ∈ X := by
    intro ch hch x hx
    have hR : ori A₀ ch.1 x ∈ R := by
      rcases hx with rfl | rfl
      · exact (hchR ch hch).1
      · exact (hchR ch hch).2
    have hnH : ori A₀ ch.1 x ∉ H' := fun h => (mem_sdiff.mp h).2 hR
    refine ⟨?_, hRX hR⟩
    simp only [hκdef, hnH, ↓reduceIte, hchOf ch hch x hx]
  have hsym_ori : ∀ v x : V, s((ori A₀ v x).1, (ori A₀ v x).2) = s(x, v) := by
    intro v x
    unfold ori
    split_ifs
    · exact Sym2.eq_swap
    · rfl
  refine ⟨κ, fun s => classCand A₀ B₀ (M s) (C s), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    by_cases hpH : p ∈ H'
    · simp only [hκdef, hpH, ↓reduceIte]; exact hcL p hpH
    · have hpR : p ∈ R := by
        by_contra h
        exact hpH (mem_sdiff.mpr ⟨hp, h⟩)
      obtain ⟨ch, hch, x, hx, rfl⟩ := hRch p hpR
      rw [(hκR ch hch x hx).1]
      exact (hτL ch hch).2
  · intro s hs
    refine ⟨isESC_classCand (hD s) (hev s hs) (le_trans ?_ hsize), ?_⟩
    · have h1 := hMcard s hs
      have h2 := hCcard s
      exact_mod_cast (by omega : #(M s) + 2 * #(C s) ≤
        (#X + (θ + 1)) / (θ + 1) + 2 * #V₀)
    · have h1 := classCand_ℓ (A₀ := A₀) (B₀ := B₀) (C := C s) (hev s hs)
      have h2 : 0 < #(M s) := (hcs s hs).2.1
      show 0 < (classCand A₀ B₀ (M s) (C s)).ℓ
      omega
  · intro s hs e
    rw [mem_classCand_edges (hD s) (hev s hs)]
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨ch, hch, he⟩)
      · have a := mem_cls.mp hp
        refine ⟨p, hH'X a.1, ?_, rfl⟩
        simp only [hκdef, a.1, ↓reduceIte]; exact a.2
      · have b := mem_filter.mp hch
        rcases he with rfl | rfl
        · obtain ⟨h1, h2⟩ := hκR ch b.1 ch.2.1 (Or.inl rfl)
          exact ⟨_, h2, h1.trans b.2, (hsym_ori _ _).symm⟩
        · obtain ⟨h1, h2⟩ := hκR ch b.1 ch.2.2 (Or.inr rfl)
          refine ⟨_, h2, h1.trans b.2, ?_⟩
          rw [hsym_ori]; exact Sym2.eq_swap
    · rintro ⟨p, hp, hps, rfl⟩
      by_cases hpH : p ∈ H'
      · left
        simp only [hκdef, hpH, ↓reduceIte] at hps
        exact ⟨p, mem_cls.mpr ⟨hpH, hps⟩, rfl⟩
      · right
        have hpR : p ∈ R := by
          by_contra h
          exact hpH (mem_sdiff.mpr ⟨hp, h⟩)
        obtain ⟨ch, hch, x, hx, rfl⟩ := hRch p hpR
        have := (hκR ch hch x hx).1
        refine ⟨ch, mem_filter.mpr ⟨hch, this ▸ hps⟩, ?_⟩
        rw [hsym_ori]
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr Sym2.eq_swap
  · intro s hs
    refine classCand_isChain (hD s) (hev s hs) (fun p hp => Or.inl (hH'X (mem_cls.mp hp).1))
      (fun ch hch => ?_)
    have b := (mem_filter.mp hch).1
    have h1 := (hκR ch b ch.2.1 (Or.inl rfl)).2
    have h2 := (hκR ch b ch.2.2 (Or.inr rfl)).2
    unfold ori at h1 h2
    split_ifs at h1 h2
    · exact ⟨Or.inr h1, Or.inl h2⟩
    · exact ⟨Or.inl h1, Or.inr h2⟩
  · intro s hs v hv
    rcases mem_classCand_verts (hD s) (hev s hs) hv with h | h | ⟨ch, hch, hvc⟩
    · exact Or.inl h
    · obtain ⟨p, hp, hvp⟩ := mem_pairVerts.mp h
      have a := mem_cls.mp hp
      refine Or.inr ⟨p, hH'X a.1, ?_, hvp⟩
      simp only [hκdef, a.1, ↓reduceIte]; exact a.2
    · have b := mem_filter.mp hch
      have touch : ∀ x, IsEnd x ch → (v = (ori A₀ ch.1 x).1 ∨ v = (ori A₀ ch.1 x).2) →
          ∃ p ∈ X, κ p = s ∧ (v = p.1 ∨ v = p.2) := fun x hx h =>
        ⟨_, (hκR ch b.1 x hx).2, (hκR ch b.1 x hx).1.trans b.2, h⟩
      right
      rw [mem_cherryVerts] at hvc
      rcases hvc with rfl | rfl | rfl
      · refine touch ch.2.1 (Or.inl rfl) ?_
        unfold ori; split_ifs <;> simp
      · refine touch ch.2.1 (Or.inl rfl) ?_
        unfold ori; split_ifs <;> simp
      · refine touch ch.2.2 (Or.inr rfl) ?_
        unfold ori; split_ifs <;> simp
  · intro s hs
    have hsL : s < L := by omega
    have hin : ∀ q ∈ X, κ q = s → q ∈ H' := by
      intro q hq hqs
      by_contra hqH
      have hqR : q ∈ R := by
        by_contra h
        exact hqH (mem_sdiff.mpr ⟨hq, h⟩)
      obtain ⟨ch, hch, x, hx, rfl⟩ := hRch q hqR
      rw [(hκR ch hch x hx).1] at hqs
      have := (hτL ch hch).1
      omega
    refine ⟨?_, fun p hp p' hp' h1 h2 hpp => ?_, ?_⟩
    · have h1 := classCand_ℓ (A₀ := A₀) (B₀ := B₀) (C := C s) (hev s hsL)
      have h2 : #(M s) = 2 := hcT s hs
      show (classCand A₀ B₀ (M s) (C s)).ℓ = 1
      omega
    · have a := hin p hp h1
      have b := hin p' hp' h2
      simp only [hκdef, a, b, ↓reduceIte] at h1 h2
      exact hcM p a p' b (h1.trans h2.symm) hpp
    · refine (congrArg card ?_).trans (hcT s hs)
      ext q
      constructor
      · intro hq
        obtain ⟨hqX, hqs⟩ := mem_filter.mp hq
        have a := hin q hqX hqs
        simp only [hκdef, a, ↓reduceIte] at hqs
        exact mem_cls.mpr ⟨a, hqs⟩
      · intro hq
        have a := mem_cls.mp hq
        refine mem_filter.mpr ⟨hH'X a.1, ?_⟩
        simp only [hκdef, a.1, ↓reduceIte]; exact a.2

end CKLOT
