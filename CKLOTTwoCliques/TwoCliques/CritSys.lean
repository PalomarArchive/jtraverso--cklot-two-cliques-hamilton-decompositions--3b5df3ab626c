/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CritCand
public import CKLOTTwoCliques.TwoCliques.NonCrit16

/-!
# One slice of the critical case: candidates and localized systems (CKLOT, proof of Lemma 2.7.4)

For one slice, given its set `X` of `A'B'`-pairs and a decomposition of `X` into `L` classes
(Lemma 3.3.3: two-pair matchings plus at most one cherry, the first `t + r` of them plain
matchings with degree one at the vertices of `Wb`), `crit_slice_systems` orders the classes so
that

* the first `L₁` contain only local pairs (`loc`) and are extended inside the host `H` to
  edge-disjoint Hamilton exceptional systems (Lemma 3.2.4); among them the first `t` have degree
  one at every vertex of `Wb`;
* the last `r` contain all non-local pairs (at most `δ₁` of them) and otherwise only plain
  matchings, so that their degrees on `V₀` add up to at most `r + δ₁`.

All candidates are Hamilton exceptional system candidates with `ℓ = 1` (`isESC_of_isClass`).
-/

@[expose] public section

namespace CKLOT

namespace Crit

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- A plain class (no cherry) has degree at most one everywhere. -/
theorem edgeDeg_le_one_of_isClass {S T Acl : Finset V} (hST : Disjoint S T)
    {M : Finset (V × V)} {C : Finset (V × V × V)} (h : IsClass S T Acl M C) (hC : C = ∅)
    (v : V) : edgeDeg (M ∪ chPairs S C) v ≤ 1 := by
  rw [hC]
  simp only [chPairs, biUnion_empty, union_empty]
  unfold edgeDeg
  refine card_le_one.mpr fun p hp p' hp' => ?_
  obtain ⟨hpM, hpv⟩ := mem_filter.mp hp
  obtain ⟨hp'M, hp'v⟩ := mem_filter.mp hp'
  by_contra hne
  obtain ⟨h1, h2⟩ := h.matching p hpM p' hp'M hne
  have a := h.sides p hpM
  have b := h.sides p' hp'M
  rcases hpv with e1 | e1 <;> rcases hp'v with e2 | e2
  · exact h1 (e1.trans e2.symm)
  · exact disjoint_left.mp hST a.1 ((e1.trans e2.symm) ▸ b.2)
  · exact disjoint_left.mp hST b.1 ((e2.trans e1.symm) ▸ a.2)
  · exact h2 (e1.trans e2.symm)

set_option maxHeartbeats 1000000 in
/-- **One slice of the critical case.** See the module docstring. -/
theorem crit_slice_systems {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀) {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) (hε₀' : ε₀ ≤ 1 / 64) (hV₀ : ((A₀ ∪ B₀).card : ℝ) ≤ ε₀ * Fintype.card V)
    (hsq : (8 : ℝ) ≤ √ε₀ * Fintype.card V)
    (H : SimpleGraph V) [DecidableRel H.Adj] {X : Finset (V × V)}
    (hX : ∀ p ∈ X, p.1 ∈ A ∪ A₀ ∧ p.2 ∈ B ∪ B₀) (loc : V × V → Prop) [DecidablePred loc]
    {L L₁ r t δ₁ η : ℕ} (hL : L = L₁ + r) (htr : t + r ≤ L)
    (hbad : #(X.filter fun p => ¬ loc p) ≤ δ₁) (hδr : δ₁ ≤ r) (Wb : Finset V)
    (hcls : ∃ (Mc : ℕ → Finset (V × V)) (Cc : ℕ → Finset (V × V × V)),
      (∀ s < L, IsClass (A ∪ A₀) (B ∪ B₀) (A ∪ B) (Mc s) (Cc s)) ∧
      (∀ s < L, Mc s ∪ chPairs (A ∪ A₀) (Cc s) ⊆ X) ∧
      (∀ p ∈ X, ∃ s < L, p ∈ Mc s ∪ chPairs (A ∪ A₀) (Cc s)) ∧
      (∀ s < L, ∀ s' < L, ∀ p, p ∈ Mc s ∪ chPairs (A ∪ A₀) (Cc s) →
        p ∈ Mc s' ∪ chPairs (A ∪ A₀) (Cc s') → s = s') ∧
      (∀ s < t + r, Cc s = ∅ ∧ ∀ w ∈ Wb, edgeDeg (Mc s) w = 1))
    (hb5A : ∀ v ∈ A₀, 2 * L ≤ neighboursIn H A v + edgeDeg X v + η)
    (hb5B : ∀ v ∈ B₀, 2 * L ≤ neighboursIn H B v + edgeDeg X v + η)
    (hr : √ε₀ * Fintype.card V + η + δ₁ ≤ r) :
    ∃ (C : ℕ → Finset (V × V)) (F : ℕ → ExcCand V) (J : ℕ → ExcSys V),
      (∀ j < L, C j ⊆ X) ∧ (∀ p ∈ X, ∃ j < L, p ∈ C j) ∧
      (∀ j < L, ∀ j' < L, j ≠ j' → ∀ p ∈ C j, p ∉ C j') ∧
      (∀ j < L, IsESC A A₀ B B₀ ε₀ (Fintype.card V) (F j) ∧ (F j).ℓ = 1) ∧
      (∀ j < L, ∀ e, (∃ l ∈ (F j).paths, e ∈ pathEdges l) ↔ ∃ p ∈ C j, e = s(p.1, p.2)) ∧
      (∀ j < L, ∀ l ∈ (F j).paths, l.IsChain fun u v => (u, v) ∈ C j ∨ (v, u) ∈ C j) ∧
      (∀ j < L₁, ∀ p ∈ C j, loc p) ∧ (∀ j < t, ∀ w ∈ Wb, edgeDeg (C j) w = 1) ∧
      (∀ v ∈ A₀ ∪ B₀, ∑ j ∈ Ico L₁ L, edgeDeg (C j) v ≤ r + δ₁) ∧
      (∀ j < L₁, IsSys324 H A A₀ B B₀ ε₀ (C j) (F j) (J j)) ∧
      (∀ j < L₁, ∀ j' < L₁, j ≠ j' → ∀ e ∈ (J j).edges, e ∉ (J j').edges) ∧
      (∀ j < t, #(C j) = 2) := by
  classical
  have hST := hP.ST
  obtain ⟨Mc, Cc, hMc, hsub, hcov, hdisj, hspec⟩ := hcls
  set cls : ℕ → Finset (V × V) := fun s => Mc s ∪ chPairs (A ∪ A₀) (Cc s) with hcls
  -- the class of a pair
  let κ : V × V → ℕ := fun p => if h : ∃ s < L, p ∈ cls s then h.choose else 0
  have hκ : ∀ p ∈ X, κ p < L ∧ p ∈ cls (κ p) := by
    intro p hp
    have h := hcov p hp
    have e : κ p = h.choose := dif_pos h
    rw [e]
    exact h.choose_spec
  have hκeq : ∀ s < L, ∀ p ∈ cls s, κ p = s := by
    intro s hs p hp
    have h := hκ p (hsub s hs hp)
    exact hdisj _ h.1 s hs p h.2 hp
  -- the bad classes
  set Bad := (range L).filter fun s => ∃ p ∈ cls s, ¬ loc p with hBad
  have hBadc : #Bad ≤ δ₁ := by
    refine le_trans (card_le_card (t := (X.filter fun p => ¬ loc p).image κ) ?_)
      (card_image_le.trans hbad)
    intro s hs
    obtain ⟨hsL, p, hp, hpl⟩ := mem_filter.mp hs
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hsub s (mem_range.mp hsL) hp, hpl⟩,
      hκeq s (mem_range.mp hsL) p hp⟩
  set Good2 := range (t + r) \ Bad with hGood2
  have hGc : t + r ≤ #Good2 + #Bad := by
    have := card_sdiff_add_card_inter (range (t + r)) Bad
    have h2 : #(range (t + r) ∩ Bad) ≤ #Bad := card_le_card inter_subset_right
    rw [card_range] at this
    simp only [hGood2]
    omega
  obtain ⟨Q', hQ'G, hQ'c⟩ := exists_subset_card_eq (s := Good2) (n := r - #Bad) (by omega)
  obtain ⟨X₁, hX₁, hX₁c⟩ := exists_subset_card_eq (s := Good2 \ Q') (n := t) (by
    rw [card_sdiff_of_subset hQ'G]; omega)
  set X₃ := Bad ∪ Q' with hX₃
  set X₂ := range L \ (X₁ ∪ X₃) with hX₂
  have hGL : Good2 ⊆ range L := fun s hs => mem_range.mpr
    (lt_of_lt_of_le (mem_range.mp (mem_sdiff.mp hs).1) htr)
  have hBQ : Disjoint Bad Q' := disjoint_left.mpr fun s h1 h2 => (mem_sdiff.mp (hQ'G h2)).2 h1
  have hX₃c : #X₃ = r := by rw [hX₃, card_union_of_disjoint hBQ, hQ'c]; omega
  have h13 : Disjoint X₁ X₃ := by
    refine disjoint_left.mpr fun s h1 h3 => ?_
    have h1' := hX₁ h1
    rcases mem_union.mp h3 with h | h
    · exact (mem_sdiff.mp (mem_sdiff.mp h1').1).2 h
    · exact (mem_sdiff.mp h1').2 h
  have hX₁L : X₁ ⊆ range L := fun s hs => hGL (mem_sdiff.mp (hX₁ hs)).1
  have hX₃L : X₃ ⊆ range L := by
    intro s hs
    rcases mem_union.mp hs with h | h
    · exact (mem_filter.mp h).1
    · exact hGL (hQ'G h)
  have hun : X₁ ∪ X₂ ∪ X₃ = range L := by
    ext s
    simp only [hX₂, mem_union, mem_sdiff]
    constructor
    · rintro ((h | ⟨h, -⟩) | h)
      · exact hX₁L h
      · exact h
      · exact hX₃L h
    · intro h
      by_cases h1 : s ∈ X₁
      · exact Or.inl (Or.inl h1)
      by_cases h3 : s ∈ X₃
      · exact Or.inr h3
      exact Or.inl (Or.inr ⟨h, fun h' => h'.elim h1 h3⟩)
  have hX₂c : #X₂ = L₁ - t := by
    have h := card_sdiff_add_card_eq_card (s := X₁ ∪ X₃) (t := range L)
      (union_subset hX₁L hX₃L)
    rw [card_union_of_disjoint h13, card_range, hX₁c, hX₃c] at h
    rw [hX₂]; omega
  obtain ⟨π, hπ1, hπ2, hπ3, hπinj, hπsurj, hπL⟩ := exists_perm_of_parts X₁ X₂ X₃
    (disjoint_left.mpr fun s h1 h2 => (mem_sdiff.mp h2).2 (mem_union_left _ h1))
    h13 (disjoint_left.mpr fun s h2 h3 => (mem_sdiff.mp h2).2 (mem_union_right _ h3)) hun
  rw [hX₁c] at hπ1
  rw [hX₁c, hX₂c] at hπ2 hπ3
  have htL₁ : t ≤ L₁ := by omega
  set C : ℕ → Finset (V × V) := fun j => cls (π j) with hC
  set F : ℕ → ExcCand V := fun j => classCand A₀ B₀ (Mc (π j)) (Cc (π j)) with hF
  have hCX : ∀ j < L, C j ⊆ X := fun j hj => hsub (π j) (hπL j hj)
  have hFE : ∀ j < L, ∀ e, (∃ l ∈ (F j).paths, e ∈ pathEdges l) ↔ ∃ p ∈ C j, e = s(p.1, p.2) :=
    fun j hj e => classCand_edges_iff hP (hMc (π j) (hπL j hj))
  have hch : ∀ j < L, ∀ l ∈ (F j).paths, l.IsChain fun u v => (u, v) ∈ C j ∨ (v, u) ∈ C j := by
    intro j hj l hl
    refine isChain_of_pathEdges fun a b hab => ?_
    obtain ⟨p, hp, he⟩ := (hFE j hj _).mp ⟨l, hl, hab⟩
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [h1, h2]; exact hp
    · right; rw [h1, h2]; exact hp
  have hCdisj : ∀ j < L, ∀ j' < L, j ≠ j' → ∀ p ∈ C j, p ∉ C j' := by
    intro j hj j' hj' hjj p hp hp'
    exact hjj (hπinj j hj j' hj' (hdisj _ (hπL j hj) _ (hπL j' hj') p hp hp'))
  have hFj : ∀ j < L, IsESC A A₀ B B₀ ε₀ (Fintype.card V) (F j) ∧ (F j).ℓ = 1 :=
    fun j hj => isESC_of_isClass hP (hMc (π j) (hπL j hj)) hsq
  have hCE : ∀ j < L, ∀ p ∈ C j, p.1 ∈ A ∪ A₀ ∧ p.2 ∈ B ∪ B₀ :=
    fun j hj p hp => hX p (hCX j hj hp)
  -- degrees of the last `r` candidates
  have hdeg1 : ∀ j < L, π j < t + r → ∀ v, edgeDeg (C j) v ≤ 1 := fun j hj hjt v =>
    edgeDeg_le_one_of_isClass hST (hMc (π j) (hπL j hj)) (hspec (π j) hjt).1 v
  have hlast : ∀ v ∈ A₀ ∪ B₀, ∑ j ∈ Ico L₁ L, edgeDeg (C j) v ≤ r + δ₁ := by
    intro v _
    have hpt : ∀ j ∈ Ico L₁ L, edgeDeg (C j) v ≤ 1 + (if π j ∈ Bad then 1 else 0) := by
      intro j hj
      have hj' := mem_Ico.mp hj
      split_ifs with hb
      · exact (edgeDeg_le_two_of_candidate hST (hCE j hj'.2) (hFj j hj'.2).1.nodup
          (hFE j hj'.2) v)
      · have h3 := hπ3 j (by omega) hj'.2
        have hq : π j ∈ Q' := (mem_union.mp h3).resolve_left hb
        have := hdeg1 j hj'.2 (mem_range.mp (mem_sdiff.mp (hQ'G hq)).1) v
        omega
    have h1 := sum_le_sum hpt
    rw [sum_add_distrib, sum_const, Nat.card_Ico, smul_eq_mul, mul_one, sum_boole] at h1
    have h2 : #((Ico L₁ L).filter fun j => π j ∈ Bad) ≤ #Bad :=
      card_le_card_of_injOn π (fun j hj => (mem_filter.mp hj).2)
        (fun j hj j' hj' h => hπinj j (mem_Ico.mp (mem_filter.mp hj).1).2 j'
          (mem_Ico.mp (mem_filter.mp hj').1).2 h)
    simp only [Nat.cast_id] at h1
    omega
  -- the degree conditions of Lemma 3.2.4
  have hsumX : ∀ v, edgeDeg X v = ∑ j ∈ range L₁, edgeDeg (C j) v +
      ∑ j ∈ Ico L₁ L, edgeDeg (C j) v := by
    intro v
    rw [sum_range_add_sum_Ico _ (by omega : L₁ ≤ L),
      edgeDeg_eq_sum_of_partition (range L) cls X
        (fun s hs s' hs' hss => disjoint_left.mpr fun p h1 h2 =>
          hss (hdisj s (mem_range.mp hs) s' (mem_range.mp hs') p h1 h2))
        (fun s hs => hsub s (mem_range.mp hs))
        (fun p hp => by
          obtain ⟨s, hs, hps⟩ := hcov p hp
          exact ⟨s, mem_range.mpr hs, hps⟩) v]
    symm
    refine sum_bij (fun j _ => π j) (fun j hj => mem_range.mpr (hπL j (mem_range.mp hj)))
      (fun j hj j' hj' h => hπinj j (mem_range.mp hj) j' (mem_range.mp hj') h)
      (fun s hs => ?_) (fun j _ => rfl)
    obtain ⟨j, hj, rfl⟩ := hπsurj s (mem_range.mp hs)
    exact ⟨j, mem_range.mpr hj, rfl⟩
  have hd : ∀ (Y : Finset V) (v : V), v ∈ A₀ ∪ B₀ →
      2 * L ≤ neighboursIn H Y v + edgeDeg X v + η →
      √ε₀ * Fintype.card V + 2 * L₁ ≤ neighboursIn H Y v + ∑ j ∈ range L₁, edgeDeg (C j) v := by
    intro Y v hv h5
    have h1 := hsumX v
    have h2 := hlast v hv
    have h3 : (2 * L₁ + r : ℕ) ≤ neighboursIn H Y v + ∑ j ∈ range L₁, edgeDeg (C j) v + η + δ₁ := by
      omega
    have h3' : ((2 * L₁ + r : ℕ) : ℝ) ≤
        ((neighboursIn H Y v + ∑ j ∈ range L₁, edgeDeg (C j) v + η + δ₁ : ℕ) : ℝ) := by
      exact_mod_cast h3
    push_cast at h3' ⊢
    linarith
  obtain ⟨J, hJ, hJd⟩ := lemma_3_2_4 H hε₀ hε₀' hP hV₀ L₁ F C
    (fun j hj => ⟨(hFj j (by omega)).1, by rw [(hFj j (by omega)).2]; exact one_pos⟩)
    (fun j hj => hCE j (by omega)) (fun j hj => hFE j (by omega))
    (fun j hj => hch j (by omega)) (fun j hj j' hj' => hCdisj j (by omega) j' (by omega))
    (fun v hv => hd A v (mem_union_left _ hv) (hb5A v hv))
    (fun v hv => hd B v (mem_union_right _ hv) (hb5B v hv))
  refine ⟨C, F, J, hCX, fun p hp => ?_, hCdisj, hFj, hFE, hch, fun j hj p hp => ?_,
    fun j hj w hw => ?_, hlast, hJ, hJd, fun j hj => ?_⟩
  · obtain ⟨j, hj, hjs⟩ := hπsurj (κ p) (hκ p hp).1
    refine ⟨j, hj, ?_⟩
    show p ∈ cls (π j)
    rw [hjs]; exact (hκ p hp).2
  · by_contra hl
    have hb : π j ∈ Bad := mem_filter.mpr ⟨mem_range.mpr (hπL j (by omega)), p, hp, hl⟩
    have h3 : π j ∈ X₃ := mem_union_left _ hb
    rcases Nat.lt_or_ge j t with hjt | hjt
    · exact disjoint_left.mp h13 (hπ1 j hjt) h3
    · exact (mem_sdiff.mp (hπ2 j hjt (by omega))).2 (mem_union_right _ h3)
  · have h1 := hX₁ (hπ1 j hj)
    have hjt : π j < t + r := mem_range.mp (mem_sdiff.mp (mem_sdiff.mp h1).1).1
    obtain ⟨hC0, hdeg⟩ := hspec (π j) hjt
    show edgeDeg (Mc (π j) ∪ chPairs (A ∪ A₀) (Cc (π j))) w = 1
    rw [hC0]
    simp only [chPairs, biUnion_empty, union_empty]
    exact hdeg w hw
  · have h1 := hX₁ (hπ1 j hj)
    have hjt : π j < t + r := mem_range.mp (mem_sdiff.mp (mem_sdiff.mp h1).1).1
    have hC0 := (hspec (π j) hjt).1
    show #(Mc (π j) ∪ chPairs (A ∪ A₀) (Cc (π j))) = 2
    rw [hC0]
    simp only [chPairs, biUnion_empty, union_empty]
    exact (hMc (π j) (hπL j (by omega))).card_M

end Crit

end CKLOT
