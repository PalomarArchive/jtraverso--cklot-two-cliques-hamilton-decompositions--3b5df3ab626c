/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dSys273
public import CKLOTTwoCliques.TwoCliques.P4dSys274
public import CKLOTTwoCliques.TwoCliques.P4dSys275
public import CKLOTTwoCliques.TwoCliques.Choice261

@[expose] public section

/-!
# Theorem 1.3.3, Step 3: the first application of Lemmas 2.7.3–2.7.5

After Lemma 2.6.3 has produced `G₀` (`p`-regular, `p = n̂`), Lemma 2.4.2 gives an exceptional
scheme `(G*, P)` with `K` clusters per side for `G* = G - G[A] - G[B] - G₀`
(`crossGraph (G \ G₀) A B`). `exists_first_systems` applies Corollary 2.7.2 to `G` and the cut
`A' = A₀ ∪ A`, and then Lemma 2.7.3 (non-critical), Lemma 2.7.4 (critical) or Lemma 2.7.5
(`e(A', B') < D`) with concrete parameters: for every pair `(i, i')` of clusters it returns
`t` systems `J i i' s` (`s < t`) which are

* Hamilton exceptional systems with `ℓ = 1` (crossing `(A', B')` exactly twice when
  `e(A', B') < D`), or — only when `e(A', B') < D` — matching exceptional systems without
  `A'B'`-edges,
* paths in `G*`, `(i, i')`-localized, pairwise edge-disjoint,
* in the critical case, with exactly one `A'B'`-edge at `w ∈ {w₁, w₂}` whenever
  `40 d_{G[A', B']}(w) ≥ 11 D` ((b2), used to check (2.7.1) in the second application).

These are the systems `J_CA`, `J_PCA` of the memoir from which `G^rob` is built.
The hypotheses are those of `Steps2to8` (Lemma 2.6.3's (i), (ii), (iv), (v)) plus the simple
parameter hypotheses of `lemma_2_7_3_concrete`.
-/

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The output of the first application of Lemmas 2.7.3–2.7.5. -/
def FirstSysSpec (G G₀ : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G₀.Adj] (D : ℕ)
    (A A₀ B B₀ : Finset V) {K : ℕ} (Acl Bcl : Fin K → Finset V) (ε₀ : ℝ) (t : ℕ) (w₁ w₂ : V)
    (J : Fin K → Fin K → ℕ → ExcSys V) : Prop :=
  (∀ i i', ∀ s < t,
    ((IsHES A A₀ B B₀ ε₀ (Fintype.card V) (J i i' s) ∧ (J i i' s).ℓ = 1 ∧
        (#(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D → (J i i' s).HasTwoCross (A₀ ∪ A) (B₀ ∪ B))) ∨
      (#(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D ∧ IsMES A A₀ B B₀ (J i i' s) ∧
        (J i i' s).HasNoCross (A₀ ∪ A) (B₀ ∪ B))) ∧
    (∀ q ∈ (J i i' s).paths, Link (crossGraph (G \ G₀) A B).Adj q.src q.inner q.tgt) ∧
    (J i i' s).IsLocalized A₀ B₀ (Acl i) (Bcl i')) ∧
  (∀ i i' j j', ∀ s < t, ∀ s' < t, (i, i', s) ≠ (j, j', s') →
    ∀ e ∈ (J i i' s).edges, e ∉ (J j j' s').edges) ∧
  (D ≤ #(pairs G (A₀ ∪ A) (B₀ ∪ B)) → IsCritical G (A₀ ∪ A) D →
    ∀ i i', ∀ s < t, ∀ w, (w = w₁ ∨ w = w₂) → 11 * D ≤ 40 * crossDeg G (A₀ ∪ A) w →
      edgeDeg ((pairs (crossGraph (G \ G₀) A B) (A₀ ∪ A) (B₀ ∪ B)).filter
        fun q => s(q.1, q.2) ∈ (J i i' s).edges) w = 1)

omit [Fintype V] [DecidableEq V] in
theorem crossGraph_sdiff_comm (G G₀ : SimpleGraph V) (A B : Finset V) :
    crossGraph (G \ G₀) A B = crossGraph G A B \ G₀ := by
  ext u v
  simp only [crossGraph_adj, SimpleGraph.sdiff_adj]
  tauto

/-- The cross pairs of `G* = G - G[A] - G[B] - G₀` are the cross pairs of `G` not in `G₀`. -/
theorem pairs_crossGraph_sdiff (G G₀ : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G₀.Adj]
    {A A₀ B B₀ : Finset V} (hST : Disjoint (A₀ ∪ A) (B₀ ∪ B)) :
    pairs (crossGraph (G \ G₀) A B) (A₀ ∪ A) (B₀ ∪ B) =
      (pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀.Adj q.1 q.2 := by
  ext q
  simp only [pairs, mem_filter, mem_univ, true_and, crossGraph_adj, SimpleGraph.sdiff_adj]
  constructor
  · rintro ⟨h1, h2, ⟨h3, h4⟩, -⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨h1, h2, ⟨h3, h4⟩, ?_⟩
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact disjoint_left.mp hST (mem_union_right _ h) h2
    · exact disjoint_left.mp hST h1 (mem_union_right _ h)

theorem pairs_sub_eq_filter (G G₀ : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G₀.Adj]
    (hG₀ : G₀ ≤ G) (S T : Finset V) :
    pairs G₀ S T = (pairs G S T).filter fun q => G₀.Adj q.1 q.2 := by
  ext q
  simp only [pairs, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, hG₀ h3⟩, h3⟩
  · rintro ⟨⟨h1, h2, -⟩, h3⟩; exact ⟨h1, h2, h3⟩

omit [Fintype V] in
theorem edeg_eq_edgeDeg (F : Finset (V × V)) (v : V) : edeg F v = edgeDeg F v := rfl

set_option maxHeartbeats 1000000 in
/-- **The first application of Lemmas 2.7.3–2.7.5** (`G₀` needs degree `p` only on `V₀`, as in
Lemma 2.7.3(iii); this is what the second application in Step 6 uses). -/
theorem exists_first_systems_V0 {G G₀ : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G₀.Adj]
    {D p K m L t r : ℕ} {ε₀ ε : ℝ} {A A₀ B B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    {w₁ w₂ : V}
    (hreg : ∀ v, G.degree v = D) (hDn' : Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D)
    (hSA : D ≤ 2 * #(A₀ ∪ A)) (hSB : D ≤ 2 * #(B₀ ∪ B))
    (hΔ : ∀ v, 2 * edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ D) (hw : w₁ ≠ w₂)
    (hw₁ : ∀ v, edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) w₁)
    (hw₂ : ∀ v, v ≠ w₁ →
      edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) w₂)
    (hG₀ : G₀ ≤ G) (hG₀reg : ∀ v ∈ A₀ ∪ B₀, G₀.degree v = p)
    (hi : ∀ u v, G.Adj u v → ((u ∈ A₀ ∧ v ∈ A₀) ∨ (u ∈ B₀ ∧ v ∈ B₀)) → G₀.Adj u v)
    (hii1 : #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => G₀.Adj q.1 q.2) ≤ p)
    (hii2 : Even #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀.Adj q.1 q.2))
    (hiv1 : edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀.Adj q.1 q.2) w₁ ≤
      (D - p) / 2)
    (hiv2 : D = Fintype.card V / 2 - 1 →
      edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀.Adj q.1 q.2) w₂ ≤ (D - p) / 2)
    (hv : #(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D →
      (∀ v, 2 * edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀.Adj q.1 q.2) v ≤
        #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀.Adj q.1 q.2)) ∧
      #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀.Adj q.1 q.2) ≤ D - p)
    (hAcl : clusterUnion Acl = A) (hBcl : clusterUnion Bcl = B)
    (hS : IsExcScheme (crossGraph (G \ G₀) A B) K m ε₀ ε A₀ B₀ Acl Bcl)
    (hDL : D = p + 2 * K ^ 2 * L)
    (hK : 2 ≤ K) (hε₀ : 0 < ε₀) (hε : 0 < ε) (hε₀ε : 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε ^ 2)
    (hε1 : 10 ^ 9 * (K : ℝ) ^ 4 * ε ≤ 1) (hn : 10 ^ 6 * (K : ℝ) ^ 4 ≤ ε₀ * Fintype.card V)
    (hDn : Fintype.card V ≤ 2 * D + 2) (hD5 : 5 * D ≤ 3 * Fintype.card V)
    (hp : 10 ^ 4 * p ≤ Fintype.card V)
    (hX : (#(pairs G (A₀ ∪ A) (B₀ ∪ B)) : ℝ) ≤ ε₀ * (Fintype.card V : ℝ) ^ 2)
    (hr : √ε₀ * Fintype.card V + 100 * (ε * Fintype.card V) ≤ r)
    (htr : 10 ^ 4 * K ^ 2 * (t + r) ≤ Fintype.card V) :
    ∃ J, FirstSysSpec G G₀ D A A₀ B B₀ Acl Bcl ε₀ t w₁ w₂ J := by
  subst hAcl hBcl
  have hP := hS.partition
  have hST := partition_disjoint hP
  have hcomp := compl_side_eq hP
  set S := A₀ ∪ clusterUnion Acl with hSdef
  set T := B₀ ∪ clusterUnion Bcl with hTdef
  set Gs := crossGraph (G \ G₀) (clusterUnion Acl) (clusterUnion Bcl) with hGsdef
  have hGs : ∀ u v, Gs.Adj u v ↔ G.Adj u v ∧ ¬ (u ∈ clusterUnion Acl ∧ v ∈ clusterUnion Acl) ∧
      ¬ (u ∈ clusterUnion Bcl ∧ v ∈ clusterUnion Bcl) ∧ ¬ G₀.Adj u v := by
    intro u v
    simp only [Gs, crossGraph_adj, SimpleGraph.sdiff_adj, not_or]
    tauto
  have hPGs : pairs Gs S T = (pairs G S T).filter fun q => ¬ G₀.Adj q.1 q.2 :=
    pairs_crossGraph_sdiff G G₀ hST
  have hcrossG : ∀ v, crossDeg G S v = edeg (pairs G S T) v := by
    intro v; unfold crossDeg; rw [hcomp]; rfl
  have hcrossGs : ∀ v, crossDeg Gs S v =
      edeg ((pairs G S T).filter fun q => ¬ G₀.Adj q.1 q.2) v := by
    intro v; unfold crossDeg; rw [hcomp, hPGs]; rfl
  have hcrossle : ∀ v, crossDeg Gs S v ≤ crossDeg G S v := by
    intro v; rw [hcrossGs, hcrossG, edeg_eq_edgeDeg, edeg_eq_edgeDeg]
    exact edgeDeg_mono (filter_subset _ _) v
  have hΔ' : ∀ v, 2 * crossDeg G S v ≤ D := fun v => (hcrossG v).symm ▸ hΔ v
  have hSc : D ≤ 2 * #Sᶜ := by rw [hcomp]; exact hSB
  have hG₀A₀ : ∀ u ∈ A₀, ∀ v ∈ A₀, G.Adj u v → G₀.Adj u v :=
    fun u hu v hv h => hi u v h (Or.inl ⟨hu, hv⟩)
  have hG₀B₀ : ∀ u ∈ B₀, ∀ v ∈ B₀, G.Adj u v → G₀.Adj u v :=
    fun u hu v hv h => hi u v h (Or.inr ⟨hu, hv⟩)
  have hG₀cross : #(pairs G₀ S T) ≤ p := by rw [pairs_sub_eq_filter G G₀ hG₀]; exact hii1
  have hG₀deg : ∀ v ∈ A₀ ∪ B₀, G₀.degree v = p := hG₀reg
  have hev : Even #(pairs Gs S T) := by rw [hPGs]; exact hii2
  have hXs : (#(pairs Gs S T) : ℝ) ≤ ε₀ * (Fintype.card V : ℝ) ^ 2 := by
    refine le_trans ?_ hX
    rw [hPGs]; exact_mod_cast card_le_card (filter_subset _ _)
  obtain ⟨-, -, -, -, -, -, -, -, b9, b10, -, -⟩ := sysNum_basic hK hε₀ hε hε₀ε hε1 hn
  have hn2642 : 2642 ≤ Fintype.card V := by
    have : (2642 : ℝ) ≤ Fintype.card V := by linarith
    exact_mod_cast this
  have hcor := corollary_2_7_2 hreg hDn' hSA hSc hΔ' hn2642
  rw [hcomp] at hcor
  rcases hcor with ⟨⟨hDle, hnc⟩, -, -⟩ | ⟨-, ⟨hDle, hc, -, hcases⟩, -⟩ |
    ⟨-, -, ⟨hlt, hn4, hDeq, -, -⟩⟩
  · -- non-critical
    obtain ⟨J, htL, h1, h2, -, h4, h5⟩ := lemma_2_7_3_concrete (Gs := Gs) (m := m) (t := t)
      (r := r) hK hreg hDle hΔ' hnc hG₀ hG₀A₀ hG₀B₀ hG₀cross hG₀deg hGs hS hev hDL hε₀ hε hε₀ε
      hε1 hn hDn hD5 hp hXs hr htr
    refine ⟨J, fun i i' s hs => ⟨Or.inl ⟨(h1 i i' s (by omega)).1, (h5 i i' s hs).1,
      fun h => absurd h (not_lt.mpr hDle)⟩, (h1 i i' s (by omega)).2, h4 i i' s (by omega)⟩,
      fun i i' j j' s hs s' hs' => h2 i i' j j' s (by omega) s' (by omega),
      fun _ hc => absurd hc hnc⟩
  · -- critical
    have h271₁ : 2 * crossDeg Gs S w₁ ≤ D - p := by rw [hcrossGs]; omega
    have h271₂ : 2 * crossDeg Gs S w₂ ≤ D - p := by
      obtain ⟨-, hii, -⟩ := hc.lemma_3_1_1 hreg hDn' hSA hSc hΔ' hn2642 (highSet G S D)
        (fun w => by simp [highSet])
      rcases hii with ⟨-, -, hW1⟩ | ⟨-, hD2⟩
      · -- `|W| = 1`: `w₂ ∉ W`
        have hw₁W : w₁ ∈ highSet G S D := by
          obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < #(highSet G S D))
          simp only [highSet, mem_filter, mem_univ, true_and] at hw ⊢
          have := hw₁ w
          rw [← hcrossG, ← hcrossG] at this
          omega
        have hw₂W : w₂ ∉ highSet G S D := by
          intro h
          exact hw ((card_le_one.mp (by omega)) _ hw₁W _ h)
        simp only [highSet, mem_filter, mem_univ, true_and, not_le] at hw₂W
        have := hcrossle w₂
        omega
      · rw [hcrossGs]; have := hiv2 hD2; omega
    obtain ⟨J, htL, h1, h2, -, h4, -, h6, h7⟩ := lemma_2_7_4_concrete (Gs := Gs) (m := m)
      (t := t) (r := r) hK hreg hDn' hSA hSB hDle hΔ' hc hG₀ hG₀A₀ hG₀B₀ hG₀cross hG₀deg hGs
      hS hev hDL w₁ w₂ hw (fun v => by rw [hcrossG, hcrossG]; exact hw₁ v)
      (fun v hv => by rw [hcrossG, hcrossG]; exact hw₂ v hv) h271₁ h271₂ hε₀ hε hε₀ε hε1 hn
      hDn hp hr htr
    refine ⟨J, fun i i' s hs => ⟨Or.inl ⟨(h1 i i' s (by omega)).1, h7 i i' s (by omega),
      fun h => absurd h (not_lt.mpr hDle)⟩, (h1 i i' s (by omega)).2, h4 i i' s (by omega)⟩,
      fun i i' j j' s hs s' hs' => h2 i i' j j' s (by omega) s' (by omega),
      fun _ _ => h6⟩
  · -- `e(A', B') < D`
    have hGs' : crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀ = Gs :=
      (crossGraph_sdiff_comm G G₀ _ _).symm
    obtain ⟨hvΔ, hve⟩ := hv hlt
    obtain ⟨M, hM⟩ : ∃ M, M = K * K * L := ⟨_, rfl⟩
    have hDM : D = p + 2 * M := by rw [hDL, hM]; ring
    have hreg' : ∀ v, 2 * (G.degree v + 1) = Fintype.card V := by
      intro v; rw [hreg v]; omega
    have hN₁ : Fintype.card V = 2 * (1 + p + 2 * (K * K * L)) := by
      rw [← hM]; omega
    have hPGs' : pairs (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀) S T =
        (pairs G S T).filter fun q => ¬ G₀.Adj q.1 q.2 := by
      ext q
      simp only [pairs, mem_filter, mem_univ, true_and, crossGraph_adj, SimpleGraph.sdiff_adj]
      constructor
      · rintro ⟨h1, h2, ⟨h3, -⟩, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        refine ⟨h1, h2, ⟨h3, ?_⟩, h4⟩
        rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact disjoint_left.mp hST (mem_union_right _ h) h2
        · exact disjoint_left.mp hST h1 (mem_union_right _ h)
    have hS' : IsExcScheme (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀) K m ε₀ ε
        A₀ B₀ Acl Bcl := by
      convert hS using 1
    obtain ⟨J', htL, h1, h2, h3, h4, -⟩ := lemma_2_7_5_concrete G G₀ (N₁ := L) (t := t) (r := r)
      hK hreg' hP hG₀ (fun u v h hu hv => hi u v h (Or.inl ⟨hu, hv⟩))
      (fun u v h hu hv => hi u v h (Or.inr ⟨hu, hv⟩)) hG₀reg hN₁ hS'
      (by rw [hcomp, hPGs']; exact hii2)
      (fun v => by
        have h := hvΔ v
        unfold crossDeg
        rw [hcomp, hPGs']
        exact h)
      (by rw [hcomp, hPGs', ← hM]; omega)
      hε₀ hε hε₀ε hε1 hn hp hr htr
    let J : Fin K → Fin K → ℕ → ExcSys V := fun i i' s =>
      if h : s < L then J' i i' ⟨s, h⟩ else ⟨0, Fin.elim0, Fin.elim0, 0, Fin.elim0, 0, Fin.elim0⟩
    have hJ : ∀ i i' s (h : s < L), J i i' s = J' i i' ⟨s, h⟩ := by
      intro i i' s h; simp [J, h]
    refine ⟨J, fun i i' s hs => ?_, fun i i' j j' s hs s' hs' hne e he he' => ?_,
      fun hDle => absurd hlt (not_lt.mpr hDle)⟩
    · have hsL : s < L := by omega
      rw [hJ i i' s hsL]
      refine ⟨?_, fun q hq => by rw [crossGraph_sdiff_comm]; exact h3 i i' ⟨s, hsL⟩ q hq,
        h2 i i' ⟨s, hsL⟩ (by simp; omega)⟩
      rcases h1 i i' ⟨s, hsL⟩ with ⟨hh, hℓ, h2c⟩ | ⟨hm, hnc⟩
      · exact Or.inl ⟨hh, hℓ, fun _ => h2c⟩
      · exact Or.inr ⟨hlt, hm, hnc⟩
    · rw [hJ i i' s (by omega)] at he
      rw [hJ j j' s' (by omega)] at he'
      obtain ⟨rfl, rfl, hss⟩ := h4 _ _ _ _ _ _ e he he'
      exact hne (by rw [Fin.mk.injEq] at hss; rw [hss])

/-- **The first application of Lemmas 2.7.3–2.7.5.** -/
theorem exists_first_systems {G G₀ : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G₀.Adj]
    {D p K m L t r : ℕ} {ε₀ ε : ℝ} {A A₀ B B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    {w₁ w₂ : V}
    (hreg : ∀ v, G.degree v = D) (hDn' : Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D)
    (hSA : D ≤ 2 * #(A₀ ∪ A)) (hSB : D ≤ 2 * #(B₀ ∪ B))
    (hΔ : ∀ v, 2 * edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ D) (hw : w₁ ≠ w₂)
    (hw₁ : ∀ v, edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) w₁)
    (hw₂ : ∀ v, v ≠ w₁ →
      edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) w₂)
    (hG₀ : G₀ ≤ G) (hG₀reg : ∀ v, G₀.degree v = p)
    (hi : ∀ u v, G.Adj u v → ((u ∈ A₀ ∧ v ∈ A₀) ∨ (u ∈ B₀ ∧ v ∈ B₀)) → G₀.Adj u v)
    (hii1 : #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => G₀.Adj q.1 q.2) ≤ p)
    (hii2 : Even #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀.Adj q.1 q.2))
    (hiv1 : edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀.Adj q.1 q.2) w₁ ≤
      (D - p) / 2)
    (hiv2 : D = Fintype.card V / 2 - 1 →
      edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀.Adj q.1 q.2) w₂ ≤ (D - p) / 2)
    (hv : #(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D →
      (∀ v, 2 * edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀.Adj q.1 q.2) v ≤
        #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀.Adj q.1 q.2)) ∧
      #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀.Adj q.1 q.2) ≤ D - p)
    (hAcl : clusterUnion Acl = A) (hBcl : clusterUnion Bcl = B)
    (hS : IsExcScheme (crossGraph (G \ G₀) A B) K m ε₀ ε A₀ B₀ Acl Bcl)
    (hDL : D = p + 2 * K ^ 2 * L)
    (hK : 2 ≤ K) (hε₀ : 0 < ε₀) (hε : 0 < ε) (hε₀ε : 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε ^ 2)
    (hε1 : 10 ^ 9 * (K : ℝ) ^ 4 * ε ≤ 1) (hn : 10 ^ 6 * (K : ℝ) ^ 4 ≤ ε₀ * Fintype.card V)
    (hDn : Fintype.card V ≤ 2 * D + 2) (hD5 : 5 * D ≤ 3 * Fintype.card V)
    (hp : 10 ^ 4 * p ≤ Fintype.card V)
    (hX : (#(pairs G (A₀ ∪ A) (B₀ ∪ B)) : ℝ) ≤ ε₀ * (Fintype.card V : ℝ) ^ 2)
    (hr : √ε₀ * Fintype.card V + 100 * (ε * Fintype.card V) ≤ r)
    (htr : 10 ^ 4 * K ^ 2 * (t + r) ≤ Fintype.card V) :
    ∃ J, FirstSysSpec G G₀ D A A₀ B B₀ Acl Bcl ε₀ t w₁ w₂ J :=
  exists_first_systems_V0 hreg hDn' hSA hSB hΔ hw hw₁ hw₂ hG₀ (fun v _ => hG₀reg v) hi hii1 hii2
    hiv1 hiv2 hv hAcl hBcl hS hDL hK hε₀ hε hε₀ε hε1 hn hDn hD5 hp hX hr htr

end CKLOT
