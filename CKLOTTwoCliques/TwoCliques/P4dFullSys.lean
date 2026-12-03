/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dFirstSys

@[expose] public section

/-!
# Theorem 1.3.3, Steps 3 and 6: the full output of Lemmas 2.7.3–2.7.5

`exists_first_systems_V0` keeps only the `t` systems per pair used for `G^rob`. Step 6 (the second
application) needs the whole decomposition of `G* = G - G[A] - G[B] - G₀` into `K² L` systems
(the `K² r` non-localized ones go to Lemma 2.6.2, the localized ones to Lemma 2.5.4), and the
check of the hypotheses of the second application needs `e_J(A', B') = 2` for the systems of
`G^rob` (memoir (2.10.8) (2), Lemma 2.7.3 (b) "moreover" part) and, in the case `e(A', B') < D`,
the whole first decomposition (memoir (5) after (2.10.8)).

* `FullSysSpec`: all `K² L` systems: Hamilton (`e_J(A', B') = 2` when `e < D`; `ℓ = 1` and
  `e_J(A', B') = 2` for `s < t`) or (only if `e < D`) matching without `A'B'`-edges; paths in
  `G*`; the first `L - r` of each pair localized; pairwise edge-disjoint; covering `G*`; (b2).
* `Lemma273B1`: `lemma_2_7_3_concrete` with the memoir's (b) "moreover" part
  `e_J(A', B') = 2` for `s < t` (gap G12, closed): `lemma_2_7_3_b1 : Lemma273B1` is
  `lemma_2_7_3_concrete` (the candidates `F j`, `j < t`, come from classes of exactly two
  `A'B'`-pairs in `exists_slice_candidates`, and the cross edges of the Lemma 3.2.4 systems are
  exactly the pairs of the candidate, as in `lemma_2_7_4_core`'s (b1)).
* `p4d_lemma_2_7_4_b1`: `lemma_2_7_4_concrete` keeping (b1).
* `exists_full_systems`: Corollary 2.7.2 + the three lemmas, full output; the conditions (2.7.1)
  on `w₁, w₂` are only needed in the critical case (`hiv1`, `hiv2` are conditional).
* `FullSysSpec.toFirst`: back to `FirstSysSpec` (for `exists_label_systems`, `exists_grob`).
-/

namespace CKLOT

open Finset OverfullWork.PrunedCore

universe u

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The full output of Lemmas 2.7.3–2.7.5 (see the module docstring). -/
def FullSysSpec (G G₀ : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G₀.Adj] (D : ℕ)
    (A A₀ B B₀ : Finset V) {K : ℕ} (Acl Bcl : Fin K → Finset V) (ε₀ : ℝ) (L r t : ℕ)
    (w₁ w₂ : V) (J : Fin K → Fin K → ℕ → ExcSys V) : Prop :=
  t ≤ L - r ∧
  (∀ i i', ∀ s < L,
    ((IsHES A A₀ B B₀ ε₀ (Fintype.card V) (J i i' s) ∧
        (s < t → (J i i' s).ℓ = 1 ∧ (J i i' s).HasTwoCross (A₀ ∪ A) (B₀ ∪ B)) ∧
        (#(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D → (J i i' s).HasTwoCross (A₀ ∪ A) (B₀ ∪ B))) ∨
      (#(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D ∧ IsMES A A₀ B B₀ (J i i' s) ∧
        (J i i' s).HasNoCross (A₀ ∪ A) (B₀ ∪ B))) ∧
    (∀ q ∈ (J i i' s).paths, Link (crossGraph (G \ G₀) A B).Adj q.src q.inner q.tgt)) ∧
  (∀ i i', ∀ s < L - r, (J i i' s).IsLocalized A₀ B₀ (Acl i) (Bcl i')) ∧
  (∀ i i' j j', ∀ s < L, ∀ s' < L, (i, i', s) ≠ (j, j', s') →
    ∀ e ∈ (J i i' s).edges, e ∉ (J j j' s').edges) ∧
  (∀ u v, (crossGraph (G \ G₀) A B).Adj u v → ∃ i i', ∃ s < L, s(u, v) ∈ (J i i' s).edges) ∧
  (D ≤ #(pairs G (A₀ ∪ A) (B₀ ∪ B)) → IsCritical G (A₀ ∪ A) D →
    ∀ i i', ∀ s < t, ∀ w, (w = w₁ ∨ w = w₂) → 11 * D ≤ 40 * crossDeg G (A₀ ∪ A) w →
      edgeDeg ((pairs (crossGraph (G \ G₀) A B) (A₀ ∪ A) (B₀ ∪ B)).filter
        fun q => s(q.1, q.2) ∈ (J i i' s).edges) w = 1)

/-- `lemma_2_7_3_concrete` with the "moreover" part of the memoir's Lemma 2.7.3 (b):
the systems `s < t` have exactly two `A'B'`-edges (gap G12, see the module docstring). -/
def Lemma273B1 : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {G G₀ Gs : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G₀.Adj] [DecidableRel Gs.Adj]
    {K m D p L t r : ℕ} {ε₀ ε : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V},
    2 ≤ K → (∀ v, G.degree v = D) →
    D ≤ #(pairs G (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) →
    (∀ v, 2 * crossDeg G (A₀ ∪ clusterUnion Acl) v ≤ D) →
    ¬ IsCritical G (A₀ ∪ clusterUnion Acl) D →
    G₀ ≤ G → (∀ u ∈ A₀, ∀ v ∈ A₀, G.Adj u v → G₀.Adj u v) →
    (∀ u ∈ B₀, ∀ v ∈ B₀, G.Adj u v → G₀.Adj u v) →
    #(pairs G₀ (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) ≤ p →
    (∀ v ∈ A₀ ∪ B₀, G₀.degree v = p) →
    (∀ u v, Gs.Adj u v ↔ G.Adj u v ∧ ¬ (u ∈ clusterUnion Acl ∧ v ∈ clusterUnion Acl) ∧
      ¬ (u ∈ clusterUnion Bcl ∧ v ∈ clusterUnion Bcl) ∧ ¬ G₀.Adj u v) →
    IsExcScheme Gs K m ε₀ ε A₀ B₀ Acl Bcl →
    Even #(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) →
    D = p + 2 * K ^ 2 * L →
    0 < ε₀ → 0 < ε → 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε ^ 2 →
    10 ^ 9 * (K : ℝ) ^ 4 * ε ≤ 1 → 10 ^ 6 * (K : ℝ) ^ 4 ≤ ε₀ * Fintype.card V →
    Fintype.card V ≤ 2 * D + 2 → 5 * D ≤ 3 * Fintype.card V →
    10 ^ 4 * p ≤ Fintype.card V →
    (#(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) : ℝ) ≤
      ε₀ * (Fintype.card V : ℝ) ^ 2 →
    √ε₀ * Fintype.card V + 100 * (ε * Fintype.card V) ≤ r →
    10 ^ 4 * K ^ 2 * (t + r) ≤ Fintype.card V →
    ∃ J : Fin K → Fin K → ℕ → ExcSys V, t ≤ L - r ∧
      (∀ i i', ∀ s < L, IsHES (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ ε₀
          (Fintype.card V) (J i i' s) ∧
        ∀ q ∈ (J i i' s).paths, Link Gs.Adj q.src q.inner q.tgt) ∧
      (∀ i i' j j', ∀ s < L, ∀ s' < L, (i, i', s) ≠ (j, j', s') →
        ∀ e ∈ (J i i' s).edges, e ∉ (J j j' s').edges) ∧
      (∀ u v, Gs.Adj u v → ∃ i i', ∃ s < L, s(u, v) ∈ (J i i' s).edges) ∧
      (∀ i i', ∀ s < L - r, (J i i' s).IsLocalized A₀ B₀ (Acl i) (Bcl i')) ∧
      (∀ i i', ∀ s < t, (J i i' s).ℓ = 1 ∧
        (J i i' s).HasTwoCross (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl))

/-- Gap G12 closed: `lemma_2_7_3_concrete` proves `Lemma273B1`. -/
theorem lemma_2_7_3_b1 : Lemma273B1.{u} :=
  fun hK hreg hDle hΔ hnc hG₀ hG₀A₀ hG₀B₀ hG₀cross hG₀deg hGs hS hev hDL hε₀ hε hε₀ε hε1 hn
    hDn hD5 hp hX hr htr =>
  lemma_2_7_3_concrete hK hreg hDle hΔ hnc hG₀ hG₀A₀ hG₀B₀ hG₀cross hG₀deg hGs hS hev hDL hε₀ hε
    hε₀ε hε1 hn hDn hD5 hp hX hr htr

/-- **Lemma 2.7.4, concrete parameters, keeping (b1).** -/
theorem p4d_lemma_2_7_4_b1 {G G₀ Gs : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G₀.Adj] [DecidableRel Gs.Adj]
    {K m D p L t r : ℕ} {ε₀ ε : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    (hK : 2 ≤ K) (hreg : ∀ v, G.degree v = D)
    (hDn' : Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D)
    (hSA : D ≤ 2 * #(A₀ ∪ clusterUnion Acl)) (hSB : D ≤ 2 * #(B₀ ∪ clusterUnion Bcl))
    (hDle : D ≤ #(pairs G (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)))
    (hΔ : ∀ v, 2 * crossDeg G (A₀ ∪ clusterUnion Acl) v ≤ D)
    (hc : IsCritical G (A₀ ∪ clusterUnion Acl) D)
    (hG₀ : G₀ ≤ G) (hG₀A₀ : ∀ u ∈ A₀, ∀ v ∈ A₀, G.Adj u v → G₀.Adj u v)
    (hG₀B₀ : ∀ u ∈ B₀, ∀ v ∈ B₀, G.Adj u v → G₀.Adj u v)
    (hG₀cross : #(pairs G₀ (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) ≤ p)
    (hG₀deg : ∀ v ∈ A₀ ∪ B₀, G₀.degree v = p)
    (hGs : ∀ u v, Gs.Adj u v ↔ G.Adj u v ∧ ¬ (u ∈ clusterUnion Acl ∧ v ∈ clusterUnion Acl) ∧
      ¬ (u ∈ clusterUnion Bcl ∧ v ∈ clusterUnion Bcl) ∧ ¬ G₀.Adj u v)
    (hS : IsExcScheme Gs K m ε₀ ε A₀ B₀ Acl Bcl)
    (hev : Even #(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)))
    (hDL : D = p + 2 * K ^ 2 * L)
    (w₁ w₂ : V) (hw₁₂ : w₁ ≠ w₂)
    (hw₁max : ∀ v, crossDeg G (A₀ ∪ clusterUnion Acl) v ≤ crossDeg G (A₀ ∪ clusterUnion Acl) w₁)
    (hw₂max : ∀ v, v ≠ w₁ →
      crossDeg G (A₀ ∪ clusterUnion Acl) v ≤ crossDeg G (A₀ ∪ clusterUnion Acl) w₂)
    (h271₁ : 2 * crossDeg Gs (A₀ ∪ clusterUnion Acl) w₁ ≤ D - p)
    (h271₂ : 2 * crossDeg Gs (A₀ ∪ clusterUnion Acl) w₂ ≤ D - p)
    (hε₀ : 0 < ε₀) (hε : 0 < ε) (hε₀ε : 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε ^ 2)
    (hε1 : 10 ^ 9 * (K : ℝ) ^ 4 * ε ≤ 1) (hn : 10 ^ 6 * (K : ℝ) ^ 4 ≤ ε₀ * Fintype.card V)
    (hDn : Fintype.card V ≤ 2 * D + 2) (hp : 10 ^ 4 * p ≤ Fintype.card V)
    (hr : √ε₀ * Fintype.card V + 100 * (ε * Fintype.card V) ≤ r)
    (htr : 10 ^ 4 * K ^ 2 * (t + r) ≤ Fintype.card V) :
    ∃ J : Fin K → Fin K → ℕ → ExcSys V, t ≤ L - r ∧
      (∀ i i', ∀ s < L, IsHES (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ ε₀
          (Fintype.card V) (J i i' s) ∧
        ∀ q ∈ (J i i' s).paths, Link Gs.Adj q.src q.inner q.tgt) ∧
      (∀ i i' j j', ∀ s < L, ∀ s' < L, (i, i', s) ≠ (j, j', s') →
        ∀ e ∈ (J i i' s).edges, e ∉ (J j j' s').edges) ∧
      (∀ u v, Gs.Adj u v → ∃ i i', ∃ s < L, s(u, v) ∈ (J i i' s).edges) ∧
      (∀ i i', ∀ s < L - r, (J i i' s).IsLocalized A₀ B₀ (Acl i) (Bcl i')) ∧
      (∀ i i', ∀ s < t, ∀ w, (w = w₁ ∨ w = w₂) →
        11 * D ≤ 40 * crossDeg G (A₀ ∪ clusterUnion Acl) w →
        edgeDeg ((pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)).filter
          fun q => s(q.1, q.2) ∈ (J i i' s).edges) w = 1) ∧
      (∀ i i', ∀ s < L, (J i i' s).ℓ = 1) ∧
      (∀ i i', ∀ s < t,
        (J i i' s).HasTwoCross (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) := by
  have hV0 : ((#(A₀ ∪ B₀) : ℕ) : ℝ) ≤ ε₀ * Fintype.card V := hS.partition.card_exc
  obtain ⟨ζ₀, δ₁, ζu, η, c₀, c₂, hn2642, hεn, hε₀64, hsq, hc₀, hζ₀, hδ₁, hζu, hη, hL, htr', hδr,
    hr', hc₂, hm, hV₀tr, h2tr, hslack⟩ :=
    sys274_num (V0 := #(A₀ ∪ B₀)) hK hε₀ hε hε₀ε hε1 hn hDn hp hDL hV0 hr htr
  obtain ⟨J, h1, h2, h3, h4, -, h6, h7, h8⟩ := lemma_2_7_4 (δ₁ := δ₁) (η := η) (ζ₀ := ζ₀)
    (ζu := ζu) (c₀ := c₀) (c₂ := c₂) (L₁ := L - r) (by omega) hreg hn2642 hDn' hSA hSB hDle
    hΔ hc hG₀ hG₀A₀ hG₀B₀ hG₀cross hG₀deg hGs hS hev hDL w₁ w₂ hw₁₂ hw₁max hw₂max h271₁ h271₂
    hεn hε₀ε hε₀.le hε₀64 hsq hc₀ hζ₀ hδ₁ hζu hη hL htr' hδr hr' hc₂ hm hV₀tr h2tr hslack
  exact ⟨J, by omega, h1, h2, h3, h4, h6, h7, h8⟩

set_option maxHeartbeats 1000000 in
/-- **Lemmas 2.7.3–2.7.5, full output** (first and second application; `G₀` needs degree `p`
only on `V₀`, and (2.7.1) only in the critical case). -/
theorem exists_full_systems (hB1 : Lemma273B1.{u}) {V : Type u} [Fintype V] [DecidableEq V]
    {G G₀ : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G₀.Adj]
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
    (hiv1 : D ≤ #(pairs G (A₀ ∪ A) (B₀ ∪ B)) → IsCritical G (A₀ ∪ A) D →
      edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀.Adj q.1 q.2) w₁ ≤ (D - p) / 2)
    (hiv2 : D ≤ #(pairs G (A₀ ∪ A) (B₀ ∪ B)) → IsCritical G (A₀ ∪ A) D →
      D = Fintype.card V / 2 - 1 →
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
    ∃ J, FullSysSpec G G₀ D A A₀ B B₀ Acl Bcl ε₀ L r t w₁ w₂ J := by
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
    obtain ⟨J, htL, h1, h2, h3, h4, h5⟩ := hB1 (Gs := Gs) (m := m) (t := t) (r := r) hK hreg
      hDle hΔ' hnc hG₀ hG₀A₀ hG₀B₀ hG₀cross hG₀reg hGs hS hev hDL hε₀ hε hε₀ε hε1 hn hDn hD5
      hp hXs hr htr
    refine ⟨J, htL, fun i i' s hs => ⟨Or.inl ⟨(h1 i i' s hs).1, fun hst => h5 i i' s hst,
      fun h => absurd h (not_lt.mpr hDle)⟩, (h1 i i' s hs).2⟩, h4, h2, h3,
      fun _ hc => absurd hc hnc⟩
  · -- critical
    have h271₁ : 2 * crossDeg Gs S w₁ ≤ D - p := by
      rw [hcrossGs]; have := hiv1 hDle hc; omega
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
      · rw [hcrossGs]; have := hiv2 hDle hc hD2; omega
    obtain ⟨J, htL, h1, h2, h3, h4, h6, h7, h8⟩ := p4d_lemma_2_7_4_b1 (Gs := Gs) (m := m)
      (t := t) (r := r) hK hreg hDn' hSA hSB hDle hΔ' hc hG₀ hG₀A₀ hG₀B₀ hG₀cross hG₀reg hGs
      hS hev hDL w₁ w₂ hw (fun v => by rw [hcrossG, hcrossG]; exact hw₁ v)
      (fun v hv => by rw [hcrossG, hcrossG]; exact hw₂ v hv) h271₁ h271₂ hε₀ hε hε₀ε hε1 hn
      hDn hp hr htr
    refine ⟨J, htL, fun i i' s hs => ⟨Or.inl ⟨(h1 i i' s hs).1,
      fun hst => ⟨h7 i i' s hs, h8 i i' s hst⟩, fun h => absurd h (not_lt.mpr hDle)⟩,
      (h1 i i' s hs).2⟩, h4, h2, h3, fun _ _ => h6⟩
  · -- `e(A', B') < D`
    obtain ⟨hvΔ, hve⟩ := hv hlt
    obtain ⟨M, hM⟩ : ∃ M, M = K * K * L := ⟨_, rfl⟩
    have hreg' : ∀ v, 2 * (G.degree v + 1) = Fintype.card V := by
      intro v; rw [hreg v]; omega
    have hN₁ : Fintype.card V = 2 * (1 + p + 2 * (K * K * L)) := by
      have : D = p + 2 * M := by rw [hDL, hM]; ring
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
    have hGs' : crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀ = Gs :=
      (crossGraph_sdiff_comm G G₀ _ _).symm
    have hS' : IsExcScheme (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀) K m ε₀ ε
        A₀ B₀ Acl Bcl := by
      convert hS using 1
    obtain ⟨J', htL, h1, h2, h3, h4, h5⟩ := lemma_2_7_5_concrete G G₀ (N₁ := L) (t := t)
      (r := r) hK hreg' hP hG₀ (fun u v h hu hv => hi u v h (Or.inl ⟨hu, hv⟩))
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
    refine ⟨J, htL, fun i i' s hs => ?_, fun i i' s hs => ?_,
      fun i i' j j' s hs s' hs' hne e he he' => ?_, fun u v huv => ?_,
      fun hDle => absurd hlt (not_lt.mpr hDle)⟩
    · rw [hJ i i' s hs]
      refine ⟨?_, fun q hq => by rw [crossGraph_sdiff_comm]; exact h3 i i' ⟨s, hs⟩ q hq⟩
      rcases h1 i i' ⟨s, hs⟩ with ⟨hh, hℓ, h2c⟩ | ⟨hm, hnc⟩
      · exact Or.inl ⟨hh, fun _ => ⟨hℓ, h2c⟩, fun _ => h2c⟩
      · exact Or.inr ⟨hlt, hm, hnc⟩
    · have hsL : s < L := by omega
      rw [hJ i i' s hsL]
      exact h2 i i' ⟨s, hsL⟩ (by simp; omega)
    · rw [hJ i i' s hs] at he
      rw [hJ j j' s' hs'] at he'
      obtain ⟨rfl, rfl, hss⟩ := h4 _ _ _ _ _ _ e he he'
      exact hne (by rw [Fin.mk.injEq] at hss; rw [hss])
    · rw [crossGraph_sdiff_comm] at huv
      obtain ⟨i, i', s, hs⟩ := h5 u v huv
      exact ⟨i, i', s, s.isLt, by rw [hJ i i' s s.isLt]; exact hs⟩

/-- The full output contains the output used for `G^rob`. -/
theorem FullSysSpec.toFirst {G G₀ : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G₀.Adj]
    {D : ℕ} {A A₀ B B₀ : Finset V} {K : ℕ} {Acl Bcl : Fin K → Finset V} {ε₀ : ℝ} {L r t : ℕ}
    {w₁ w₂ : V} {J : Fin K → Fin K → ℕ → ExcSys V}
    (h : FullSysSpec G G₀ D A A₀ B B₀ Acl Bcl ε₀ L r t w₁ w₂ J) :
    FirstSysSpec G G₀ D A A₀ B B₀ Acl Bcl ε₀ t w₁ w₂ J := by
  obtain ⟨htL, h1, h2, h3, -, h5⟩ := h
  refine ⟨fun i i' s hs => ⟨?_, (h1 i i' s (by omega)).2, h2 i i' s (by omega)⟩,
    fun i i' j j' s hs s' hs' => h3 i i' j j' s (by omega) s' (by omega), h5⟩
  rcases (h1 i i' s (by omega)).1 with ⟨hh, hb, hlt⟩ | hm
  · exact Or.inl ⟨hh, (hb hs).1, hlt⟩
  · exact Or.inr hm

end CKLOT
