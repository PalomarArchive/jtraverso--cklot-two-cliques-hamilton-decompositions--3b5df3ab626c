/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Critical274Main
public import CKLOTTwoCliques.TwoCliques.P4dSysNum2

@[expose] public section

/-!
# Lemma 2.7.4 with concrete internal parameters

`lemma_2_7_4_concrete`: `lemma_2_7_4` under the simple parameter hypotheses of
`lemma_2_7_3_concrete` (`2 ≤ K`, `8K⁴ε₀ ≤ ε²`, `10⁹K⁴ε ≤ 1`, `10⁶K⁴ ≤ ε₀n`, `n ≤ 2D + 2`,
`10⁴p ≤ n`, `√ε₀ n + 100εn ≤ r`, `10⁴K²(t + r) ≤ n`); internal parameters by `sys274_num`,
`L₁ = L - r`.
-/

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 2.7.4, concrete parameters.** -/
theorem lemma_2_7_4_concrete {G G₀ Gs : SimpleGraph V} [DecidableRel G.Adj]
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
      (∀ i i', ∀ s < t, (J i i' s).ℓ = 1) ∧
      (∀ i i', ∀ s < t, ∀ w, (w = w₁ ∨ w = w₂) →
        11 * D ≤ 40 * crossDeg G (A₀ ∪ clusterUnion Acl) w →
        edgeDeg ((pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)).filter
          fun q => s(q.1, q.2) ∈ (J i i' s).edges) w = 1) ∧
      (∀ i i', ∀ s < L, (J i i' s).ℓ = 1) := by
  have hV0 : ((#(A₀ ∪ B₀) : ℕ) : ℝ) ≤ ε₀ * Fintype.card V := hS.partition.card_exc
  obtain ⟨ζ₀, δ₁, ζu, η, c₀, c₂, hn2642, hεn, hε₀64, hsq, hc₀, hζ₀, hδ₁, hζu, hη, hL, htr', hδr,
    hr', hc₂, hm, hV₀tr, h2tr, hslack⟩ :=
    sys274_num (V0 := #(A₀ ∪ B₀)) hK hε₀ hε hε₀ε hε1 hn hDn hp hDL hV0 hr htr
  obtain ⟨J, h1, h2, h3, h4, h5, h6, h7, -⟩ := lemma_2_7_4 (δ₁ := δ₁) (η := η) (ζ₀ := ζ₀)
    (ζu := ζu) (c₀ := c₀) (c₂ := c₂) (L₁ := L - r) (by omega) hreg hn2642 hDn' hSA hSB hDle
    hΔ hc hG₀ hG₀A₀ hG₀B₀ hG₀cross hG₀deg hGs hS hev hDL w₁ w₂ hw₁₂ hw₁max hw₂max h271₁ h271₂
    hεn hε₀ε hε₀.le hε₀64 hsq hc₀ hζ₀ hδ₁ hζu hη hL htr' hδr hr' hc₂ hm hV₀tr h2tr hslack
  exact ⟨J, by omega, h1, h2, h3, h4, h5, h6, h7⟩

end CKLOT
