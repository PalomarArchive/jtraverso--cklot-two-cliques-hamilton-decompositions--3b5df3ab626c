/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.NonCritical273
public import CKLOTTwoCliques.TwoCliques.P4dSysNum
public import CKLOTTwoCliques.TwoCliques.FewCross6

@[expose] public section

/-!
# Lemma 2.7.3 with concrete internal parameters

`lemma_2_7_3_concrete`: `lemma_2_7_3` under the simple parameter hypotheses `2 ≤ K`,
`8K⁴ε₀ ≤ ε²`, `10⁹K⁴ε ≤ 1`, `10⁶K⁴ ≤ ε₀n`, `n ≤ 2D + 2`, `5D ≤ 3n`, `10⁴p ≤ n`,
`e_{G*}(A', B') ≤ ε₀n²`, `√ε₀ n + 100εn ≤ r`, `10⁴K²(t + r) ≤ n`; the internal parameters
(`δ, θ, Δ₀, η, c₀, c₂, S_max`) are chosen by `sys273_num`, and `L₁ = L - r`.
-/

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 2.7.3, concrete parameters.** -/
theorem lemma_2_7_3_concrete {G G₀ Gs : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G₀.Adj] [DecidableRel Gs.Adj]
    {K m D p L t r : ℕ} {ε₀ ε : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    (hK : 2 ≤ K) (hreg : ∀ v, G.degree v = D)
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
    (hε₀ : 0 < ε₀) (hε : 0 < ε) (hε₀ε : 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε ^ 2)
    (hε1 : 10 ^ 9 * (K : ℝ) ^ 4 * ε ≤ 1) (hn : 10 ^ 6 * (K : ℝ) ^ 4 ≤ ε₀ * Fintype.card V)
    (hDn : Fintype.card V ≤ 2 * D + 2) (hD5 : 5 * D ≤ 3 * Fintype.card V)
    (hp : 10 ^ 4 * p ≤ Fintype.card V)
    (hX : (#(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) : ℝ) ≤
      ε₀ * (Fintype.card V : ℝ) ^ 2)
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
      (∀ i i', ∀ s < t, (J i i' s).ℓ = 1 ∧
        (J i i' s).HasTwoCross (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) := by
  have hV0 : ((#(A₀ ∪ B₀) : ℕ) : ℝ) ≤ ε₀ * Fintype.card V := hS.partition.card_exc
  obtain ⟨δ, θ, Δ₀, η, c₀, c₂, Smax, hεn, hε4, hδ, hLn, hΔ₀, hθ4, hSmax1, hSmax2, hθD, hD8, hη,
    hε₀64, hc₀, hθ, hc₀θ, hcap, hcount, hsize, hL, htr', hδr, hr', hc₂, hm⟩ :=
    sys273_num (V0 := #(A₀ ∪ B₀)) hK hε₀ hε hε₀ε hε1 hn hDn hD5 hp hDL hV0 hX hr htr
  obtain ⟨J, h1, h2, h3, h4, h5, h6⟩ := lemma_2_7_3 (θ := θ) (Δ₀ := Δ₀) (δ := δ) (η := η) (c₀ := c₀) (c₂ := c₂) (Smax := Smax)
    (by omega) hreg hDle hΔ hnc hG₀ hG₀A₀ hG₀B₀ hG₀cross hG₀deg hGs hS hev hDL hεn hε₀ε hε4 hδ
    hLn hΔ₀ hθ4 hSmax1 hSmax2 hθD hD8 hη hε₀.le hε₀64 hc₀ hθ hc₀θ hcap hcount hsize hL htr' hδr
    hr' hc₂ hm
  exact ⟨J, by omega, h1, h2, h3, h4, fun i i' s hs => ⟨h5 i i' s hs, h6 i i' s hs⟩⟩

end CKLOT
