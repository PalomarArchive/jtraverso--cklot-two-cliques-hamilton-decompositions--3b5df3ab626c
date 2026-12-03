/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.FewCross16
public import CKLOTTwoCliques.TwoCliques.P4dSysNum2

@[expose] public section

/-!
# Lemma 2.7.5 with concrete parameters

`lemma_2_7_5_concrete`: `lemma_2_7_5` with `r` non-localized systems per pair of clusters, under
the simple parameter hypotheses of `lemma_2_7_3_concrete` (`sys275_num`). The first `N₁ - r ≥ t`
systems of every pair are localized.
-/

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 2.7.5, concrete parameters.** -/
theorem lemma_2_7_5_concrete (G G₀ : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G₀.Adj]
    {K m N₁ p t r : ℕ} {ε₀ ε : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V} (hK : 2 ≤ K)
    (hreg : ∀ v, 2 * (G.degree v + 1) = Fintype.card V)
    (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl)
    (hG₀ : G₀ ≤ G) (hG₀A₀ : ∀ u v, G.Adj u v → u ∈ A₀ → v ∈ A₀ → G₀.Adj u v)
    (hG₀B₀ : ∀ u v, G.Adj u v → u ∈ B₀ → v ∈ B₀ → G₀.Adj u v)
    (hφ : ∀ v ∈ A₀ ∪ B₀, G₀.degree v = p)
    (hN₁ : Fintype.card V = 2 * (1 + p + 2 * (K * K * N₁)))
    (hS : IsExcScheme (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀) K m ε₀ ε A₀ B₀
      Acl Bcl)
    (heven : Even #(pairs (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀)
      (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)ᶜ))
    (hΔ : ∀ v, 2 * crossDeg (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀)
      (A₀ ∪ clusterUnion Acl) v ≤ #(pairs (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀)
        (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)ᶜ))
    (he : #(pairs (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀)
      (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)ᶜ) ≤ 2 * (K * K * N₁))
    (hε₀ : 0 < ε₀) (hε : 0 < ε) (hε₀ε : 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε ^ 2)
    (hε1 : 10 ^ 9 * (K : ℝ) ^ 4 * ε ≤ 1) (hn : 10 ^ 6 * (K : ℝ) ^ 4 ≤ ε₀ * Fintype.card V)
    (hp : 10 ^ 4 * p ≤ Fintype.card V)
    (hr : √ε₀ * Fintype.card V + 100 * (ε * Fintype.card V) ≤ r)
    (htr : 10 ^ 4 * K ^ 2 * (t + r) ≤ Fintype.card V) :
    ∃ J : Fin K → Fin K → Fin N₁ → ExcSys V, t ≤ N₁ - r ∧
      (∀ i i' s, (IsHES (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ ε₀ (Fintype.card V)
          (J i i' s) ∧ (J i i' s).ℓ = 1 ∧
          (J i i' s).HasTwoCross (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) ∨
        (IsMES (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ (J i i' s) ∧
          (J i i' s).HasNoCross (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl))) ∧
      (∀ i i' (s : Fin N₁), (s : ℕ) < N₁ - r → (J i i' s).IsLocalized A₀ B₀ (Acl i) (Bcl i')) ∧
      (∀ i i' s, ∀ q ∈ (J i i' s).paths,
        Link (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀).Adj q.src q.inner q.tgt) ∧
      (∀ i i' s j j' t, ∀ e ∈ (J i i' s).edges, e ∈ (J j j' t).edges →
        i = j ∧ i' = j' ∧ s = t) ∧
      (∀ u v, (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀).Adj u v →
        ∃ i i' s, s(u, v) ∈ (J i i' s).edges) := by
  obtain ⟨hrN, htN, hsq, hpool, hroom, hεn, hε₀ε', hL⟩ :=
    sys275_num hK hε₀ hε hε₀ε hε1 hn hN₁ hp hr htr
  obtain ⟨J, h1, h2, h3, h4, h5⟩ := lemma_2_7_5 G G₀ (L := r) (by omega) hreg hP hG₀ hG₀A₀
    hG₀B₀ hφ hN₁ hS heven hΔ he hrN hsq hpool hroom hεn hε₀ε hε₀ε' hε₀.le hL
  exact ⟨J, htN, h1, h2, h3, h4, h5⟩

end CKLOT
