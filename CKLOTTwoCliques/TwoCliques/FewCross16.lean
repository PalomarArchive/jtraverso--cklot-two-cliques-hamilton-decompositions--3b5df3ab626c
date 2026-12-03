/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.FewCross15

/-!
# Lemma 2.7.5 (CKLOT)

Notation as in `FewCross8`: `A = A₁ ∪ ⋯ ∪ A_K`, `B = B₁ ∪ ⋯ ∪ B_K`, `A' = A₀ ∪ A`,
`G* = G - G[A] - G[B] - G₀`, `e = e_{G*}(A', B')`, `n/2 - 1 - φn = 2K²N₁` (`Φ = φn`),
`L = λn/K²` (the pool of every `(i, i')`). If `e ≤ 2K²L` all `A'B'`-edges go to the pool
(`lemma_2_7_5_small`); otherwise the plan comes from the slices (`fc_large_plan`).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 2.7.5 (CKLOT).** Let `G` be `(n/2 - 1)`-regular (i), `P` a `(K, m, ε₀)`-partition
(ii), `G₀ ⊆ G` with `G[A₀] + G[B₀] ⊆ G₀` and `d_{G₀}(v) = Φ = φn` on `V₀` (iii),
`n/2 - 1 - φn = 2K²N₁`, `G* = G - G[A] - G[B] - G₀` a `(K, m, ε₀, ε)`-exceptional scheme with
`e_{G*}(A', B')` even (iv) and `Δ(G*[A', B']) ≤ e_{G*}(A', B')/2 ≤ K²N₁` (v). Under the explicit
parameter conditions below (`L = λn/K²` with `ε₀ ≤ ε ≪ λ, 1/K`), `G*` decomposes into `K²N₁`
edge-disjoint exceptional systems `J i i' s`, each a Hamilton exceptional system with `ℓ = 1`
(exactly two `A'B'`-edges) or a matching exceptional system, and `J i i' s` is
`(i, i')`-localized whenever `s < N₁ - L` (so `N₁ - L = (n/2 - 1 - (φ + 2λ)n)/(2K²)` localized
systems for every `(i, i')`). -/
theorem lemma_2_7_5 (G G₀ : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G₀.Adj]
    {K m N₁ L Φ : ℕ} {ε₀ ε : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V} (hK : 0 < K)
    (hreg : ∀ v, 2 * (G.degree v + 1) = Fintype.card V)
    (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl)
    (hG₀ : G₀ ≤ G) (hG₀A₀ : ∀ u v, G.Adj u v → u ∈ A₀ → v ∈ A₀ → G₀.Adj u v)
    (hG₀B₀ : ∀ u v, G.Adj u v → u ∈ B₀ → v ∈ B₀ → G₀.Adj u v)
    (hφ : ∀ v ∈ A₀ ∪ B₀, G₀.degree v = Φ)
    (hN₁ : Fintype.card V = 2 * (1 + Φ + 2 * (K * K * N₁)))
    (hS : IsExcScheme (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀) K m ε₀ ε A₀ B₀
      Acl Bcl)
    (heven : Even #(pairs (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀)
      (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)ᶜ))
    (hΔ : ∀ v, 2 * crossDeg (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀)
      (A₀ ∪ clusterUnion Acl) v ≤ #(pairs (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀)
        (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)ᶜ))
    (he : #(pairs (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀)
      (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)ᶜ) ≤ 2 * (K * K * N₁))
    (hLN : L ≤ N₁) (hsq : (2 : ℝ) ≤ √ε₀ * Fintype.card V)
    (hpool : 4 + 6 * ε₀ * Fintype.card V ≤ (K * K * L : ℝ))
    (hroom : (K : ℝ) * (4 + 2 * ε₀ * Fintype.card V) + ε * Fintype.card V ≤ K * K * L)
    (hεn : 4 * (K : ℝ) ^ 2 ≤ ε * Fintype.card V) (hε₀ : 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε ^ 2)
    (hε₀ε : ε₀ ≤ ε) (hε₀0 : 0 ≤ ε₀)
    (hL : 90 * (ε * Fintype.card V) + 4 * (ε₀ * Fintype.card V) + 70 ≤ L) :
    ∃ J : Fin K → Fin K → Fin N₁ → ExcSys V,
      (∀ i i' s, (IsHES (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ ε₀ (Fintype.card V)
          (J i i' s) ∧ (J i i' s).ℓ = 1 ∧
          (J i i' s).HasTwoCross (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) ∨
        (IsMES (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ (J i i' s) ∧
          (J i i' s).HasNoCross (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl))) ∧
      (∀ i i' (s : Fin N₁), (s : ℕ) < N₁ - L → (J i i' s).IsLocalized A₀ B₀ (Acl i) (Bcl i')) ∧
      (∀ i i' s, ∀ q ∈ (J i i' s).paths,
        Link (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀).Adj q.src q.inner q.tgt) ∧
      (∀ i i' s j j' t, ∀ e ∈ (J i i' s).edges, e ∈ (J j j' t).edges →
        i = j ∧ i' = j' ∧ s = t) ∧
      (∀ u v, (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀).Adj u v →
        ∃ i i' s, s(u, v) ∈ (J i i' s).edges) := by
  classical
  by_cases hsmall : #(pairs (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀)
      (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)ᶜ) ≤ 2 * (K * K * L)
  · exact lemma_2_7_5_small G G₀ hK hreg hP hG₀ hG₀A₀ hG₀B₀ hφ hN₁ hS heven hΔ hsmall hLN hsq
      hpool hroom
  push Not at hsmall
  set n := Fintype.card V with hn
  set A := clusterUnion Acl with hAdef
  set B := clusterUnion Bcl with hBdef
  set Gs := crossGraph G A B \ G₀ with hGs
  obtain ⟨hAA₀, hAB, hAB₀, hA₀B, hA₀B₀, hBB₀, -, -, -⟩ := fcPartition hP
  have hnoA₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ A₀ ∧ v ∈ A₀) := fun u v h h' =>
    ((SimpleGraph.sdiff_adj _ _ _ _).mp h).2 (hG₀A₀ u v
      ((SimpleGraph.sdiff_adj _ _ _ _).mp h).1.1 h'.1 h'.2)
  have hnoB₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ B₀ ∧ v ∈ B₀) := fun u v h h' =>
    ((SimpleGraph.sdiff_adj _ _ _ _).mp h).2 (hG₀B₀ u v
      ((SimpleGraph.sdiff_adj _ _ _ _).mp h).1.1 h'.1 h'.2)
  have hdegV₀ : ∀ v ∈ A₀ ∪ B₀, Gs.degree v = 2 * (K * K * N₁) := by
    intro v hv
    have hvA : v ∉ A := fun h => (mem_union.mp hv).elim (disjoint_left.mp hAA₀ h)
      (disjoint_left.mp hAB₀ h)
    have hvB : v ∉ B := fun h => (mem_union.mp hv).elim (fun h' => disjoint_left.mp hA₀B h' h)
      (disjoint_left.mp hBB₀ h)
    have hset : Gs.neighborFinset v = G.neighborFinset v \ G₀.neighborFinset v := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, mem_sdiff, hGs, SimpleGraph.sdiff_adj,
        crossGraph_adj]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by tauto⟩, h3⟩
    have hsub : G₀.neighborFinset v ⊆ G.neighborFinset v := fun x hx => by
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢; exact hG₀ hx
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, card_sdiff_of_subset hsub,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      hφ v hv]
    have := hreg v
    omega
  have hen : #(pairs Gs (A₀ ∪ A) (A₀ ∪ A)ᶜ) ≤ n := le_trans he (by omega)
  have hn0 : 0 < n := by omega
  obtain ⟨d⟩ : Nonempty V := Fintype.card_pos_iff.mp hn0
  obtain ⟨E, M, hM, hMcov, hMloc, hbalA, hbalB⟩ := fc_large_plan Gs hK hS hnoA₀ hnoB₀ hdegV₀
    heven hΔ he hsmall hLN hen hεn hε₀ hε₀ε hε₀0 hL d
  exact lemma_2_7_5_of_plan G G₀ hreg hP hG₀ hG₀A₀ hG₀B₀ hφ hN₁ hS hM hMcov hMloc hbalA hbalB
    hpool hLN hsq

end CKLOT
