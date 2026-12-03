/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.FewCross8

/-!
# Lemma 2.7.5 when the cross edges fit into the pool

If `e = e_{G*}(A', B') ≤ 2K²L`, then all `A'B'`-edges of `G*` are decomposed into `e/2`
matchings of size two (`exists_twoMatchings_exact`, using `Δ(G*[A', B']) ≤ e/2`) which are
given to pool systems; the localized systems are matching exceptional systems, and the room in
every class comes from (ESch4).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The room in a class when no localized system meets `v`: (ESch4) and
`d_{G*}(v, A) ≥ 2K²N₁ - e/2`. -/
theorem fc_room {K N₁ L : ℕ} {ε₀ ε : ℝ} {n a b v₀ : ℕ} (hK : 0 < K) (hLN : L ≤ N₁)
    (hab : |(a : ℝ) - b / K| ≤ ε * n / K) (hb : 2 * (K * K * N₁) ≤ b + K * K * L)
    (hv₀ : (v₀ : ℝ) ≤ ε₀ * n)
    (hroom : (K : ℝ) * (4 + 2 * ε₀ * n) + ε * n ≤ K * K * L) :
    2 * (K * (N₁ - L)) + (4 + 2 * v₀) ≤ a := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : (b : ℝ) / K - ε * n / K ≤ a := by linarith [(abs_le.mp hab).1]
  rw [div_sub_div_same, div_le_iff₀ hK0] at h1
  have hb' : (2 * (K * K * N₁) : ℝ) ≤ b + K * K * L := by exact_mod_cast hb
  have hNL : ((N₁ - L : ℕ) : ℝ) = N₁ - L := by push_cast [Nat.cast_sub hLN]; ring
  have hKv : (K : ℝ) * v₀ ≤ K * (ε₀ * n) := mul_le_mul_of_nonneg_left hv₀ hK0.le
  have key : (K : ℝ) * ((2 * (K * (N₁ - L)) + (4 + 2 * v₀) : ℕ) : ℝ) ≤ K * a := by
    push_cast
    rw [hNL]
    nlinarith
  have := le_of_mul_le_mul_left key hK0
  exact_mod_cast this

/-- **Lemma 2.7.5 (CKLOT), the case `e_{G*}(A', B') ≤ 2K²L`.** Let `G` be `(n/2 - 1)`-regular
(i), `P` a `(K, m, ε₀)`-partition (ii), `G₀ ⊆ G` containing `G[A₀] + G[B₀]` with
`d_{G₀}(v) = Φ` on `V₀` (iii), `n/2 - 1 - Φ = 2K²N₁`, `G* = G - G[A] - G[B] - G₀` a
`(K, m, ε₀, ε)`-exceptional scheme with `e_{G*}(A', B')` even (iv), and
`Δ(G*[A', B']) ≤ e_{G*}(A', B')/2 ≤ K²N₁` (v). If moreover `e_{G*}(A', B') ≤ 2K²L` (`L = λn/K²`,
the pool of every `(i, i')`), then `G*` decomposes into `K²N₁` edge-disjoint exceptional systems
`J i i' s`, each a Hamilton exceptional system with `ℓ = 1` (two `A'B'`-edges) or a matching
exceptional system, and `J i i' s` is `(i, i')`-localized for `s < N₁ - L`. -/
theorem lemma_2_7_5_small (G G₀ : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G₀.Adj]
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
    (hsmall : #(pairs (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀)
      (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)ᶜ) ≤ 2 * (K * K * L))
    (hLN : L ≤ N₁) (hsq : (2 : ℝ) ≤ √ε₀ * Fintype.card V)
    (hpool : 4 + 6 * ε₀ * Fintype.card V ≤ (K * K * L : ℝ))
    (hroom : (K : ℝ) * (4 + 2 * ε₀ * Fintype.card V) + ε * Fintype.card V ≤ K * K * L) :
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
  set n := Fintype.card V with hn
  set A := clusterUnion Acl with hAdef
  set B := clusterUnion Bcl with hBdef
  set Gs := crossGraph G A B \ G₀ with hGs
  set S := A₀ ∪ A with hSdef
  set X := pairs Gs S Sᶜ with hXdef
  obtain ⟨hAA₀, hAB, hAB₀, hA₀B, hA₀B₀, hBB₀, hAcl, hBcl, hall⟩ := fcPartition hP
  have hSc : ∀ x, x ∈ Sᶜ ↔ x ∈ B₀ ∪ B := by
    intro x
    rw [mem_compl]
    constructor
    · intro h; exact (hall x).resolve_left h
    · intro h h'
      exact (mem_union.mp h').elim
        (fun h'' => (mem_union.mp h).elim (disjoint_left.mp hA₀B₀ h'')
          (disjoint_left.mp hA₀B h''))
        (fun h'' => (mem_union.mp h).elim (disjoint_left.mp hAB₀ h'') (disjoint_left.mp hAB h''))
  have hnoA₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ A₀ ∧ v ∈ A₀) := fun u v h h' =>
    ((SimpleGraph.sdiff_adj _ _ _ _).mp h).2 (hG₀A₀ u v
      ((SimpleGraph.sdiff_adj _ _ _ _).mp h).1.1 h'.1 h'.2)
  have hnoB₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ B₀ ∧ v ∈ B₀) := fun u v h h' =>
    ((SimpleGraph.sdiff_adj _ _ _ _).mp h).2 (hG₀B₀ u v
      ((SimpleGraph.sdiff_adj _ _ _ _).mp h).1.1 h'.1 h'.2)
  -- the degrees of the exceptional vertices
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
  -- the matchings
  obtain ⟨k, hk⟩ := heven
  have hXk : #X = 2 * k := by rw [hk]; ring
  have hkL : k ≤ K * K * L := by omega
  obtain ⟨Mx, hMx1, hMx2, hMx3, hMx4⟩ := exists_twoMatchings_exact disjoint_compl_right k X
    (fun p hp => by
      simp only [hXdef, pairs, mem_filter, mem_univ, true_and] at hp
      exact ⟨hp.1, hp.2.1⟩) hXk (fun v => by
      have h : 2 * edgeDeg X v ≤ #X := hΔ v
      omega)
  set P := (univ : Finset (Fin K × Fin K × Fin N₁)).filter fun s => ¬ (s.2.2 : ℕ) < N₁ - L with hPdef
  have hPc : #P = K * K * L := by
    rw [hPdef, card_ge (Nat.sub_le N₁ L)]
    congr 1
    omega
  obtain ⟨φ⟩ : Nonempty (Fin k ↪ P) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, Fintype.card_coe, hPc]; exact hkL)
  set ψ : Fin k → (Fin K × Fin K × Fin N₁) := fun t => (φ t).1 with hψ
  have hψinj : Function.Injective ψ := fun t t' h => φ.injective (Subtype.ext h)
  have hψP : ∀ t, ¬ ((ψ t).2.2 : ℕ) < N₁ - L := fun t => (mem_filter.mp (φ t).2).2
  have hn0 : 0 < n := by omega
  obtain ⟨d⟩ : Nonempty V := Fintype.card_pos_iff.mp hn0
  set E : Finset (Fin K × Fin K × Fin N₁) := univ.image ψ with hE
  set M : (Fin K × Fin K × Fin N₁) → Bool → V × V := fun s =>
    if h : ∃ t, ψ t = s then Mx h.choose else fun _ => (d, d) with hMdef
  have hMψ : ∀ t, M (ψ t) = Mx t := by
    intro t
    have h : ∃ t', ψ t' = ψ t := ⟨t, rfl⟩
    simp only [hMdef, h, ↓reduceDIte]
    rw [hψinj h.choose_spec]
  have hEψ : ∀ s ∈ E, ∃ t, s = ψ t := by
    intro s hs
    obtain ⟨t, -, rfl⟩ := mem_image.mp hs
    exact ⟨t, rfl⟩
  have hXmem : ∀ p ∈ X, p.1 ∈ A₀ ∪ A ∧ p.2 ∈ B₀ ∪ B ∧ Gs.Adj p.1 p.2 := by
    intro p hp
    simp only [hXdef, pairs, mem_filter, mem_univ, true_and] at hp
    exact ⟨hp.1, (hSc _).mp hp.2.1, hp.2.2⟩
  have hM : IsFCMatch Gs A A₀ B B₀ E M := by
    refine ⟨fun s hs c => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs t ht c c' h => ?_⟩
    · obtain ⟨t, rfl⟩ := hEψ s hs
      rw [hMψ]; exact hXmem _ (hMx1 t c)
    · obtain ⟨t, rfl⟩ := hEψ s hs
      rw [hMψ]; exact (hMx2 t).1
    · obtain ⟨t, rfl⟩ := hEψ s hs
      rw [hMψ]; exact (hMx2 t).2
    · obtain ⟨t₁, rfl⟩ := hEψ s hs
      obtain ⟨t₂, rfl⟩ := hEψ t ht
      rw [hMψ, hMψ] at h
      obtain ⟨rfl, rfl⟩ := hMx3 t₁ c t₂ c' h
      exact ⟨rfl, rfl⟩
  have hMcov : ∀ a b, a ∈ A₀ ∪ A → b ∈ B₀ ∪ B → Gs.Adj a b → ∃ s ∈ E, ∃ c, M s c = (a, b) := by
    intro a b ha hb hab
    have hmem : (a, b) ∈ X := by
      simp only [hXdef, pairs, mem_filter, mem_univ, true_and]
      exact ⟨ha, (hSc b).mpr hb, hab⟩
    obtain ⟨t, c, htc⟩ := hMx4 _ hmem
    exact ⟨ψ t, mem_image_of_mem _ (mem_univ _), c, by rw [hMψ, htc]⟩
  have hMloc : ∀ s ∈ E, (s.2.2 : ℕ) < N₁ - L → ∀ c,
      (M s c).1 ∈ A₀ ∪ Acl s.1 ∧ (M s c).2 ∈ B₀ ∪ Bcl s.2.1 := by
    intro s hs hlt
    obtain ⟨t, rfl⟩ := hEψ s hs
    exact absurd hlt (hψP t)
  -- room in the classes
  have hv₀ : (#(A₀ ∪ B₀) : ℝ) ≤ ε₀ * n := hP.card_exc
  have hXL : #X ≤ 2 * (K * K * L) := hsmall
  have hcrossA : ∀ v ∈ A₀, 2 * (K * K * N₁) ≤ neighboursIn Gs A v + K * K * L := by
    intro v hv
    have h1 : Gs.degree v = neighboursIn Gs S v + neighboursIn Gs Sᶜ v := degree_eq_add Gs S v
    have hu : neighboursIn Gs S v = neighboursIn Gs A₀ v + neighboursIn Gs A v :=
      neighboursIn_union_of_disjoint Gs hAA₀.symm v
    have h0 := hdegV₀ v (mem_union_left _ hv)
    have h2 : neighboursIn Gs A₀ v = 0 := by
      unfold neighboursIn
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx hxA
      exact hnoA₀ v x ((SimpleGraph.mem_neighborFinset _ _ _).mp hx) ⟨hv, hxA⟩
    have h3 : 2 * neighboursIn Gs Sᶜ v ≤ #X := by
      have h := hΔ v
      rwa [crossDeg_of_mem Gs (mem_union_left _ hv)] at h
    omega
  have hcrossB : ∀ v ∈ B₀, 2 * (K * K * N₁) ≤ neighboursIn Gs B v + K * K * L := by
    intro v hv
    have hvS : v ∉ S := fun h => (mem_union.mp h).elim (fun h' => disjoint_left.mp hA₀B₀ h' hv)
      (fun h' => disjoint_left.mp hAB₀ h' hv)
    have hSc' : Sᶜ = B₀ ∪ B := by ext x; exact hSc x
    have h1 : Gs.degree v = neighboursIn Gs S v + neighboursIn Gs Sᶜ v := degree_eq_add Gs S v
    have hu : neighboursIn Gs Sᶜ v = neighboursIn Gs B₀ v + neighboursIn Gs B v := by
      rw [hSc']; exact neighboursIn_union_of_disjoint Gs hBB₀.symm v
    have h0 := hdegV₀ v (mem_union_right _ hv)
    have h2 : neighboursIn Gs B₀ v = 0 := by
      unfold neighboursIn
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx hxB
      exact hnoB₀ v x ((SimpleGraph.mem_neighborFinset _ _ _).mp hx) ⟨hv, hxB⟩
    have h3 : 2 * neighboursIn Gs S v ≤ #X := by
      have h := hΔ v
      rwa [crossDeg_of_notMem Gs hvS] at h
    omega
  have hbalA : ∀ v ∈ A₀, ∀ i, 2 * (K * (N₁ - L)) + (4 + 2 * #(A₀ ∪ B₀)) ≤
      neighboursIn Gs (Acl i) v + #(univ.filter fun s : (Fin K × Fin K × Fin N₁) =>
        (s.1 = i ∧ (s.2.2 : ℕ) < N₁ - L) ∧ v ∈ fcVerts M E s) := fun v hv i =>
    (fc_room hK hLN (hS.degA v i) (hcrossA v hv) hv₀ hroom).trans (Nat.le_add_right _ _)
  have hbalB : ∀ v ∈ B₀, ∀ i', 2 * (K * (N₁ - L)) + (4 + 2 * #(A₀ ∪ B₀)) ≤
      neighboursIn Gs (Bcl i') v + #(univ.filter fun s : (Fin K × Fin K × Fin N₁) =>
        (s.2.1 = i' ∧ (s.2.2 : ℕ) < N₁ - L) ∧ v ∈ fcVerts M E s) := fun v hv i' =>
    (fc_room hK hLN (hS.degB v i') (hcrossB v hv) hv₀ hroom).trans (Nat.le_add_right _ _)
  exact lemma_2_7_5_of_plan G G₀ hreg hP hG₀ hG₀A₀ hG₀B₀ hφ hN₁ hS hM hMcov hMloc hbalA hbalB
    hpool hLN hsq

end CKLOT
