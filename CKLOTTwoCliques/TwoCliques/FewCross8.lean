/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.FewCross1
public import CKLOTTwoCliques.TwoCliques.FewCross7

/-!
# Lemma 2.7.5 from a plan, and the case of few cross edges

Notation: `A = A₁ ∪ ⋯ ∪ A_K`, `B = B₁ ∪ ⋯ ∪ B_K`, `A' = A₀ ∪ A`, `G* = G - G[A] - G[B] - G₀`
(`crossGraph G A B \ G₀`), `e = e_{G*}(A', B')` (the pairs `pairs G* A' A'ᶜ`). The memoir's
quantities are `n/2 - 1 - φn = 2K² N₁` (so `N₁ = (n/2 - 1 - φn)/(2K²)`) and `L = λn/K²`: every
`(i, i')` gets `N₁` systems, the first `N₁ - L` of them `(i, i')`-localized.

* `fcPartition`: the facts about a `(K, m, ε₀)`-partition used below;
* `lemma_2_7_5_of_plan`: Lemma 2.7.5 for `G*`, given matchings of size two covering the
  `A'B'`-edges of `G*` with enough room in every class (this is where the large case needs the
  slicing of Lemma 3.3.1, see the report in `FewCross.lean`);
* `lemma_2_7_5_small`: **Lemma 2.7.5 when `e ≤ 2K²L`** (all `A'B'`-edges go to the pool, the
  first case of the proof in §3.4; Proposition 1.4.5 via `exists_twoMatchings_exact`).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The facts about a `(K, m, ε₀)`-partition used in §3.4. -/
theorem fcPartition {K m : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl) :
    Disjoint (clusterUnion Acl) A₀ ∧ Disjoint (clusterUnion Acl) (clusterUnion Bcl) ∧
      Disjoint (clusterUnion Acl) B₀ ∧ Disjoint A₀ (clusterUnion Bcl) ∧ Disjoint A₀ B₀ ∧
      Disjoint (clusterUnion Bcl) B₀ ∧ (∀ i, Acl i ⊆ clusterUnion Acl) ∧
      (∀ i, Bcl i ⊆ clusterUnion Bcl) ∧
      (∀ v, v ∈ A₀ ∪ clusterUnion Acl ∨ v ∈ B₀ ∪ clusterUnion Bcl) := by
  have hA : ∀ {v}, v ∈ clusterUnion Acl → v ∉ A₀ ∧ v ∉ B₀ := by
    intro v hv
    obtain ⟨i, hi⟩ := mem_clusterUnion.mp hv
    have := disjoint_left.mp (hP.disj_A_exc i) hi
    simp only [mem_union, not_or] at this
    exact this
  have hB : ∀ {v}, v ∈ clusterUnion Bcl → v ∉ A₀ ∧ v ∉ B₀ := by
    intro v hv
    obtain ⟨i, hi⟩ := mem_clusterUnion.mp hv
    have := disjoint_left.mp (hP.disj_B_exc i) hi
    simp only [mem_union, not_or] at this
    exact this
  refine ⟨disjoint_left.mpr fun _ h => (hA h).1, disjoint_left.mpr fun _ h h' => ?_,
    disjoint_left.mpr fun _ h => (hA h).2, disjoint_left.mpr fun _ h h' => (hB h').1 h,
    hP.disj_exc, disjoint_left.mpr fun _ h => (hB h).2,
    fun i v hv => mem_clusterUnion.mpr ⟨i, hv⟩, fun i v hv => mem_clusterUnion.mpr ⟨i, hv⟩,
    fun v => ?_⟩
  · obtain ⟨i, hi⟩ := mem_clusterUnion.mp h
    obtain ⟨j, hj⟩ := mem_clusterUnion.mp h'
    exact disjoint_left.mp (hP.disj_AB i j) hi hj
  · rcases hP.cover v with h | h | ⟨i, h | h⟩
    · exact Or.inl (mem_union_left _ h)
    · exact Or.inr (mem_union_left _ h)
    · exact Or.inl (mem_union_right _ (mem_clusterUnion.mpr ⟨i, h⟩))
    · exact Or.inr (mem_union_right _ (mem_clusterUnion.mpr ⟨i, h⟩))

/-- **Lemma 2.7.5, given a plan.** Hypotheses (i)–(iv) of the memoir (with `n/2 - 1 - φn =
2K²N₁`, `Φ = φn`) and a plan for `G*`: matchings `M s` of size two for the systems `s ∈ E`
covering the `A'B'`-edges of `G*`, localized for `s < N₁ - L`, with room in every class
(`hbalA`, `hbalB`, the condition of Lemma 3.2.4); the pool (`L` systems per `(i, i')`) is large
(`hpool`). -/
theorem lemma_2_7_5_of_plan (G G₀ : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G₀.Adj]
    {K m N₁ L Φ : ℕ} {ε₀ ε : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    (hreg : ∀ v, 2 * (G.degree v + 1) = Fintype.card V)
    (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl)
    (hG₀ : G₀ ≤ G) (hG₀A₀ : ∀ u v, G.Adj u v → u ∈ A₀ → v ∈ A₀ → G₀.Adj u v)
    (hG₀B₀ : ∀ u v, G.Adj u v → u ∈ B₀ → v ∈ B₀ → G₀.Adj u v)
    (hφ : ∀ v ∈ A₀ ∪ B₀, G₀.degree v = Φ)
    (hN₁ : Fintype.card V = 2 * (1 + Φ + 2 * (K * K * N₁)))
    (hS : IsExcScheme (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀) K m ε₀ ε A₀ B₀
      Acl Bcl)
    {E : Finset (Fin K × Fin K × Fin N₁)} {M : Fin K × Fin K × Fin N₁ → Bool → V × V}
    (hM : IsFCMatch (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀)
      (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ E M)
    (hMcov : ∀ a b, a ∈ A₀ ∪ clusterUnion Acl → b ∈ B₀ ∪ clusterUnion Bcl →
      (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀).Adj a b →
      ∃ s ∈ E, ∃ c, M s c = (a, b))
    (hMloc : ∀ s ∈ E, (s.2.2 : ℕ) < N₁ - L → ∀ c,
      (M s c).1 ∈ A₀ ∪ Acl s.1 ∧ (M s c).2 ∈ B₀ ∪ Bcl s.2.1)
    (hbalA : ∀ v ∈ A₀, ∀ i, 2 * (K * (N₁ - L)) + (4 + 2 * #(A₀ ∪ B₀)) ≤
      neighboursIn (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀) (Acl i) v +
        #(univ.filter fun s : Fin K × Fin K × Fin N₁ =>
          (s.1 = i ∧ (s.2.2 : ℕ) < N₁ - L) ∧ v ∈ fcVerts M E s))
    (hbalB : ∀ v ∈ B₀, ∀ i', 2 * (K * (N₁ - L)) + (4 + 2 * #(A₀ ∪ B₀)) ≤
      neighboursIn (crossGraph G (clusterUnion Acl) (clusterUnion Bcl) \ G₀) (Bcl i') v +
        #(univ.filter fun s : Fin K × Fin K × Fin N₁ =>
          (s.2.1 = i' ∧ (s.2.2 : ℕ) < N₁ - L) ∧ v ∈ fcVerts M E s))
    (hpool : 4 + 6 * ε₀ * Fintype.card V ≤ (K * K * L : ℝ)) (hLN : L ≤ N₁)
    (hsq : (2 : ℝ) ≤ √ε₀ * Fintype.card V) :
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
  obtain ⟨hAA₀, hAB, hAB₀, hA₀B, hA₀B₀, hBB₀, hAcl, hBcl, hall⟩ := fcPartition hP
  have hε₀ : 0 < ε₀ := by
    by_contra h
    push Not at h
    rw [Real.sqrt_eq_zero'.mpr h] at hsq
    linarith
  have hadj : ∀ u v, Gs.Adj u v ↔ G.Adj u v ∧ ¬ ((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) ∧
      ¬ G₀.Adj u v := by
    intro u v
    simp only [hGs, SimpleGraph.sdiff_adj, crossGraph_adj, and_assoc]
  have hnoA : ∀ u v, Gs.Adj u v → ¬ (u ∈ A ∧ v ∈ A) := fun u v h h' =>
    ((hadj u v).mp h).2.1 (Or.inl h')
  have hnoB : ∀ u v, Gs.Adj u v → ¬ (u ∈ B ∧ v ∈ B) := fun u v h h' =>
    ((hadj u v).mp h).2.1 (Or.inr h')
  have hnoA₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ A₀ ∧ v ∈ A₀) := fun u v h h' =>
    ((hadj u v).mp h).2.2 (hG₀A₀ u v ((hadj u v).mp h).1 h'.1 h'.2)
  have hnoB₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ B₀ ∧ v ∈ B₀) := fun u v h h' =>
    ((hadj u v).mp h).2.2 (hG₀B₀ u v ((hadj u v).mp h).1 h'.1 h'.2)
  have hdeg : ∀ v ∈ A₀ ∪ B₀, Gs.degree v = 2 * (K * K * N₁) := by
    intro v hv
    have hvA : v ∉ A := fun h => (mem_union.mp hv).elim (disjoint_left.mp hAA₀ h)
      (disjoint_left.mp hAB₀ h)
    have hvB : v ∉ B := fun h => (mem_union.mp hv).elim (fun h' => disjoint_left.mp hA₀B h' h)
      (disjoint_left.mp hBB₀ h)
    have hset : Gs.neighborFinset v = G.neighborFinset v \ G₀.neighborFinset v := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, mem_sdiff, hadj]
      constructor
      · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, by tauto, h3⟩
    have hsub : G₀.neighborFinset v ⊆ G.neighborFinset v := fun x hx => by
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢; exact hG₀ hx
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, card_sdiff_of_subset hsub,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      hφ v hv]
    have := hreg v
    omega
  set c₀ := ⌊ε₀ * n⌋₊ with hc₀def
  have hc₀ : ∀ y ∈ A ∪ B, #((Gs.neighborFinset y).filter fun x =>
      x ∈ (if y ∈ A₀ ∪ A then B₀ ∪ B else A₀ ∪ A)) ≤ c₀ := by
    intro y hy
    rcases mem_union.mp hy with hyA | hyB
    · have hyA' : y ∈ A₀ ∪ A := mem_union_right _ hyA
      simp only [hyA', ↓reduceIte]
      exact Nat.le_floor (hS.fewA y hyA).le
    · have hyA' : y ∉ A₀ ∪ A := fun h => (mem_union.mp h).elim
        (fun h' => disjoint_left.mp hA₀B h' hyB) (fun h' => disjoint_left.mp hAB h' hyB)
      simp only [hyA', ↓reduceIte]
      exact Nat.le_floor (hS.fewB y hyB).le
  have hpool' : (4 + 2 * #(A₀ ∪ B₀)) + 2 * (c₀ + #(A₀ ∪ B₀)) ≤ K * K * L := by
    have h1 : (c₀ : ℝ) ≤ ε₀ * n := Nat.floor_le (by positivity)
    have h2 : (#(A₀ ∪ B₀) : ℝ) ≤ ε₀ * n := hP.card_exc
    have : ((4 + 2 * #(A₀ ∪ B₀) + 2 * (c₀ + #(A₀ ∪ B₀)) : ℕ) : ℝ) ≤ (K * K * L : ℕ) := by
      push_cast; linarith
    exact_mod_cast this
  have hn0 : 0 < n := by omega
  obtain ⟨d⟩ : Nonempty V := Fintype.card_pos_iff.mp hn0
  exact fc_assembly Gs hAA₀ hAB hAB₀ hA₀B hA₀B₀ hBB₀ hAcl hBcl hP.disj_A hP.disj_B hall hnoA hnoB
    hnoA₀ hnoB₀ hdeg hM hMcov hMloc hc₀ hbalA hbalB hpool' hLN hsq d

end CKLOT
