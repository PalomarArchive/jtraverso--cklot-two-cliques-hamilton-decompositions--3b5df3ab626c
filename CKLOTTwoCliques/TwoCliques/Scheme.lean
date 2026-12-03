/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.RandomPartition
public import CKLOTTwoCliques.TwoCliques.Candidate

/-!
# Schemes and exceptional schemes (CKLOT, §2.4)

For a `(K, m, ε₀)`-partition `P` (clusters `A₁, …, A_K`, `B₁, …, B_K`, exceptional sets
`A₀, B₀`, `A = ⋃ A_i`, `B = ⋃ B_i`):

* `IsScheme`: `(G, P)` is a `(K, m, ε₀, ε)`-scheme: (Sch1) `P` is a `(K, m, ε₀)`-partition,
  (Sch2) every edge of `G` lies inside `A` or inside `B`, (Sch3) every vertex of `A` has at least
  `(1 - ε) m` neighbours in each `A_i`, and similarly for `B`.
* `IsExcScheme`: `(G, P)` is a `(K, m, ε₀, ε)`-exceptional scheme ((ESch1)–(ESch5)).
* `IsScheme.mono` (**Proposition 2.4.1**): removing at most `ε' m` edges at every vertex keeps a
  scheme, with `ε + ε'`.
* `exists_scheme` (**Lemma 2.4.2**): for an `(ε₀, K)`-framework of a graph with
  `δ(G) ≥ (1 - μ) n / 2` and `|A| = |B| = K m`, there are partitions of `A` and `B` into `K`
  clusters such that `(G[A] + G[B], P)` is a scheme and `(G - G[A] - G[B], P)` is an exceptional
  scheme. We take `ε₁' = ε₁ / (2K)` for the auxiliary constant of the memoir and state the
  hierarchy `ε₀ ≪ ε₁' ≪ 1/K` as `4 (K + 2) K² ε₀ ≤ ε₁'²`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

universe u

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem neighboursIn_union_le (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V)
    (v : V) : neighboursIn G (X ∪ Y) v ≤ neighboursIn G X v + neighboursIn G Y v := by
  unfold neighboursIn
  calc #((G.neighborFinset v).filter fun y => y ∈ X ∪ Y)
      ≤ #((G.neighborFinset v).filter (fun y => y ∈ X) ∪
          (G.neighborFinset v).filter (fun y => y ∈ Y)) :=
        card_le_card fun y hy => by
          simp only [mem_filter, mem_union] at hy ⊢
          tauto
    _ ≤ _ := card_union_le _ _

/-! ### The graphs `G[A] + G[B]` and `G - G[A] - G[B]` -/

/-- `G[A] + G[B]`. -/
def sideGraph (G : SimpleGraph V) (A B : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
  symm := ⟨fun _u _v h => ⟨h.1.symm,
    h.2.elim (fun h => Or.inl ⟨h.2, h.1⟩) (fun h => Or.inr ⟨h.2, h.1⟩)⟩⟩
  loopless := ⟨fun _u h => G.irrefl h.1⟩

/-- `G - G[A] - G[B]`. -/
def crossGraph (G : SimpleGraph V) (A B : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ ((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
  symm := ⟨fun _u _v h => ⟨h.1.symm, fun h' => h.2 (h'.elim (fun h => Or.inl ⟨h.2, h.1⟩)
    (fun h => Or.inr ⟨h.2, h.1⟩))⟩⟩
  loopless := ⟨fun _u h => G.irrefl h.1⟩

omit [Fintype V] [DecidableEq V] in
@[simp] theorem sideGraph_adj (G : SimpleGraph V) (A B : Finset V) (u v : V) :
    (sideGraph G A B).Adj u v ↔ G.Adj u v ∧ ((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) := Iff.rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem crossGraph_adj (G : SimpleGraph V) (A B : Finset V) (u v : V) :
    (crossGraph G A B).Adj u v ↔ G.Adj u v ∧ ¬ ((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) := Iff.rfl

instance (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    DecidableRel (sideGraph G A B).Adj := fun u v =>
  decidable_of_iff _ (sideGraph_adj G A B u v).symm

instance (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    DecidableRel (crossGraph G A B).Adj := fun u v =>
  decidable_of_iff _ (crossGraph_adj G A B u v).symm

section Restrict

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Neighbours in `T ⊆ A` of a vertex `v ∈ A` are the same in `G[A] + G[B]` and in `G`. -/
theorem neighboursIn_sideGraph {A B T : Finset V} (hT : T ⊆ A) {v : V} (hv : v ∈ A) :
    neighboursIn (sideGraph G A B) T v = neighboursIn G T v := by
  unfold neighboursIn
  congr 1
  ext y
  simp only [mem_filter, SimpleGraph.mem_neighborFinset, sideGraph_adj]
  constructor
  · rintro ⟨⟨h, _⟩, hy⟩; exact ⟨h, hy⟩
  · rintro ⟨h, hy⟩; exact ⟨⟨h, Or.inl ⟨hv, hT hy⟩⟩, hy⟩

/-- Neighbours in `T` of `v` are the same in `G - G[A] - G[B]` and in `G` if no vertex of `T`
is on the same side as `v`. -/
theorem neighboursIn_crossGraph {A B T : Finset V} {v : V}
    (h : ∀ y ∈ T, ¬ ((v ∈ A ∧ y ∈ A) ∨ (v ∈ B ∧ y ∈ B))) :
    neighboursIn (crossGraph G A B) T v = neighboursIn G T v := by
  unfold neighboursIn
  congr 1
  ext y
  simp only [mem_filter, SimpleGraph.mem_neighborFinset, crossGraph_adj]
  constructor
  · rintro ⟨⟨hadj, _⟩, hy⟩; exact ⟨hadj, hy⟩
  · rintro ⟨hadj, hy⟩; exact ⟨⟨hadj, h y hy⟩, hy⟩

/-- In `G - G[A] - G[B]`, a vertex of `A` has no neighbours in a subset of `A`. -/
theorem neighboursIn_crossGraph_eq_zero {A B T : Finset V} (hT : T ⊆ A) {v : V} (hv : v ∈ A) :
    neighboursIn (crossGraph G A B) T v = 0 := by
  unfold neighboursIn
  rw [card_eq_zero, filter_eq_empty_iff]
  intro y hy hyT
  rw [SimpleGraph.mem_neighborFinset, crossGraph_adj] at hy
  exact hy.2 (Or.inl ⟨hv, hT hyT⟩)

/-- The same for `B`. -/
theorem neighboursIn_crossGraph_eq_zero' {A B T : Finset V} (hT : T ⊆ B) {v : V} (hv : v ∈ B) :
    neighboursIn (crossGraph G A B) T v = 0 := by
  unfold neighboursIn
  rw [card_eq_zero, filter_eq_empty_iff]
  intro y hy hyT
  rw [SimpleGraph.mem_neighborFinset, crossGraph_adj] at hy
  exact hy.2 (Or.inr ⟨hv, hT hyT⟩)

theorem neighboursIn_crossGraph_le {A B T : Finset V} (v : V) :
    neighboursIn (crossGraph G A B) T v ≤ neighboursIn G T v := by
  unfold neighboursIn
  exact card_le_card fun y hy => by
    simp only [mem_filter, SimpleGraph.mem_neighborFinset, crossGraph_adj] at hy ⊢
    exact ⟨hy.1.1, hy.2⟩

/-- Ordered pairs between `S` and `T` are the same in `G - G[A] - G[B]` and in `G` if no pair
lies on one side. -/
theorem pairs_crossGraph {A B S T : Finset V}
    (h : ∀ x ∈ S, ∀ y ∈ T, ¬ ((x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))) :
    pairs (crossGraph G A B) S T = pairs G S T := by
  unfold pairs
  apply Finset.filter_congr
  intro p _
  rw [crossGraph_adj]
  constructor
  · rintro ⟨h1, h2, h3, _⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3, h p.1 h1 p.2 h2⟩

end Restrict

/-! ### Schemes -/

/-- `(G, P)` is a `(K, m, ε₀, ε)`-scheme. -/
structure IsScheme (G : SimpleGraph V) [DecidableRel G.Adj] (K m : ℕ) (ε₀ ε : ℝ)
    (A₀ B₀ : Finset V) (Acl Bcl : Fin K → Finset V) : Prop where
  partition : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl
  edges : ∀ u v, G.Adj u v → (u ∈ clusterUnion Acl ∧ v ∈ clusterUnion Acl) ∨
    (u ∈ clusterUnion Bcl ∧ v ∈ clusterUnion Bcl)
  degA : ∀ i, ∀ v ∈ clusterUnion Acl, (1 - ε) * m ≤ (neighboursIn G (Acl i) v : ℝ)
  degB : ∀ i, ∀ v ∈ clusterUnion Bcl, (1 - ε) * m ≤ (neighboursIn G (Bcl i) v : ℝ)

/-- `(G, P)` is a `(K, m, ε₀, ε)`-exceptional scheme. -/
structure IsExcScheme (G : SimpleGraph V) [DecidableRel G.Adj] (K m : ℕ) (ε₀ ε : ℝ)
    (A₀ B₀ : Finset V) (Acl Bcl : Fin K → Finset V) : Prop where
  /-- (ESch1) -/
  partition : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl
  /-- (ESch2) -/
  noA : ∀ u v, G.Adj u v → ¬ (u ∈ clusterUnion Acl ∧ v ∈ clusterUnion Acl)
  noB : ∀ u v, G.Adj u v → ¬ (u ∈ clusterUnion Bcl ∧ v ∈ clusterUnion Bcl)
  /-- (ESch3) -/
  fewA : ∀ v ∈ clusterUnion Acl,
    (neighboursIn G (B₀ ∪ clusterUnion Bcl) v : ℝ) < ε₀ * Fintype.card V
  fewB : ∀ v ∈ clusterUnion Bcl,
    (neighboursIn G (A₀ ∪ clusterUnion Acl) v : ℝ) < ε₀ * Fintype.card V
  /-- (ESch4) -/
  degA : ∀ v i, |(neighboursIn G (Acl i) v : ℝ) - neighboursIn G (clusterUnion Acl) v / K| ≤
    ε * Fintype.card V / K
  degB : ∀ v i, |(neighboursIn G (Bcl i) v : ℝ) - neighboursIn G (clusterUnion Bcl) v / K| ≤
    ε * Fintype.card V / K
  /-- (ESch5) -/
  e_A₀A : ∀ i, |(#(pairs G A₀ (Acl i)) : ℝ) - #(pairs G A₀ (clusterUnion Acl)) / K| ≤
    ε * max (Fintype.card V : ℝ) (#(pairs G A₀ (clusterUnion Acl))) / K
  e_B₀A : ∀ i, |(#(pairs G B₀ (Acl i)) : ℝ) - #(pairs G B₀ (clusterUnion Acl)) / K| ≤
    ε * max (Fintype.card V : ℝ) (#(pairs G B₀ (clusterUnion Acl))) / K
  e_A₀B : ∀ i, |(#(pairs G A₀ (Bcl i)) : ℝ) - #(pairs G A₀ (clusterUnion Bcl)) / K| ≤
    ε * max (Fintype.card V : ℝ) (#(pairs G A₀ (clusterUnion Bcl))) / K
  e_B₀B : ∀ i, |(#(pairs G B₀ (Bcl i)) : ℝ) - #(pairs G B₀ (clusterUnion Bcl)) / K| ≤
    ε * max (Fintype.card V : ℝ) (#(pairs G B₀ (clusterUnion Bcl))) / K
  e_AB : ∀ i i', |(#(pairs G (Acl i) (Bcl i')) : ℝ) -
      #(pairs G (clusterUnion Acl) (clusterUnion Bcl)) / K ^ 2| ≤
    ε * max (Fintype.card V : ℝ) (#(pairs G (clusterUnion Acl) (clusterUnion Bcl))) / K ^ 2

/-- **Proposition 2.4.1.** Removing from a scheme a spanning subgraph of maximum degree at most
`ε' m` gives a scheme with parameter `ε + ε'`. -/
theorem IsScheme.mono {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {K m : ℕ} {ε₀ ε ε' : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    (hG : IsScheme G K m ε₀ ε A₀ B₀ Acl Bcl) (hle : G' ≤ G)
    (hΔ : ∀ v, (#(G.neighborFinset v \ G'.neighborFinset v) : ℝ) ≤ ε' * m) :
    IsScheme G' K m ε₀ (ε + ε') A₀ B₀ Acl Bcl := by
  have key : ∀ T v, (neighboursIn G T v : ℝ) - ε' * m ≤ neighboursIn G' T v := by
    intro T v
    have h1 : neighboursIn G T v ≤ neighboursIn G' T v + #(G.neighborFinset v \ G'.neighborFinset v) := by
      unfold neighboursIn
      calc #((G.neighborFinset v).filter fun y => y ∈ T)
          ≤ #((G'.neighborFinset v).filter (fun y => y ∈ T) ∪
              (G.neighborFinset v \ G'.neighborFinset v)) :=
            card_le_card fun y hy => by
              simp only [mem_filter, mem_union, mem_sdiff] at hy ⊢
              by_cases h : y ∈ G'.neighborFinset v
              · exact Or.inl ⟨h, hy.2⟩
              · exact Or.inr ⟨hy.1, h⟩
        _ ≤ _ := card_union_le _ _
    have h2 : (neighboursIn G T v : ℝ) ≤ neighboursIn G' T v +
        #(G.neighborFinset v \ G'.neighborFinset v) := by exact_mod_cast h1
    linarith [hΔ v]
  refine ⟨hG.partition, fun u v h => hG.edges u v (hle h), fun i v hv => ?_, fun i v hv => ?_⟩
  · have := hG.degA i v hv; have := key (Acl i) v; linarith
  · have := hG.degB i v hv; have := key (Bcl i) v; linarith

/-! ### Lemma 2.4.2 -/

/-- The numerical step of (Sch3) in the proof of Lemma 2.4.2. -/
theorem sch3_bound {a nA n K m μ ε₀ ε₂ : ℝ} (hK : 0 < K) (hm0 : 0 ≤ m) (hm : K * m ≤ n / 2)
    (hdev : nA / K - ε₀ * n / K ≤ a) (hnA : (1 - μ) * n / 2 - 2 * (ε₀ * n) ≤ nA)
    (hμ : μ / 2 + 3 * ε₀ ≤ ε₂ / 2) (ha : 0 ≤ a) : (1 - ε₂) * m ≤ a := by
  set c := 1 - μ - 6 * ε₀ with hc
  have h1 : c * n / (2 * K) ≤ a := by
    have h0 : (nA - ε₀ * n) / K ≤ a := by rw [sub_div]; exact hdev
    calc c * n / (2 * K) = ((1 - μ) * n / 2 - 3 * (ε₀ * n)) / K := by
          rw [hc]; field_simp; ring
      _ ≤ (nA - ε₀ * n) / K := div_le_div_of_nonneg_right (by linarith) hK.le
      _ ≤ a := h0
  have h2 : (1 - ε₂) * m ≤ c * m := mul_le_mul_of_nonneg_right (by linarith) hm0
  by_cases hc0 : 0 ≤ c
  · have : c * m ≤ c * n / (2 * K) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  · have : c * m ≤ 0 := by nlinarith
    linarith

omit [Fintype V] in
theorem clusterUnion_eq {K : ℕ} {C : Fin K → Finset V} {U : Finset V} (hsub : ∀ i, C i ⊆ U)
    (hcov : ∀ u ∈ U, ∃ i, u ∈ C i) : clusterUnion C = U := by
  ext v
  simp only [clusterUnion, mem_biUnion, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => hsub i hi, hcov v⟩

/-- **Lemma 2.4.2.** -/
theorem exists_scheme (K : ℕ) (hK : 0 < K) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (A A₀ B B₀ : Finset V) (m : ℕ) (μ ε₁ ε₂ : ℝ),
      N₀ ≤ Fintype.card V → ε₀ ≤ 1 / 2 → 0 < ε₁ → ε₀ ≤ ε₁ →
      4 * ((K : ℝ) + 2) * (K : ℝ) ^ 2 * ε₀ ≤ (ε₁ / (2 * K)) ^ 2 → μ / 2 + 3 * ε₀ ≤ ε₂ / 2 →
      (∀ v, (1 - μ) * Fintype.card V / 2 ≤ G.degree v) →
      IsFramework G ε₀ K A A₀ B B₀ → #A = K * m →
      ∃ Acl Bcl : Fin K → Finset V, clusterUnion Acl = A ∧ clusterUnion Bcl = B ∧
        IsKMPartition K m ε₀ A₀ B₀ Acl Bcl ∧
        IsScheme (sideGraph G A B) K m ε₀ ε₂ A₀ B₀ Acl Bcl ∧
        IsExcScheme (crossGraph G A B) K m ε₀ ε₁ A₀ B₀ Acl Bcl ∧
        (∀ v i, |(neighboursIn G (Acl i) v : ℝ) - neighboursIn G A v / K| ≤
          ε₀ * Fintype.card V / K) ∧
        (∀ v i, |(neighboursIn G (Bcl i) v : ℝ) - neighboursIn G B v / K| ≤
          ε₀ * Fintype.card V / K) := by
  obtain ⟨N₁, hN₁⟩ := exists_equipartition.{u} K hK ε₀ hε₀
  refine ⟨4 * N₁, ?_⟩
  intro V _ _ G _ A A₀ B B₀ m μ ε₁ ε₂ hN hε₀2 hε₁ hε₀₁ hhier hμ hδ hF hAm
  set n := Fintype.card V with hn
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  set ε' := ε₁ / (2 * K) with hε'
  have hε'0 : 0 < ε' := div_pos hε₁ (by positivity)
  -- sizes
  have hBm : #B = K * m := hF.card_eq ▸ hAm
  have hexc : ((#A₀ + #B₀ : ℕ) : ℝ) ≤ ε₀ * n := hF.card_exceptional
  have hA₀n : (#A₀ : ℝ) ≤ ε₀ * n := by push_cast at hexc; linarith [(Nat.cast_nonneg #B₀ : (0:ℝ) ≤ _)]
  have hB₀n : (#B₀ : ℝ) ≤ ε₀ * n := by push_cast at hexc; linarith [(Nat.cast_nonneg #A₀ : (0:ℝ) ≤ _)]
  have hcover : n ≤ #A + #A₀ + #B + #B₀ := by
    calc n = #(univ : Finset V) := card_univ.symm
      _ ≤ #(A ∪ A₀ ∪ B ∪ B₀) := card_le_card fun v _ => by
          rcases hF.cover v with h | h | h | h <;> simp [h]
      _ ≤ #(A ∪ A₀ ∪ B) + #B₀ := card_union_le _ _
      _ ≤ #(A ∪ A₀) + #B + #B₀ := by gcongr; exact card_union_le _ _
      _ ≤ #A + #A₀ + #B + #B₀ := by gcongr; exact card_union_le _ _
  have h4A : n ≤ 4 * #A := by
    have : (n : ℝ) ≤ #A + #A₀ + #B + #B₀ := by exact_mod_cast hcover
    have hAB : (#A : ℝ) = #B := by exact_mod_cast hF.card_eq
    have : (n : ℝ) ≤ 4 * #A := by push_cast at hexc; nlinarith
    exact_mod_cast this
  have h4B : n ≤ 4 * #B := hF.card_eq ▸ h4A
  have h2A : 2 * #A ≤ n := by
    have := card_union_of_disjoint hF.disjoint_A_B
    have h := card_le_univ (A ∪ B)
    rw [this, ← hF.card_eq] at h
    omega
  have hNA : N₁ ≤ #A := by omega
  have hNB : N₁ ≤ #B := by omega
  -- first application: `U = A`, `R = (A₀, B₀, B)`
  let R1 : Fin 3 → Finset V := fun j => if j.val = 0 then A₀ else if j.val = 1 then B₀ else B
  have hR1 : ∀ j, ∀ u ∈ A, (neighboursIn G (R1 j) u : ℝ) ≤ ε₀ * n := by
    intro j u hu
    simp only [R1]
    split_ifs
    · exact (Nat.cast_le.mpr (DenseHamDecomp.neighboursIn_le_card G A₀ u)).trans hA₀n
    · exact (Nat.cast_le.mpr (DenseHamDecomp.neighboursIn_le_card G B₀ u)).trans hB₀n
    · exact (Nat.cast_le.mpr (neighboursIn_mono G subset_union_right u)).trans
        (hF.few_A u hu).le
  have hhier3 : 4 * ((3 : ℕ) : ℝ) * (K : ℝ) ^ 2 * ε₀ ≤ ε' ^ 2 := by
    refine le_trans ?_ hhier
    have : (3 : ℝ) ≤ K + 2 := by have : (1 : ℝ) ≤ K := by exact_mod_cast hK
                                 linarith
    push_cast
    have : 0 ≤ (K : ℝ) ^ 2 * ε₀ := by positivity
    nlinarith
  obtain ⟨Acl, hAsub, hAdisj, hAcov, hAcard, hAdeg, hApairs⟩ :=
    hN₁ G A m 3 R1 ε₀ ε' hNA hAm h4A hε'0 hε₀.le hhier3 hR1
  have hAU : clusterUnion Acl = A := clusterUnion_eq hAsub hAcov
  -- second application: `U = B`, `R = (A₁, …, A_K, A₀, B₀)`
  let R2 : Fin (K + 2) → Finset V := fun j =>
    if h : j.val < K then Acl ⟨j.val, h⟩ else if j.val = K then A₀ else B₀
  have hR2 : ∀ j, ∀ u ∈ B, (neighboursIn G (R2 j) u : ℝ) ≤ ε₀ * n := by
    intro j u hu
    simp only [R2]
    split_ifs with h1 h2
    · refine (Nat.cast_le.mpr (neighboursIn_mono G ?_ u)).trans (hF.few_B u hu).le
      exact (hAsub _).trans subset_union_right
    · exact (Nat.cast_le.mpr (DenseHamDecomp.neighboursIn_le_card G A₀ u)).trans hA₀n
    · exact (Nat.cast_le.mpr (DenseHamDecomp.neighboursIn_le_card G B₀ u)).trans hB₀n
  obtain ⟨Bcl, hBsub, hBdisj, hBcov, hBcard, hBdeg, hBpairs⟩ :=
    hN₁ G B m (K + 2) R2 ε₀ ε' hNB hBm h4B hε'0 hε₀.le (by push_cast; exact hhier) hR2
  have hBU : clusterUnion Bcl = B := clusterUnion_eq hBsub hBcov
  -- the partition
  have hpart : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl := by
    refine ⟨hAcard, hBcard, fun i j hij => hAdisj i j hij, fun i j hij => hBdisj i j hij,
      fun i j => (hF.disjoint_A_B).mono (hAsub i) (hBsub j), fun i => ?_, fun i => ?_,
      hF.disjoint_A₀_B₀, fun v => ?_, ?_⟩
    · exact (disjoint_union_right.mpr ⟨hF.disjoint_A_A₀, hF.disjoint_A_B₀⟩).mono_left (hAsub i)
    · exact (disjoint_union_right.mpr ⟨hF.disjoint_A₀_B.symm, hF.disjoint_B_B₀⟩).mono_left
        (hBsub i)
    · rcases hF.cover v with h | h | h | h
      · obtain ⟨i, hi⟩ := hAcov v h; exact Or.inr (Or.inr ⟨i, Or.inl hi⟩)
      · exact Or.inl h
      · obtain ⟨i, hi⟩ := hBcov v h; exact Or.inr (Or.inr ⟨i, Or.inr hi⟩)
      · exact Or.inr (Or.inl h)
    · have := card_union_le A₀ B₀
      have h' : (#(A₀ ∪ B₀) : ℝ) ≤ #A₀ + #B₀ := by exact_mod_cast this
      push_cast at hexc
      linarith
  -- constants
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hε'le : ε' ≤ ε₁ := by
    rw [hε', div_le_iff₀ (by positivity)]
    nlinarith
  have eps_mono : ∀ y : ℝ, 0 ≤ y → ε' * y / K ≤ ε₁ * y / K := fun y hy =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hε'le hy) hKR.le
  have hR10 : R1 0 = A₀ := by simp [R1]
  have hR11 : R1 1 = B₀ := by simp [R1]
  have hR12 : R1 2 = B := by simp [R1]
  have hR2A₀ : R2 ⟨K, by omega⟩ = A₀ := by simp [R2]
  have hR2B₀ : R2 ⟨K + 1, by omega⟩ = B₀ := by simp [R2]
  have hR2A : ∀ i : Fin K, R2 ⟨i.val, by omega⟩ = Acl i := by
    intro i; simp [R2]
  have hout : ∀ x, x ∉ A → x ∉ B → ∀ T : Finset V, ∀ y ∈ T,
      ¬ ((x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) := fun x hxA hxB _ _ _ h =>
    h.elim (fun h => hxA h.1) (fun h => hxB h.1)
  have hA₀out : ∀ x ∈ A₀, x ∉ A ∧ x ∉ B := fun x hx =>
    ⟨fun h => Finset.disjoint_left.mp hF.disjoint_A_A₀ h hx,
      fun h => Finset.disjoint_left.mp hF.disjoint_A₀_B hx h⟩
  have hB₀out : ∀ x ∈ B₀, x ∉ A ∧ x ∉ B := fun x hx =>
    ⟨fun h => Finset.disjoint_left.mp hF.disjoint_A_B₀ h hx,
      fun h => Finset.disjoint_left.mp hF.disjoint_B_B₀ h hx⟩
  have hm : (K : ℝ) * m ≤ n / 2 := by
    have : ((2 * #A : ℕ) : ℝ) ≤ n := by exact_mod_cast h2A
    rw [hAm] at this; push_cast at this; linarith
  refine ⟨Acl, Bcl, hAU, hBU, hpart, ?_, ?_, hAdeg, hBdeg⟩
  · -- the scheme `G[A] + G[B]`
    refine ⟨hpart, fun u v h => ?_, fun i v hv => ?_, fun i v hv => ?_⟩
    · rw [hAU, hBU]; exact h.2
    · rw [hAU] at hv
      rw [neighboursIn_sideGraph G (hAsub i) hv]
      have hdeg : (G.degree v : ℝ) ≤ neighboursIn G A v + #A₀ + neighboursIn G (B₀ ∪ B) v := by
        have h1 := degree_eq_add G A v
        have h2 : neighboursIn G Aᶜ v ≤ neighboursIn G A₀ v + neighboursIn G (B₀ ∪ B) v :=
          (neighboursIn_mono G (fun y hy => by
            simp only [mem_compl] at hy
            rcases hF.cover y with h | h | h | h
            · exact absurd h hy
            · exact mem_union_left _ h
            · exact mem_union_right _ (mem_union_right _ h)
            · exact mem_union_right _ (mem_union_left _ h)) v).trans
            (neighboursIn_union_le G A₀ (B₀ ∪ B) v)
        have h3 := DenseHamDecomp.neighboursIn_le_card G A₀ v
        have : G.degree v ≤ neighboursIn G A v + #A₀ + neighboursIn G (B₀ ∪ B) v := by omega
        exact_mod_cast this
      exact sch3_bound (nA := (neighboursIn G A v : ℝ)) hKR (Nat.cast_nonneg m) hm
        (by linarith [(abs_le.mp (hAdeg v i)).1])
        (by linarith [hδ v, hF.few_A v hv]) hμ (Nat.cast_nonneg _)
    · rw [hBU] at hv
      have hside : neighboursIn (sideGraph G A B) (Bcl i) v = neighboursIn G (Bcl i) v := by
        unfold neighboursIn
        congr 1
        ext y
        simp only [mem_filter, SimpleGraph.mem_neighborFinset, sideGraph_adj]
        constructor
        · rintro ⟨⟨h, _⟩, hy⟩; exact ⟨h, hy⟩
        · rintro ⟨h, hy⟩; exact ⟨⟨h, Or.inr ⟨hv, hBsub i hy⟩⟩, hy⟩
      rw [hside]
      have hdeg : (G.degree v : ℝ) ≤ neighboursIn G B v + #B₀ + neighboursIn G (A₀ ∪ A) v := by
        have h1 := degree_eq_add G B v
        have h2 : neighboursIn G Bᶜ v ≤ neighboursIn G B₀ v + neighboursIn G (A₀ ∪ A) v :=
          (neighboursIn_mono G (fun y hy => by
            simp only [mem_compl] at hy
            rcases hF.cover y with h | h | h | h
            · exact mem_union_right _ (mem_union_right _ h)
            · exact mem_union_right _ (mem_union_left _ h)
            · exact absurd h hy
            · exact mem_union_left _ h) v).trans
            (neighboursIn_union_le G B₀ (A₀ ∪ A) v)
        have h3 := DenseHamDecomp.neighboursIn_le_card G B₀ v
        have : G.degree v ≤ neighboursIn G B v + #B₀ + neighboursIn G (A₀ ∪ A) v := by omega
        exact_mod_cast this
      exact sch3_bound (nA := (neighboursIn G B v : ℝ)) hKR (Nat.cast_nonneg m) hm
        (by linarith [(abs_le.mp (hBdeg v i)).1])
        (by linarith [hδ v, hF.few_B v hv]) hμ (Nat.cast_nonneg _)
  · -- the exceptional scheme `G - G[A] - G[B]`
    refine ⟨hpart, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v h
      rw [hAU]
      exact fun hh => ((crossGraph_adj G A B u v).mp h).2 (Or.inl hh)
    · intro u v h
      rw [hBU]
      exact fun hh => ((crossGraph_adj G A B u v).mp h).2 (Or.inr hh)
    · intro v hv
      rw [hAU] at hv
      rw [hBU]
      exact lt_of_le_of_lt (Nat.cast_le.mpr (neighboursIn_crossGraph_le G v)) (hF.few_A v hv)
    · intro v hv
      rw [hBU] at hv
      rw [hAU]
      exact lt_of_le_of_lt (Nat.cast_le.mpr (neighboursIn_crossGraph_le G v)) (hF.few_B v hv)
    · intro v i
      rw [hAU]
      by_cases hv : v ∈ A
      · rw [neighboursIn_crossGraph_eq_zero G (hAsub i) hv,
          neighboursIn_crossGraph_eq_zero G subset_rfl hv]
        simp only [Nat.cast_zero, zero_div, sub_zero, abs_zero]
        positivity
      · have hs : ∀ T : Finset V, T ⊆ A → ∀ y ∈ T, ¬ ((v ∈ A ∧ y ∈ A) ∨ (v ∈ B ∧ y ∈ B)) :=
          fun T hT y hy h => h.elim (fun h => hv h.1)
            (fun h => Finset.disjoint_left.mp hF.disjoint_A_B (hT hy) h.2)
        rw [neighboursIn_crossGraph G (hs _ (hAsub i)), neighboursIn_crossGraph G (hs _ subset_rfl)]
        exact (hAdeg v i).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hε₀₁ hn0) hKR.le)
    · intro v i
      rw [hBU]
      by_cases hv : v ∈ B
      · rw [neighboursIn_crossGraph_eq_zero' G (hBsub i) hv,
          neighboursIn_crossGraph_eq_zero' G subset_rfl hv]
        simp only [Nat.cast_zero, zero_div, sub_zero, abs_zero]
        positivity
      · have hs : ∀ T : Finset V, T ⊆ B → ∀ y ∈ T, ¬ ((v ∈ A ∧ y ∈ A) ∨ (v ∈ B ∧ y ∈ B)) :=
          fun T hT y hy h => h.elim
            (fun h => Finset.disjoint_left.mp hF.disjoint_A_B h.2 (hT hy)) (fun h => hv h.1)
        rw [neighboursIn_crossGraph G (hs _ (hBsub i)), neighboursIn_crossGraph G (hs _ subset_rfl)]
        exact (hBdeg v i).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hε₀₁ hn0) hKR.le)
    · intro i
      rw [hAU, pairs_crossGraph G fun x hx => hout x (hA₀out x hx).1 (hA₀out x hx).2 _,
        pairs_crossGraph G fun x hx => hout x (hA₀out x hx).1 (hA₀out x hx).2 _,
        card_pairs_comm G A₀ (Acl i), card_pairs_comm G A₀ A]
      have h := hApairs i 0
      rw [hR10] at h
      exact h.trans (eps_mono _ (le_max_of_le_left hn0))
    · intro i
      rw [hAU, pairs_crossGraph G fun x hx => hout x (hB₀out x hx).1 (hB₀out x hx).2 _,
        pairs_crossGraph G fun x hx => hout x (hB₀out x hx).1 (hB₀out x hx).2 _,
        card_pairs_comm G B₀ (Acl i), card_pairs_comm G B₀ A]
      have h := hApairs i 1
      rw [hR11] at h
      exact h.trans (eps_mono _ (le_max_of_le_left hn0))
    · intro i
      rw [hBU, pairs_crossGraph G fun x hx => hout x (hA₀out x hx).1 (hA₀out x hx).2 _,
        pairs_crossGraph G fun x hx => hout x (hA₀out x hx).1 (hA₀out x hx).2 _,
        card_pairs_comm G A₀ (Bcl i), card_pairs_comm G A₀ B]
      have h := hBpairs i ⟨K, by omega⟩
      rw [hR2A₀] at h
      exact h.trans (eps_mono _ (le_max_of_le_left hn0))
    · intro i
      rw [hBU, pairs_crossGraph G fun x hx => hout x (hB₀out x hx).1 (hB₀out x hx).2 _,
        pairs_crossGraph G fun x hx => hout x (hB₀out x hx).1 (hB₀out x hx).2 _,
        card_pairs_comm G B₀ (Bcl i), card_pairs_comm G B₀ B]
      have h := hBpairs i ⟨K + 1, by omega⟩
      rw [hR2B₀] at h
      exact h.trans (eps_mono _ (le_max_of_le_left hn0))
    · intro i i'
      have hAB' : ∀ S T : Finset V, S ⊆ A → T ⊆ B → ∀ x ∈ S, ∀ y ∈ T,
          ¬ ((x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) := fun S T hS hT x hx y hy h =>
        h.elim (fun h => Finset.disjoint_left.mp hF.disjoint_A_B h.2 (hT hy))
          (fun h => Finset.disjoint_left.mp hF.disjoint_A_B (hS hx) h.1)
      rw [hAU, hBU, pairs_crossGraph G (hAB' _ _ (hAsub i) (hBsub i')),
        pairs_crossGraph G (hAB' _ _ subset_rfl subset_rfl)]
      have h1 := hBpairs i' ⟨i.val, by omega⟩
      rw [hR2A i, card_pairs_comm G (Bcl i') (Acl i), card_pairs_comm G B (Acl i)] at h1
      have h2 := hApairs i 2
      rw [hR12] at h2
      set a : ℝ := (#(pairs G (Acl i) (Bcl i')) : ℝ)
      set b : ℝ := (#(pairs G (Acl i) B) : ℝ)
      set c : ℝ := (#(pairs G A B) : ℝ)
      set M : ℝ := max (n : ℝ) c
      have hbc : b ≤ c := by
        have : pairs G (Acl i) B ⊆ pairs G A B := fun p hp => by
          simp only [pairs, mem_filter, mem_univ, true_and] at hp ⊢
          exact ⟨hAsub i hp.1, hp.2⟩
        show ((#(pairs G (Acl i) B) : ℕ) : ℝ) ≤ ((#(pairs G A B) : ℕ) : ℝ)
        exact_mod_cast card_le_card this
      have hM0 : 0 ≤ M := le_max_of_le_left hn0
      have hMb : max (n : ℝ) b ≤ M := max_le_max le_rfl hbc
      have hε'0' : 0 ≤ ε' := hε'0.le
      have hX : |a - b / K| ≤ ε' * M / K :=
        h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMb hε'0') hKR.le)
      have hY : |(b - c / K) / K| ≤ ε' * M / K / K := by
        rw [abs_div, abs_of_pos hKR]
        exact div_le_div_of_nonneg_right h2 hKR.le
      have e3 : a - c / (K : ℝ) ^ 2 = (a - b / K) + (b - c / K) / K := by
        field_simp
        ring
      have hsum : ε' * M / K + ε' * M / K / K ≤ ε₁ * M / (K : ℝ) ^ 2 := by
        have hεM : 0 ≤ ε₁ * M := mul_nonneg hε₁.le hM0
        have e4 : ε' * M / K + ε' * M / K / K = ε₁ * M / (K : ℝ) ^ 2 * (1 / 2 + 1 / (2 * K)) := by
          rw [hε']
          field_simp
        rw [e4]
        have : 1 / 2 + 1 / (2 * (K : ℝ)) ≤ 1 := by
          rw [div_add_div _ _ (by norm_num) (by positivity), div_le_one (by positivity)]
          nlinarith
        exact mul_le_of_le_one_right (div_nonneg hεM (by positivity)) this
      rw [e3]
      have hXa := abs_le.mp hX
      have hYa := abs_le.mp hY
      rw [abs_le]
      constructor <;> linarith

end CKLOT
