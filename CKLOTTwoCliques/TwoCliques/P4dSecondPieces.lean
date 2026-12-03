/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dStep6b
public import CKLOTTwoCliques.TwoCliques.P4dStep7
public import CKLOTTwoCliques.TwoCliques.P4dStep8a
public import CKLOTTwoCliques.TwoCliques.P4dFullSys
public import CKLOTTwoCliques.TwoCliques.P4dGrob
public import CKLOTTwoCliques.TwoCliques.P4dSecondIn

@[expose] public section

/-!
# P4d, Steps 6–7: the cycles of the second application

`exists_second_pieces`: from the full output `FullSysSpec` of the second application of
Lemmas 2.7.3–2.7.5 (`K₂ = 2K' + 1` clusters, `L` systems per pair, the last `r` of them
non-localized) in `G₄ = G − G₀'`, Lemma 2.6.2 (`exists_h2`) turns the `K₂² r` non-localized
systems into cycles `H₂`, and Lemma 2.5.4 (`exists_h3`, in `G₅ = G₄ − H₂`) the `K₂² (L − r)`
localized ones. The result is a family of pieces indexed by
`(Fin K₂ × Fin K₂ × Fin r) ⊕ (Fin K₂ × Fin K₂ × Fin (L − r))` with the properties `PiecesSpec`
required by Step 8 (`p4d_step8`).

The cluster degrees asked for `G₄` carry the loss `2 K₂² r` caused by `H₂`
(`deg_{H₂} = 2 K₂² r` on the sides).
-/

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

universe u

/-- The properties of the pieces `c : ι` used by Step 8 (`p4d_step8`). -/
def PiecesSpec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (G₄ : SimpleGraph V) (D : ℕ) (A A₀ B B₀ : Finset V) {ι : Type*} (ham : ι → Prop)
    (T TA TB : ι → List V) (E : ι → V → V → Prop) : Prop :=
  (∀ c, ham c → (T c).Nodup ∧ ∀ v, v ∈ T c) ∧
  (∀ c, ¬ ham c → (TA c).Nodup ∧ (∀ v, v ∈ TA c ↔ v ∈ A ∪ A₀) ∧
    (TB c).Nodup ∧ (∀ v, v ∈ TB c ↔ v ∈ B ∪ B₀)) ∧
  (∀ c, ham c → ∀ u v, E c u v ↔ CycAdj (T c) u v) ∧
  (∀ c, ¬ ham c → ∀ u v, E c u v ↔ CycAdj (TA c) u v ∨ CycAdj (TB c) u v) ∧
  (∀ c u v, E c u v → E c v u) ∧ (∀ c u v, E c u v → G₄.Adj u v) ∧
  (∀ c c' u v, c ≠ c' → E c u v → ¬ E c' u v) ∧
  (∀ u v, G₄.Adj u v → ¬ ((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) → ∃ c, E c u v) ∧
  (∀ c, ¬ ham c → #(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D) ∧
  (#(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D → ∀ c, ham c →
    #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => E c p.1 p.2) ≤ 2)

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A chain whose consecutive pairs satisfy `R'` whenever they are `R`-related path edges. -/
theorem p4d_isChain_of_edges {R R' : V → V → Prop} :
    ∀ {l : List V}, l.IsChain R → (∀ a b, R a b → s(a, b) ∈ pathEdges l → R' a b) →
      l.IsChain R'
  | [], _, _ => List.IsChain.nil
  | [_], _, _ => List.IsChain.singleton _
  | a :: b :: l, hc, h => by
    rw [List.isChain_cons_cons] at hc ⊢
    refine ⟨h a b hc.1 (by simp [pathEdges]), p4d_isChain_of_edges hc.2 fun x y hxy he => ?_⟩
    exact h x y hxy (by simp only [pathEdges, List.mem_cons]; exact Or.inr he)

/-- A path of a system whose `R`-edges are `R'`-edges follows `R'`. -/
theorem p4d_link_of_edges {R R' : V → V → Prop} {J : ExcSys V} {q : JPath V} (hq : q ∈ J.paths)
    (hl : Link R q.src q.inner q.tgt) (h : ∀ a b, R a b → s(a, b) ∈ J.edges → R' a b) :
    Link R' q.src q.inner q.tgt :=
  p4d_isChain_of_edges hl fun a b hab he =>
    h a b hab (ExcSys.mem_edges.mpr ⟨q, hq, he⟩)

end Helpers

set_option maxHeartbeats 8000000 in
/-- **Steps 6–7: the cycles of the second application** (see the module docstring). -/
theorem exists_second_pieces (K' : ℕ) (hK' : 2 ≤ K') (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1 / 16) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (G₀' G₄ : SimpleGraph V) (D : ℕ) (A A₀ B B₀ : Finset V)
      (Acl Bcl : Fin (2 * K' + 1) → Finset V) (m L r Lℓ r' : ℕ) (ε₀ θ ρ μ₀ : ℝ) (w₁ w₂ : V)
      (J : Fin (2 * K' + 1) → Fin (2 * K' + 1) → ℕ → ExcSys V),
      N ≤ m → IsKMPartition (2 * K' + 1) m ε₀ A₀ B₀ Acl Bcl →
      clusterUnion Acl = A → clusterUnion Bcl = B →
      (∀ u v, G₄.Adj u v ↔ G.Adj u v ∧ ¬ G₀'.Adj u v) →
      FullSysSpec G G₀' D A A₀ B B₀ Acl Bcl ε₀ L r 0 w₁ w₂ J → r ≤ L →
      (∀ v ∈ A, (4/5 : ℝ) * #A ≤ #(A.filter (G₄.Adj v ·))) →
      (∀ v ∈ B, (4/5 : ℝ) * #B ≤ #(B.filter (G₄.Adj v ·))) →
      40 * ((2 * K' + 1) * ((2 * K' + 1) * r)) ≤ #A →
      40 * ((2 * K' + 1) * ((2 * K' + 1) * r)) ≤ #B →
      √ε₀ * Fintype.card V / 2 + #(A₀ ∪ B₀) ≤ (1/4000 : ℝ)^4 * #A →
      √ε₀ * Fintype.card V / 2 + #(A₀ ∪ B₀) ≤ (1/4000 : ℝ)^4 * #B →
      (∀ a b, a ≠ b → ∀ v ∈ Acl a,
        (1 - μ₀ - θ) * m + 2 * ((2 * K' + 1) * ((2 * K' + 1) * r)) ≤
          (#((Acl b).filter (G₄.Adj v ·)) : ℝ) ∧
        (#((Acl b).filter (G₄.Adj v ·)) : ℝ) ≤ (1 - μ₀ + θ) * m) →
      (∀ a b, a ≠ b → ∀ v ∈ Bcl a,
        (1 - μ₀ - θ) * m + 2 * ((2 * K' + 1) * ((2 * K' + 1) * r)) ≤
          (#((Bcl b).filter (G₄.Adj v ·)) : ℝ) ∧
        (#((Bcl b).filter (G₄.Adj v ·)) : ℝ) ≤ (1 - μ₀ + θ) * m) →
      √ε₀ * Fintype.card V / 2 + #(A₀ ∪ B₀) ≤ Lℓ →
      (2 * K' + 1) * (L - r) / K' + 2 * (2 * K' + 1) ≤ r' * (m / Lℓ) →
      0 ≤ θ → 0 ≤ μ₀ → μ₀ + θ + ((K' * r' : ℕ) : ℝ) / m ≤ (1 / 10240) ^ 2 / 4 →
      (((2 * K' + 1) * (L - r) / K' + 2 * (2 * K' + 1) : ℕ) : ℝ) ≤
        (1 / 10240) ^ 2 * p * m / 4 →
      ((2 * Lℓ : ℕ) : ℝ) ≤ m / 16 →
      θ + 2 * p + (2 * (((2 * K' + 1) * (L - r) / K' + 2 * (2 * K' + 1) : ℕ) : ℝ) + 2) / m ≤
        ρ / 8 →
      ρ ≤ 1 / 8 →
      (((2 * K' + 1) * ((2 * K' + 1) * (L - r) / K' + 2) : ℕ) : ℝ) ≤
        (1 - μ₀ - ((K' * r' : ℕ) : ℝ) / m - ρ) * m →
      256 / p ^ 2 ≤ m →
      √ε₀ * Fintype.card V / 2 ≤ (p ^ 3 * (1 / 10240) / 32768) ^ 3 * m →
      ∃ (ham : (Fin (2 * K' + 1) × Fin (2 * K' + 1) × Fin r) ⊕
            (Fin (2 * K' + 1) × Fin (2 * K' + 1) × Fin (L - r)) → Prop)
        (T TA TB : (Fin (2 * K' + 1) × Fin (2 * K' + 1) × Fin r) ⊕
            (Fin (2 * K' + 1) × Fin (2 * K' + 1) × Fin (L - r)) → List V)
        (E : (Fin (2 * K' + 1) × Fin (2 * K' + 1) × Fin r) ⊕
            (Fin (2 * K' + 1) × Fin (2 * K' + 1) × Fin (L - r)) → V → V → Prop),
        PiecesSpec G G₄ D A A₀ B B₀ ham T TA TB E := by
  obtain ⟨N₂, hN₂⟩ := exists_h2.{u}
  obtain ⟨N₃, hN₃⟩ := exists_h3.{u} K' hK' p hp hp1
  refine ⟨max N₂ N₃ + 3, ?_⟩
  intro V _ _ G _ G₀' G₄ D A A₀ B B₀ Acl Bcl m L r Lℓ r' ε₀ θ ρ μ₀ w₁ w₂ J hNm hKM hAcl hBcl
    hG₄ hspec hrL hdA hdB hqA hqB hsA hsB hdegA hdegB hLℓ hPr hθ hμ₀ hθr hPε hLm hρ hρ8 hq hm
    hlen
  obtain ⟨-, hJs, hloc, hdisj, hcov, -⟩ := hspec
  obtain ⟨hAB, hA0, hB0, h0⟩ := p4d_partition_disjoint hKM
  rw [hAcl, hBcl] at hAB
  rw [hAcl] at hA0
  rw [hBcl] at hB0
  have hcardA : #A = (2 * K' + 1) * m := by rw [← hAcl]; exact (p4d_card_clusterUnion hKM).1
  have hcardB : #B = (2 * K' + 1) * m := by rw [← hBcl]; exact (p4d_card_clusterUnion hKM).2
  have hmA : m ≤ #A := by rw [hcardA]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hmB : m ≤ #B := by rw [hcardB]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hall : ∀ v, v ∈ A ∪ B ∪ (A₀ ∪ B₀) := by
    intro v
    rcases hKM.cover v with h | h | ⟨i, h | h⟩
    · exact mem_union_right _ (mem_union_left _ h)
    · exact mem_union_right _ (mem_union_right _ h)
    · exact mem_union_left _ (mem_union_left _ (hAcl ▸ mem_clusterUnion.mpr ⟨i, h⟩))
    · exact mem_union_left _ (mem_union_right _ (hBcl ▸ mem_clusterUnion.mpr ⟨i, h⟩))
  have hST : Disjoint (A₀ ∪ A) (B₀ ∪ B) := by
    rw [disjoint_left]
    intro v hv hv'
    simp only [mem_union] at hv hv'
    rcases hv with h | h <;> rcases hv' with h' | h'
    · exact disjoint_left.mp h0 h h'
    · exact disjoint_left.mp hB0 h' (mem_union_left _ h)
    · exact disjoint_left.mp hA0 h (mem_union_right _ h')
    · exact disjoint_left.mp hAB h h'
  have hA3 : 3 ≤ #A := by omega
  have hB3 : 3 ≤ #B := by omega
  -- cross edges of `G₄` are the edges of `crossGraph (G \ G₀') A B`
  have hcrossG₄ : ∀ u v, (crossGraph (G \ G₀') A B).Adj u v → G₄.Adj u v := by
    intro u v h
    rw [crossGraph_adj, SimpleGraph.sdiff_adj] at h
    exact (hG₄ u v).mpr h.1
  have hJside : ∀ i i', ∀ s < L, ∀ a b, s(a, b) ∈ (J i i' s).edges →
      ¬ ((a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B)) := by
    intro i i' s hs a b he
    exact (p4d_adj_of_mem_edges (hJs i i' s hs).2 he).2
  -- the length of the systems
  have hℓ : ∀ i i', ∀ s < L, ((J i i' s).ℓ : ℝ) ≤ √ε₀ * Fintype.card V / 2 := by
    intro i i' s hs
    rcases (hJs i i' s hs).1 with ⟨h, -, -⟩ | ⟨-, h, -⟩
    · have h2 := h.es3
      push_cast at h2
      linarith
    · rw [h.no_ab]
      push_cast
      have : 0 ≤ √ε₀ * Fintype.card V := by positivity
      linarith
  have hcovJ : ∀ i i', ∀ s < L, IsExcCover A A₀ B B₀ (J i i' s) := by
    intro i i' s hs
    rcases (hJs i i' s hs).1 with ⟨h, -, -⟩ | ⟨-, h, -⟩
    · exact h.toIsExcCover
    · exact h.toIsExcCover
  -- Step 6: Lemma 2.6.2 on the non-localized systems
  obtain ⟨T₂, TA₂, TB₂, E₂, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
    hN₂ G₄ A A₀ B B₀ J L r ε₀ (by have := le_max_left N₂ N₃; omega)
      (by have := le_max_left N₂ N₃; omega) hAB hA0 hB0 h0 hrL hdA hdB hqA hqB hsA hsB
      (fun i i' s hs => (hJs i i' s hs).1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2.1))
      (fun i i' s hs q hq => ((hJs i i' s hs).2 q hq).mono fun a b h => hcrossG₄ a b h)
      hdisj
  have hlt : ∀ x : Fin (2 * K' + 1) × Fin (2 * K' + 1) × Fin r, L - r + (x.2.2 : ℕ) < L :=
    fun x => by have := x.2.2.isLt; omega
  -- `H₂` and `G₅ = G₄ - H₂`
  obtain ⟨G₅, hG₅⟩ : ∃ G₅ : SimpleGraph V, ∀ u v, G₅.Adj u v ↔ G₄.Adj u v ∧ ¬ ∃ x, E₂ x u v :=
    ⟨{ Adj := fun u v => G₄.Adj u v ∧ ¬ ∃ x, E₂ x u v
       symm := ⟨fun u v h => ⟨h.1.symm, fun ⟨x, hx⟩ => h.2 ⟨x, a4 x v u hx⟩⟩⟩
       loopless := ⟨fun u h => G₄.loopless.irrefl u h.1⟩ }, fun u v => Iff.rfl⟩
  -- an edge of a localized system is not an edge of `H₂`
  have hnotH₂ : ∀ i i', ∀ s < L - r, ∀ a b, s(a, b) ∈ (J i i' s).edges → ¬ ∃ x, E₂ x a b := by
    intro i i' s hs a b he ⟨x, hx⟩
    rcases a6 x a b hx with h | h | h
    · exact hJside i i' s (by omega) a b he (Or.inl h)
    · exact hJside i i' s (by omega) a b he (Or.inr h)
    · have hne : (i, i', s) ≠ (x.1, x.2.1, L - r + (x.2.2 : ℕ)) := by
        intro h'
        simp only [Prod.mk.injEq] at h'
        omega
      exact hdisj i i' x.1 x.2.1 s (by omega) _ (hlt x) hne _ he h
  -- two edges of `H₂` per piece at side vertices
  have hT₂all : ∀ x, 0 < (J x.1 x.2.1 (L - r + x.2.2)).ℓ → (T₂ x).Nodup ∧ ∀ v, v ∈ T₂ x :=
    fun x hx => ⟨(a1 x hx).1, fun v => ((a1 x hx).2.1 v).mpr (hall v)⟩
  have hTAB₂ : ∀ x, ¬ 0 < (J x.1 x.2.1 (L - r + x.2.2)).ℓ → (TA₂ x).Nodup ∧
      (∀ v, v ∈ TA₂ x ↔ v ∈ A ∪ A₀) ∧ (TB₂ x).Nodup ∧ (∀ v, v ∈ TB₂ x ↔ v ∈ B ∪ B₀) :=
    fun x hx => by
      obtain ⟨h1, h2, -, h4, h5, -⟩ := a2 x (by omega)
      exact ⟨h1, h2, h4, h5⟩
  have hH₂deg : ∀ v ∈ A ∪ B, #(univ.filter fun u => ∃ x, E₂ x v u) =
      2 * ((2 * K' + 1) * ((2 * K' + 1) * r)) := by
    intro v hv
    rw [p4d_card_union_pieces E₂ v (fun x => p4d_two_nbrs hAB hA0 hB0 hA3 hB3 (hT₂all x)
      (hTAB₂ x) (a8 x) (fun hx => a9 x (by omega)) hv) (fun x y u hne => a5 x y v u hne)]
    simp [Fintype.card_prod, Fintype.card_fin]
  -- the cluster degrees of `G₅`
  have hdeg5 : ∀ (C : Finset V) (v : V), v ∈ A ∪ B →
      (#(C.filter (G₄.Adj v ·)) : ℝ) - 2 * ((2 * K' + 1) * ((2 * K' + 1) * r)) ≤
        #(C.filter (G₅.Adj v ·)) ∧ (#(C.filter (G₅.Adj v ·)) : ℝ) ≤ #(C.filter (G₄.Adj v ·)) := by
    intro C v hv
    have hsub1 : C.filter (G₅.Adj v ·) ⊆ C.filter (G₄.Adj v ·) := fun u hu => by
      simp only [mem_filter] at hu ⊢; exact ⟨hu.1, ((hG₅ v u).mp hu.2).1⟩
    have hsub2 : C.filter (G₄.Adj v ·) ⊆
        C.filter (G₅.Adj v ·) ∪ univ.filter fun u => ∃ x, E₂ x v u := fun u hu => by
      simp only [mem_filter, mem_union, mem_univ, true_and] at hu ⊢
      by_cases h : ∃ x, E₂ x v u
      · exact Or.inr h
      · exact Or.inl ⟨hu.1, (hG₅ v u).mpr ⟨hu.2, h⟩⟩
    have h1 := card_le_card hsub1
    have h2 := (card_le_card hsub2).trans (card_union_le _ _)
    rw [hH₂deg v hv] at h2
    constructor
    · have : (#(C.filter (G₄.Adj v ·)) : ℝ) ≤ #(C.filter (G₅.Adj v ·)) +
          ((2 * ((2 * K' + 1) * ((2 * K' + 1) * r)) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at this
      linarith
    · exact_mod_cast h1
  have hAclA : ∀ a, Acl a ⊆ A := fun a v hv => by
    rw [← hAcl]; exact mem_clusterUnion.mpr ⟨a, hv⟩
  have hBclB : ∀ a, Bcl a ⊆ B := fun a v hv => by
    rw [← hBcl]; exact mem_clusterUnion.mpr ⟨a, hv⟩
  -- Step 7: Lemma 2.5.4 on the localized systems
  obtain ⟨T₃, TA₃, TB₃, E₃, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ :=
    hN₃ G₅ m (L - r) Lℓ r' ε₀ θ ρ μ₀ A₀ B₀ Acl Bcl J (by have := le_max_right N₂ N₃; omega) hKM
      (fun a b hab v hv => by
        obtain ⟨h1, h2⟩ := hdegA a b hab v hv
        obtain ⟨h3, h4⟩ := hdeg5 (Acl b) v (mem_union_left _ (hAclA a hv))
        exact ⟨by linarith, by linarith⟩)
      (fun a b hab v hv => by
        obtain ⟨h1, h2⟩ := hdegB a b hab v hv
        obtain ⟨h3, h4⟩ := hdeg5 (Bcl b) v (mem_union_right _ (hBclB a hv))
        exact ⟨by linarith, by linarith⟩)
      (fun i i' s hs => by
        rw [hAcl, hBcl]
        refine ⟨hcovJ i i' s (by omega), hloc i i' s hs, ?_⟩
        rcases (hJs i i' s (by omega)).1 with ⟨h, -, -⟩ | ⟨-, h, -⟩
        · exact Or.inl h.pos
        · exact Or.inr h)
      (fun i i' s hs q hq => p4d_link_of_edges hq ((hJs i i' s (by omega)).2 q hq)
        fun a b hab he => (hG₅ a b).mpr ⟨hcrossG₄ a b hab, hnotH₂ i i' s hs a b he⟩)
      (fun i i' j j' s hs s' hs' hne => hdisj i i' j j' s (by omega) s' (by omega) hne)
      (fun i i' s hs => by
        have h1 := hℓ i i' s (by omega)
        have h2 : ((J i i' s).na : ℝ) ≤ #(A₀ ∪ B₀) := by
          exact_mod_cast (hcovJ i i' s (by omega)).na_le
        have h3 : ((J i i' s).nb : ℝ) ≤ #(A₀ ∪ B₀) := by
          exact_mod_cast (hcovJ i i' s (by omega)).nb_le
        constructor
        · have : (((J i i' s).ℓ + (J i i' s).na : ℕ) : ℝ) ≤ Lℓ := by push_cast; linarith
          exact_mod_cast this
        · have : (((J i i' s).ℓ + (J i i' s).nb : ℕ) : ℝ) ≤ Lℓ := by push_cast; linarith
          exact_mod_cast this)
      hPr hθ hμ₀ hθr hPε hLm hρ hρ8 hq hm
      (fun i i' s hs => (hℓ i i' s (by omega)).trans hlen)
  -- the family
  have hlt3 : ∀ y : Fin (2 * K' + 1) × Fin (2 * K' + 1) × Fin (L - r), (y.2.2 : ℕ) < L :=
    fun y => by have := y.2.2.isLt; omega
  refine ⟨Sum.elim (fun x => 0 < (J x.1 x.2.1 (L - r + x.2.2)).ℓ)
      (fun y => 0 < (J y.1 y.2.1 y.2.2).ℓ), Sum.elim T₂ T₃, Sum.elim TA₂ TA₃,
      Sum.elim TB₂ TB₃, Sum.elim E₂ E₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (x | y) h
    · exact hT₂all x h
    · obtain ⟨h1, h2, -⟩ := b1 y h; exact ⟨h1, h2⟩
  · rintro (x | y) h
    · exact hTAB₂ x h
    · obtain ⟨h1, h2, -, h4, h5, -⟩ := b2 y (by simp only [Sum.elim_inr] at h; omega)
      rw [hAcl] at h2; rw [hBcl] at h5
      exact ⟨h1, h2, h4, h5⟩
  · rintro (x | y) h
    · exact a8 x h
    · exact b8 y h
  · rintro (x | y) h
    · exact a9 x (by simp only [Sum.elim_inl] at h; omega)
    · exact b9 y (by simp only [Sum.elim_inr] at h; omega)
  · rintro (x | y) u v h
    · exact a4 x u v h
    · exact b4 y u v h
  · rintro (x | y) u v h
    · exact a3 x u v h
    · exact ((hG₅ u v).mp (b3 y u v h)).1
  · rintro (x | y) (x' | y') u v hne h1 h2
    · exact a5 x x' u v (fun h => hne (congrArg Sum.inl h)) h1 h2
    · exact ((hG₅ u v).mp (b3 y' u v h2)).2 ⟨x, h1⟩
    · exact ((hG₅ u v).mp (b3 y u v h1)).2 ⟨x', h2⟩
    · exact b5 y y' u v (fun h => hne (congrArg Sum.inr h)) h1 h2
  · intro u v h4 hs
    have hc : (crossGraph (G \ G₀') A B).Adj u v := by
      rw [crossGraph_adj, SimpleGraph.sdiff_adj]
      exact ⟨(hG₄ u v).mp h4, hs⟩
    obtain ⟨i, i', s, hs', he⟩ := hcov u v hc
    by_cases hsr : L - r ≤ s
    · refine ⟨Sum.inl (i, i', ⟨s - (L - r), by omega⟩), a7 _ u v h4 ?_⟩
      have : L - r + (s - (L - r)) = s := by omega
      simp only [this]
      exact he
    · refine ⟨Sum.inr (i, i', ⟨s, by omega⟩), b7 _ u v ?_ he⟩
      exact (hG₅ u v).mpr ⟨h4, hnotH₂ i i' s (by omega) u v he⟩
  · rintro (x | y) h
    · rcases (hJs _ _ _ (hlt x)).1 with ⟨hh, -, -⟩ | ⟨he, -, -⟩
      · exact absurd hh.pos h
      · exact he
    · rcases (hJs _ _ _ (hlt3 y)).1 with ⟨hh, -, -⟩ | ⟨he, -, -⟩
      · exact absurd hh.pos h
      · exact he
  · intro hD c hc
    rcases c with x | y
    · rcases (hJs _ _ _ (hlt x)).1 with ⟨-, -, hcr⟩ | ⟨-, hm, -⟩
      · exact p4d_cross_le_two G hST subset_union_right subset_union_right (hcr hD)
          fun u v h => a6 x u v h
      · exact absurd hm.no_ab (by simp only [Sum.elim_inl] at hc; omega)
    · rcases (hJs _ _ _ (hlt3 y)).1 with ⟨-, -, hcr⟩ | ⟨-, hm, -⟩
      · refine p4d_cross_le_two G hST subset_union_right subset_union_right (hcr hD)
          fun u v h => ?_
        have := b6 y u v h
        rw [hAcl, hBcl] at this
        exact this
      · exact absurd hm.no_ab (by simp only [Sum.elim_inr] at hc; omega)

end CKLOT
