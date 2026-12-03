/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.BridgeMES

@[expose] public section

/-!
# Lemma 2.6.2(iii): extending matching exceptional systems

Every matching exceptional system `J s` of a small family of edge-disjoint systems is extended to
a Hamilton cycle `TA s` on `A ∪ A₀` and a Hamilton cycle `TB s` on `B ∪ B₀`; the extensions are
edge-disjoint, contain all edges of `J s`, and every other edge lies inside `A` or inside `B`
(property (i) of the memoir). Format as in `exists_extend_hes`; one edge relation `E s` per
system covers both cycles (they are vertex-disjoint).
-/

namespace CKLOT

open Finset
open scoped Classical

universe u

/-- **Lemma 2.6.2(iii)** (matching exceptional systems). -/
theorem exists_extend_mes :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (A A₀ B B₀ : Finset V) (Nq : ℕ) (J : ℕ → ExcSys V),
      N ≤ #A → N ≤ #B → Disjoint A B → Disjoint A (A₀ ∪ B₀) → Disjoint B (A₀ ∪ B₀) →
      Disjoint A₀ B₀ →
      (∀ v ∈ A, (4/5 : ℝ) * #A ≤ #(A.filter (G.Adj v ·))) →
      (∀ v ∈ B, (4/5 : ℝ) * #B ≤ #(B.filter (G.Adj v ·))) →
      40 * Nq ≤ #A → 40 * Nq ≤ #B →
      (∀ s < Nq, IsMES A A₀ B B₀ (J s)) →
      (∀ s < Nq, (((J s).ℓ + (J s).na : ℕ) : ℝ) ≤ (1/1000 : ℝ)^4 * #A ∧
        (((J s).ℓ + (J s).nb : ℕ) : ℝ) ≤ (1/1000 : ℝ)^4 * #B) →
      (∀ s < Nq, ∀ q ∈ (J s).paths, Link G.Adj q.src q.inner q.tgt) →
      (∀ s < Nq, ∀ t < Nq, ∀ e ∈ (J s).edges, e ∈ (J t).edges → s = t) →
      ∃ TA TB : ℕ → List V, ∃ E : ℕ → V → V → Prop,
        (∀ s < Nq, (TA s).Nodup ∧ (∀ v, v ∈ TA s ↔ v ∈ A ∪ A₀) ∧ CycChain (E s) (TA s)) ∧
        (∀ s < Nq, (TB s).Nodup ∧ (∀ v, v ∈ TB s ↔ v ∈ B ∪ B₀) ∧ CycChain (E s) (TB s)) ∧
        (∀ s < Nq, ∀ u v, E s u v → G.Adj u v) ∧ (∀ s u v, E s u v → E s v u) ∧
        (∀ s < Nq, ∀ t < Nq, ∀ u v, s ≠ t → E s u v → ¬ E t u v) ∧
        (∀ s < Nq, ∀ u v, E s u v →
          (u ∈ A ∪ A₀ ∧ v ∈ A ∪ A₀) ∨ (u ∈ B ∪ B₀ ∧ v ∈ B ∪ B₀)) ∧
        (∀ s u v, E s u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨ s(u, v) ∈ (J s).edges) ∧
        (∀ s u v, G.Adj u v → s(u, v) ∈ (J s).edges → E s u v) := by
  obtain ⟨N, hN⟩ := DenseHamDecomp.exists_dense_side_cycles.{u}
  refine ⟨max N 1, ?_⟩
  intro V _ _ G _ A A₀ B B₀ Nq J hNA hNB hAB hA0 hB0 h0 hdegA hdegB hqA hqB hJ hL hlink hJdisj
  have hNA' : N ≤ #A := le_trans (le_max_left _ _) hNA
  have hNB' : N ≤ #B := le_trans (le_max_left _ _) hNB
  have hAne : A.Nonempty := card_pos.mp (lt_of_lt_of_le Nat.one_pos
    (le_trans (le_max_right _ _) hNA))
  have hBne : B.Nonempty := card_pos.mp (lt_of_lt_of_le Nat.one_pos
    (le_trans (le_max_right _ _) hNB))
  have hSA : ∀ s < Nq, ∀ j, ((J s).starA j).1 ∈ A ∧ ((J s).starA j).2 ∈ A :=
    fun s hs j => (ExcSys.starA_mem (hJ s hs).toIsExcCover j).1
  have hSB : ∀ s < Nq, ∀ j, ((J s).starB j).1 ∈ B ∧ ((J s).starB j).2 ∈ B :=
    fun s hs j => (ExcSys.starB_mem (hJ s hs).toIsExcCover j).1
  have hsepA := fun s (hs : s < Nq) =>
    ExcSys.starA_sep_zero (J s) (hJ s hs).nodup (hJ s hs).no_ab
  have hsepB := fun s (hs : s < Nq) =>
    ExcSys.starB_sep_zero (J s) (hJ s hs).nodup (hJ s hs).no_ab
  have hinjA : ∀ s < Nq, Function.Injective fun j => ((J s).starA j).1 := fun s hs j j' h => by
    by_contra hne
    exact ((hsepA s hs).1 j j' hne).1 h
  have hinjB : ∀ s < Nq, Function.Injective fun j => ((J s).starB j).1 := fun s hs j j' h => by
    by_contra hne
    exact ((hsepB s hs).1 j j' hne).1 h
  have hinjA2 : ∀ s < Nq, Function.Injective fun j => ((J s).starA j).2 := fun s hs j j' h => by
    by_contra hne
    exact ((hsepA s hs).1 j j' hne).2.2.2 h
  have hinjB2 : ∀ s < Nq, Function.Injective fun j => ((J s).starB j).2 := fun s hs j j' h => by
    by_contra hne
    exact ((hsepB s hs).1 j j' hne).2.2.2 h
  have habA : ∀ s < Nq, ∀ i j, ((J s).starA i).1 ≠ ((J s).starA j).2 := fun s hs i j => by
    by_cases hij : i = j
    · subst hij; exact (hsepA s hs).2 i
    · exact ((hsepA s hs).1 i j hij).2.1
  have habB : ∀ s < Nq, ∀ i j, ((J s).starB i).1 ≠ ((J s).starB j).2 := fun s hs i j => by
    by_cases hij : i = j
    · subst hij; exact (hsepB s hs).2 i
    · exact ((hsepB s hs).1 i j hij).2.1
  obtain ⟨σA, hA1, hA2⟩ := hN A G hNA'
    (fun x => by
      have h := hdegA x x.2
      rw [← card_univ_filter_side A] at h
      convert h using 4) Nq hqA
    (fun s => (J s).ℓ + (J s).na) (fun s => (J s).starA) (fun s hs => (hL s hs).1) hSA
    hinjA hinjA2 habA
  obtain ⟨σB, hB1, hB2⟩ := hN B G hNB'
    (fun x => by
      have h := hdegB x x.2
      rw [← card_univ_filter_side B] at h
      convert h using 4) Nq hqB
    (fun s => (J s).ℓ + (J s).nb) (fun s => (J s).starB) (fun s hs => (hL s hs).2) hSB
    hinjB hinjB2 habB
  -- the two cycles of every system
  set Rj : ℕ → V → V → Prop := fun s u v => G.Adj u v ∧ s(u, v) ∈ (J s).edges with hRjdef
  have hRjs : ∀ s a b, Rj s a b → Rj s b a := fun s a b h =>
    ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  have hlinkJ : ∀ s < Nq, ∀ q ∈ (J s).paths, Link (Rj s) q.src q.inner q.tgt := by
    intro s hs q hq
    have h := isChain_and_mem_pathEdges (hlink s hs q hq)
    exact h.imp fun u v huv => ⟨huv.1, ExcSys.mem_edges.mpr ⟨q, hq, huv.2⟩⟩
  set AR : ℕ → V → V → Prop := fun s u v =>
    ∃ hu : u ∈ A, (σA s ⟨u, hu⟩ : V) = v ∧ ∀ j, ((J s).starA j).1 ≠ u with hAR
  set BR : ℕ → V → V → Prop := fun s u v =>
    ∃ hu : u ∈ B, (σB s ⟨u, hu⟩ : V) = v ∧ ∀ j, ((J s).starB j).1 ≠ u with hBR
  have hglue : ∀ s, ∃ TA TB : List V, s < Nq → TA.Nodup ∧ (∀ v, v ∈ TA ↔ v ∈ A ∪ A₀) ∧
      TB.Nodup ∧ (∀ v, v ∈ TB ↔ v ∈ B ∪ B₀) ∧
      CycChain (fun u v => AR s u v ∨ AR s v u ∨ BR s u v ∨ BR s v u ∨ Rj s u v) TA ∧
      CycChain (fun u v => AR s u v ∨ AR s v u ∨ BR s u v ∨ BR s v u ∨ Rj s u v) TB := by
    intro s
    by_cases hs : s < Nq
    · obtain ⟨TA, TB, h1, h2, h3, h4, h5, h6⟩ := exists_two_cycles_of_side_cycles hA0 hB0 h0
        (J s) (hJ s hs) (hlinkJ s hs) (σA s) (hA1 s hs).1 hAne (hSA s hs) (hA1 s hs).2.1
        (hinjA s hs) (σB s) (hB1 s hs).1 hBne (hSB s hs) (hB1 s hs).2.1 (hinjB s hs)
      exact ⟨TA, TB, fun _ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
    · exact ⟨[], [], fun h => absurd h hs⟩
  choose TA TB hT using hglue
  have hAadj : ∀ s < Nq, ∀ u v, AR s u v → G.Adj u v := by
    rintro s hs u v ⟨hu, hτ, hnt⟩
    have h := (hA1 s hs).2.2 ⟨u, hu⟩ hnt
    rw [← hτ]
    exact h
  have hBadj : ∀ s < Nq, ∀ u v, BR s u v → G.Adj u v := by
    rintro s hs u v ⟨hu, hτ, hnt⟩
    have h := (hB1 s hs).2.2 ⟨u, hu⟩ hnt
    rw [← hτ]
    exact h
  have hAm : ∀ s u v, AR s u v ∨ AR s v u → u ∈ A ∧ v ∈ A := by
    rintro s u v (⟨hu, hτ, -⟩ | ⟨hv, hτ, -⟩)
    · exact ⟨hu, by rw [← hτ]; exact (σA s ⟨u, hu⟩).2⟩
    · exact ⟨by rw [← hτ]; exact (σA s ⟨v, hv⟩).2, hv⟩
  have hBm : ∀ s u v, BR s u v ∨ BR s v u → u ∈ B ∧ v ∈ B := by
    rintro s u v (⟨hu, hτ, -⟩ | ⟨hv, hτ, -⟩)
    · exact ⟨hu, by rw [← hτ]; exact (σB s ⟨u, hu⟩).2⟩
    · exact ⟨by rw [← hτ]; exact (σB s ⟨v, hv⟩).2, hv⟩
  have hAA : ∀ s < Nq, ∀ t < Nq, ∀ u v, s ≠ t → AR s u v → ¬ AR t u v ∧ ¬ AR t v u := by
    rintro s hs t ht u v hst ⟨hu, hτ, hnt⟩
    have hv : v ∈ A := by rw [← hτ]; exact (σA s ⟨u, hu⟩).2
    obtain ⟨k1, k2⟩ := hA2 s hs t ht hst ⟨u, hu⟩ ⟨v, hv⟩ ⟨hnt, Subtype.ext hτ⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨hu', hτt, hntt⟩ := h
      exact k1 ⟨hntt, Subtype.ext hτt⟩
    · obtain ⟨hv', hτt, hntt⟩ := h
      exact k2 ⟨hntt, Subtype.ext hτt⟩
  have hBB : ∀ s < Nq, ∀ t < Nq, ∀ u v, s ≠ t → BR s u v → ¬ BR t u v ∧ ¬ BR t v u := by
    rintro s hs t ht u v hst ⟨hu, hτ, hnt⟩
    have hv : v ∈ B := by rw [← hτ]; exact (σB s ⟨u, hu⟩).2
    obtain ⟨k1, k2⟩ := hB2 s hs t ht hst ⟨u, hu⟩ ⟨v, hv⟩ ⟨hnt, Subtype.ext hτ⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨hu', hτt, hntt⟩ := h
      exact k1 ⟨hntt, Subtype.ext hτt⟩
    · obtain ⟨hv', hτt, hntt⟩ := h
      exact k2 ⟨hntt, Subtype.ext hτt⟩
  have hJm : ∀ s < Nq, ∀ u v, Rj s u v → ¬ (u ∈ A ∧ v ∈ A) ∧ ¬ (u ∈ B ∧ v ∈ B) :=
    fun s hs u v h => ExcSys.not_both_of_mem_edges (hJ s hs).toIsExcCover hAB hA0 hB0 h.2
  refine ⟨TA, TB, fun s u v => AR s u v ∨ AR s v u ∨ BR s u v ∨ BR s v u ∨ Rj s u v,
    fun s hs => ⟨(hT s hs).1, (hT s hs).2.1, (hT s hs).2.2.2.2.1⟩,
    fun s hs => ⟨(hT s hs).2.2.1, (hT s hs).2.2.2.1, (hT s hs).2.2.2.2.2⟩,
    ?_, ?_, ?_, ?_, ?_, fun s u v hG he => Or.inr (Or.inr (Or.inr (Or.inr ⟨hG, he⟩)))⟩
  · rintro s hs u v (h | h | h | h | h)
    · exact hAadj s hs u v h
    · exact (hAadj s hs v u h).symm
    · exact hBadj s hs u v h
    · exact (hBadj s hs v u h).symm
    · exact h.1
  · rintro s u v (h | h | h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hRjs s u v h))))
  · intro s hs t ht u v hst h1 h2
    rcases h1 with h1 | h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 | h2
    all_goals first
      | exact (hAA s hs t ht u v hst h1).1 h2
      | exact (hAA s hs t ht u v hst h1).2 h2
      | exact (hAA s hs t ht v u hst h1).1 h2
      | exact (hAA s hs t ht v u hst h1).2 h2
      | exact (hBB s hs t ht u v hst h1).1 h2
      | exact (hBB s hs t ht u v hst h1).2 h2
      | exact (hBB s hs t ht v u hst h1).1 h2
      | exact (hBB s hs t ht v u hst h1).2 h2
      | exact disjoint_left.mp hAB (hAm s u v (Or.inl h1)).1 (hBm t u v (Or.inl h2)).1
      | exact disjoint_left.mp hAB (hAm s u v (Or.inl h1)).1 (hBm t u v (Or.inr h2)).1
      | exact disjoint_left.mp hAB (hAm s u v (Or.inr h1)).1 (hBm t u v (Or.inl h2)).1
      | exact disjoint_left.mp hAB (hAm s u v (Or.inr h1)).1 (hBm t u v (Or.inr h2)).1
      | exact disjoint_left.mp hAB (hAm t u v (Or.inl h2)).1 (hBm s u v (Or.inl h1)).1
      | exact disjoint_left.mp hAB (hAm t u v (Or.inl h2)).1 (hBm s u v (Or.inr h1)).1
      | exact disjoint_left.mp hAB (hAm t u v (Or.inr h2)).1 (hBm s u v (Or.inl h1)).1
      | exact disjoint_left.mp hAB (hAm t u v (Or.inr h2)).1 (hBm s u v (Or.inr h1)).1
      | exact (hJm t ht u v h2).1 (hAm s u v (Or.inl h1))
      | exact (hJm t ht u v h2).1 (hAm s u v (Or.inr h1))
      | exact (hJm t ht u v h2).2 (hBm s u v (Or.inl h1))
      | exact (hJm t ht u v h2).2 (hBm s u v (Or.inr h1))
      | exact (hJm s hs u v h1).1 (hAm t u v (Or.inl h2))
      | exact (hJm s hs u v h1).1 (hAm t u v (Or.inr h2))
      | exact (hJm s hs u v h1).2 (hBm t u v (Or.inl h2))
      | exact (hJm s hs u v h1).2 (hBm t u v (Or.inr h2))
      | exact hst (hJdisj s hs t ht _ h1.2 h2.2)
  · rintro s hs u v (h | h | h | h | h)
    · have := hAm s u v (Or.inl h)
      exact Or.inl ⟨mem_union_left _ this.1, mem_union_left _ this.2⟩
    · have := hAm s u v (Or.inr h)
      exact Or.inl ⟨mem_union_left _ this.1, mem_union_left _ this.2⟩
    · have := hBm s u v (Or.inl h)
      exact Or.inr ⟨mem_union_left _ this.1, mem_union_left _ this.2⟩
    · have := hBm s u v (Or.inr h)
      exact Or.inr ⟨mem_union_left _ this.1, mem_union_left _ this.2⟩
    · obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp h.2
      rcases (hJ s hs).toList_side hq with hq' | hq'
      · exact Or.inl ⟨hq' u (mem_of_mem_pathEdges he u (Sym2.mem_mk_left _ _)),
          hq' v (mem_of_mem_pathEdges he v (Sym2.mem_mk_right _ _))⟩
      · exact Or.inr ⟨hq' u (mem_of_mem_pathEdges he u (Sym2.mem_mk_left _ _)),
          hq' v (mem_of_mem_pathEdges he v (Sym2.mem_mk_right _ _))⟩
  · rintro s u v (h | h | h | h | h)
    · exact Or.inl (hAm s u v (Or.inl h))
    · exact Or.inl (hAm s u v (Or.inr h))
    · exact Or.inr (Or.inl (hBm s u v (Or.inl h)))
    · exact Or.inr (Or.inl (hBm s u v (Or.inr h)))
    · exact Or.inr (Or.inr h.2)

end CKLOT
