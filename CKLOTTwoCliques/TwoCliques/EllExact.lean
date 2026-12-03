/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.EllExtend
public import CKLOTTwoCliques.TwoCliques.BridgeGlueDegree

/-!
# Exact cycle edges for Lemmas 2.6.2 and 2.5.4 (any `ℓ`, HES and MES)

`exists_extend_mixed_ell_exact`: the statement of
`exists_extend_mixed_ell` plus
`E s u v ↔ CycAdj (T s) u v` (Hamilton systems) and
`E s u v ↔ CycAdj (TA s) u v ∨ CycAdj (TB s) u v` (matching systems). `E s` is the step relation of
the gluing; every vertex has at most two neighbours in it (`card_glue_nbrs_le`, any `ℓ`), so it is
exactly the cycle adjacency (`rel_iff_cycAdj_of_deg`, cycles of length `≥ 3`).
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

universe u

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cycAdj_mem_left {L : List V} {u v : V} (h : CycAdj L u v) : u ∈ L := by
  obtain ⟨i, ⟨h1, -⟩ | ⟨-, h2⟩⟩ := h
  · exact List.mem_iff_get.mpr ⟨_, h1⟩
  · exact List.mem_iff_get.mpr ⟨_, h2⟩

/-- A symmetric relation of degree `≤ 2` whose related pairs start on a Hamilton cycle `T` along
it is exactly the cycle adjacency of `T`. -/
theorem glue_exact_ham {R : V → V → Prop} (hR : ∀ a b, R a b → R b a)
    (hdeg : ∀ x, #(univ.filter (R x)) ≤ 2) {T : List V} (hnd : T.Nodup) (hc : CycChain R T)
    (h3 : 3 ≤ T.length) (hmem : ∀ u v, R u v → u ∈ T) (u v : V) : R u v ↔ CycAdj T u v := by
  by_cases hu : u ∈ T
  · exact rel_iff_cycAdj_of_deg hR hnd hc h3 (fun x _ => hdeg x) hu
  · exact ⟨fun h => absurd (hmem u v h) hu, fun h => absurd (cycAdj_mem_left h) hu⟩

/-- The same for two cycles `TA`, `TB` covering the related pairs. -/
theorem glue_exact_two {R : V → V → Prop} (hR : ∀ a b, R a b → R b a)
    (hdeg : ∀ x, #(univ.filter (R x)) ≤ 2) {TA TB : List V} (hndA : TA.Nodup)
    (hcA : CycChain R TA) (h3A : 3 ≤ TA.length) (hndB : TB.Nodup) (hcB : CycChain R TB)
    (h3B : 3 ≤ TB.length) (hmem : ∀ u v, R u v → u ∈ TA ∨ u ∈ TB) (u v : V) :
    R u v ↔ CycAdj TA u v ∨ CycAdj TB u v := by
  constructor
  · intro h
    rcases hmem u v h with hu | hu
    · exact Or.inl ((rel_iff_cycAdj_of_deg hR hndA hcA h3A (fun x _ => hdeg x) hu).mp h)
    · exact Or.inr ((rel_iff_cycAdj_of_deg hR hndB hcB h3B (fun x _ => hdeg x) hu).mp h)
  · rintro (h | h)
    · exact hcA.cycAdj_le hR h
    · exact hcB.cycAdj_le hR h

end Helpers

set_option maxHeartbeats 1600000 in
/-- **Lemma 2.6.2** for a mixed family of Hamilton (any `ℓ ≥ 1`) and matching exceptional
systems, with the step relation `E s` equal to the cycle adjacency. -/
theorem exists_extend_mixed_ell_exact :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (A A₀ B B₀ : Finset V) (Nq : ℕ) (J : ℕ → ExcSys V),
      N ≤ #A → N ≤ #B → Disjoint A B → Disjoint A (A₀ ∪ B₀) → Disjoint B (A₀ ∪ B₀) →
      Disjoint A₀ B₀ →
      (∀ v ∈ A, (4/5 : ℝ) * #A ≤ #(A.filter (G.Adj v ·))) →
      (∀ v ∈ B, (4/5 : ℝ) * #B ≤ #(B.filter (G.Adj v ·))) →
      40 * Nq ≤ #A → 40 * Nq ≤ #B →
      (∀ s < Nq, (IsExcCover A A₀ B B₀ (J s) ∧ 0 < (J s).ℓ) ∨ IsMES A A₀ B B₀ (J s)) →
      (∀ s < Nq, (((J s).ℓ + (J s).na : ℕ) : ℝ) ≤ (1/4000 : ℝ)^4 * #A ∧
        (((J s).ℓ + (J s).nb : ℕ) : ℝ) ≤ (1/4000 : ℝ)^4 * #B) →
      (∀ s < Nq, ∀ q ∈ (J s).paths, Link G.Adj q.src q.inner q.tgt) →
      (∀ s < Nq, ∀ t < Nq, ∀ e ∈ (J s).edges, e ∈ (J t).edges → s = t) →
      ∃ T TA TB : ℕ → List V, ∃ E : ℕ → V → V → Prop,
        (∀ s < Nq, 0 < (J s).ℓ → (T s).Nodup ∧ (∀ v, v ∈ T s ↔ v ∈ A ∪ B ∪ (A₀ ∪ B₀)) ∧
          CycChain (E s) (T s)) ∧
        (∀ s < Nq, (J s).ℓ = 0 →
          (TA s).Nodup ∧ (∀ v, v ∈ TA s ↔ v ∈ A ∪ A₀) ∧ CycChain (E s) (TA s) ∧
          (TB s).Nodup ∧ (∀ v, v ∈ TB s ↔ v ∈ B ∪ B₀) ∧ CycChain (E s) (TB s)) ∧
        (∀ s < Nq, ∀ u v, E s u v → G.Adj u v) ∧ (∀ s u v, E s u v → E s v u) ∧
        (∀ s < Nq, ∀ t < Nq, ∀ u v, s ≠ t → E s u v → ¬ E t u v) ∧
        (∀ s < Nq, (J s).ℓ = 0 → ∀ u v, E s u v →
          (u ∈ A ∪ A₀ ∧ v ∈ A ∪ A₀) ∨ (u ∈ B ∪ B₀ ∧ v ∈ B ∪ B₀)) ∧
        (∀ s u v, E s u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨ s(u, v) ∈ (J s).edges) ∧
        (∀ s u v, G.Adj u v → s(u, v) ∈ (J s).edges → E s u v) ∧
        (∀ s < Nq, 0 < (J s).ℓ → ∀ u v, E s u v ↔ CycAdj (T s) u v) ∧
        (∀ s < Nq, (J s).ℓ = 0 → ∀ u v, E s u v ↔ CycAdj (TA s) u v ∨ CycAdj (TB s) u v) := by
  obtain ⟨N, hN⟩ := exists_dense_ordered_side_cycles.{u}
  refine ⟨max N 3, ?_⟩
  intro V _ _ G _ A A₀ B B₀ Nq J hNA hNB hAB hA0 hB0 h0 hdegA hdegB hqA hqB hJ hL hlink hJdisj
  have hNA' : N ≤ #A := le_trans (le_max_left _ _) hNA
  have hNB' : N ≤ #B := le_trans (le_max_left _ _) hNB
  have hAne : A.Nonempty := card_pos.mp (lt_of_lt_of_le (by norm_num : 0 < 3)
    (le_trans (le_max_right _ _) hNA))
  have hBne : B.Nonempty := card_pos.mp (lt_of_lt_of_le (by norm_num : 0 < 3)
    (le_trans (le_max_right _ _) hNB))
  have hEC : ∀ s < Nq, IsExcCover A A₀ B B₀ (J s) := fun s hs =>
    (hJ s hs).elim (fun h => h.1) (fun h => h.toIsExcCover)
  have hSA : ∀ s < Nq, ∀ j, ((J s).starA j).1 ∈ A ∧ ((J s).starA j).2 ∈ A :=
    fun s hs j => (ExcSys.starA_mem (hEC s hs) j).1
  have hSB : ∀ s < Nq, ∀ j, ((J s).starB j).1 ∈ B ∧ ((J s).starB j).2 ∈ B :=
    fun s hs j => (ExcSys.starB_mem (hEC s hs) j).1
  have hsepA : ∀ s < Nq, (∀ j j', j ≠ j' → ((J s).starA j).1 ≠ ((J s).starA j').1 ∧
      ((J s).starA j).1 ≠ ((J s).starA j').2 ∧ ((J s).starA j).2 ≠ ((J s).starA j').1 ∧
      ((J s).starA j).2 ≠ ((J s).starA j').2) ∧ (∀ j, ((J s).starA j).1 ≠ ((J s).starA j).2) := by
    intro s hs
    exact ExcSys.starA_sep_ell (J s) (hEC s hs).nodup
  have hsepB : ∀ s < Nq, (∀ j j', j ≠ j' → ((J s).starB j).1 ≠ ((J s).starB j').1 ∧
      ((J s).starB j).1 ≠ ((J s).starB j').2 ∧ ((J s).starB j).2 ≠ ((J s).starB j').1 ∧
      ((J s).starB j).2 ≠ ((J s).starB j').2) ∧ (∀ j, ((J s).starB j).1 ≠ ((J s).starB j).2) := by
    intro s hs
    exact ExcSys.starB_sep_ell (J s) (hEC s hs).nodup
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
  obtain ⟨σA, TA', hA1, hA2⟩ := hN A G hNA'
    (fun x => by
      have h := hdegA x x.2
      rw [← card_univ_filter_side A] at h
      convert h using 4) Nq hqA
    (fun s => (J s).ℓ + (J s).na) (fun s => (J s).starA) (fun s => (J s).ℓ)
    (fun s hs => (hL s hs).1) (fun s => Nat.le_add_right _ _) hSA
    hinjA hinjA2 habA
  obtain ⟨σB, TB', hB1, hB2⟩ := hN B G hNB'
    (fun x => by
      have h := hdegB x x.2
      rw [← card_univ_filter_side B] at h
      convert h using 4) Nq hqB
    (fun s => (J s).ℓ + (J s).nb) (fun s => (J s).starB) (fun s => (J s).ℓ)
    (fun s hs => (hL s hs).2) (fun s => Nat.le_add_right _ _) hSB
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
  have hglue : ∀ s, ∃ T TA TB : List V, s < Nq →
      (0 < (J s).ℓ → T.Nodup ∧ (∀ v, v ∈ T ↔ v ∈ A ∪ B ∪ (A₀ ∪ B₀)) ∧
        CycChain (fun u v => AR s u v ∨ AR s v u ∨ BR s u v ∨ BR s v u ∨ Rj s u v) T) ∧
      ((J s).ℓ = 0 → TA.Nodup ∧ (∀ v, v ∈ TA ↔ v ∈ A ∪ A₀) ∧
      TB.Nodup ∧ (∀ v, v ∈ TB ↔ v ∈ B ∪ B₀) ∧
      CycChain (fun u v => AR s u v ∨ AR s v u ∨ BR s u v ∨ BR s v u ∨ Rj s u v) TA ∧
      CycChain (fun u v => AR s u v ∨ AR s v u ∨ BR s u v ∨ BR s v u ∨ Rj s u v) TB) := by
    intro s
    by_cases hs : s < Nq
    · rcases hJ s hs with h | h
      · obtain ⟨a1, a2, a3, a4⟩ := (hA1 s hs).2.2.2 h.2
        obtain ⟨b1, b2, b3, b4⟩ := (hB1 s hs).2.2.2 h.2
        have eA : (List.ofFn fun j : Fin (J s).ℓ =>
            ((J s).starA (Fin.castLE (Nat.le_add_right _ _) j)).1) =
            List.ofFn fun j => ((J s).pa j).src := by
          congr 1
          funext j
          exact congrArg Prod.fst (Fin.append_left _ _ j)
        have eB : (List.ofFn fun j : Fin (J s).ℓ =>
            ((J s).starB (Fin.castLE (Nat.le_add_right _ _) j)).1) =
            List.ofFn fun j => ((J s).pb j).tgt := by
          congr 1
          funext j
          exact congrArg Prod.fst (Fin.append_left _ _ j)
        obtain ⟨T, h1, h2, h3⟩ := exists_ham_of_side_cycles_ell hAB hA0 hB0 (J s) h.1 h.2
          (hRjs s) (hlinkJ s hs) (σA s) (hSA s hs) (hA1 s hs).2.1 (hinjA s hs) (TA' s) a1 a2 a3
          (by rw [← eA]; exact a4) (σB s) (hSB s hs) (hB1 s hs).2.1 (hinjB s hs) (TB' s)
          b1 b2 b3 (by rw [← eB]; exact b4)
        refine ⟨T, [], [], fun _ => ⟨fun _ => ⟨h1, h2, h3⟩, fun h0 => ?_⟩⟩
        have := h.2
        omega
      · obtain ⟨TA, TB, h1, h2, h3, h4, h5, h6⟩ := exists_two_cycles_of_side_cycles hA0 hB0 h0
          (J s) h (hlinkJ s hs) (σA s) (hA1 s hs).1 hAne (hSA s hs) (hA1 s hs).2.1
          (hinjA s hs) (σB s) (hB1 s hs).1 hBne (hSB s hs) (hB1 s hs).2.1 (hinjB s hs)
        refine ⟨[], TA, TB, fun _ => ⟨fun h1' => ?_, fun _ => ⟨h1, h2, h3, h4, h5, h6⟩⟩⟩
        have := h.no_ab
        omega
    · exact ⟨[], [], [], fun h => absurd h hs⟩
  choose T TA TB hT using hglue
  have hAadj : ∀ s < Nq, ∀ u v, AR s u v → G.Adj u v := by
    rintro s hs u v ⟨hu, hτ, hnt⟩
    have h := (hA1 s hs).2.2.1 ⟨u, hu⟩ hnt
    rw [← hτ]
    exact h
  have hBadj : ∀ s < Nq, ∀ u v, BR s u v → G.Adj u v := by
    rintro s hs u v ⟨hu, hτ, hnt⟩
    have h := (hB1 s hs).2.2.1 ⟨u, hu⟩ hnt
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
    fun s hs u v h => ExcSys.not_both_of_mem_edges (hEC s hs) hAB hA0 hB0 h.2
  -- the step relation: symmetric, of degree at most two, living on the cycles
  have hEs : ∀ s u v, (AR s u v ∨ AR s v u ∨ BR s u v ∨ BR s v u ∨ Rj s u v) →
      (AR s v u ∨ AR s u v ∨ BR s v u ∨ BR s u v ∨ Rj s v u) := by
    rintro s u v (h | h | h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hRjs s u v h))))
  have hEdeg :=
    fun s (hs : s < Nq) x => card_glue_nbrs_le hAB hA0 hB0 (J s) (hEC s hs) (Rj := Rj s) (fun u v h => h.2) (σA s)
      (hSA s hs) ((hA1 s hs).2.1) (σB s) (hSB s hs) ((hB1 s hs).2.1) x
  have hEmem : ∀ s < Nq, ∀ u v, (AR s u v ∨ AR s v u ∨ BR s u v ∨ BR s v u ∨ Rj s u v) →
      u ∈ A ∪ B ∪ (A₀ ∪ B₀) := by
    intro s hs u v h
    rcases h with h | h | h | h | h
    · exact mem_union_left _ (mem_union_left _ (hAm s u v (Or.inl h)).1)
    · exact mem_union_left _ (mem_union_left _ (hAm s u v (Or.inr h)).1)
    · exact mem_union_left _ (mem_union_right _ (hBm s u v (Or.inl h)).1)
    · exact mem_union_left _ (mem_union_right _ (hBm s u v (Or.inr h)).1)
    · obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp h.2
      exact (hEC s hs).mem_of_mem_toList hq (mem_of_mem_pathEdges he u (Sym2.mem_mk_left _ _))
  have hEmemM : ∀ s < Nq, (J s).ℓ = 0 → ∀ u v,
      (AR s u v ∨ AR s v u ∨ BR s u v ∨ BR s v u ∨ Rj s u v) → u ∈ A ∪ A₀ ∨ u ∈ B ∪ B₀ := by
    intro s hs hl0 u v h
    have hM : IsMES A A₀ B B₀ (J s) := by
      rcases hJ s hs with h' | h'
      · have := h'.2
        omega
      · exact h'
    rcases h with h | h | h | h | h
    · exact Or.inl (mem_union_left _ (hAm s u v (Or.inl h)).1)
    · exact Or.inl (mem_union_left _ (hAm s u v (Or.inr h)).1)
    · exact Or.inr (mem_union_left _ (hBm s u v (Or.inl h)).1)
    · exact Or.inr (mem_union_left _ (hBm s u v (Or.inr h)).1)
    · obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp h.2
      rcases hM.toList_side hq with hq' | hq'
      · exact Or.inl (hq' u (mem_of_mem_pathEdges he u (Sym2.mem_mk_left _ _)))
      · exact Or.inr (hq' u (mem_of_mem_pathEdges he u (Sym2.mem_mk_left _ _)))
  have hNA3 : 3 ≤ #A := le_trans (le_max_right _ _) hNA
  have hNB3 : 3 ≤ #B := le_trans (le_max_right _ _) hNB
  refine ⟨T, TA, TB, fun s u v => AR s u v ∨ AR s v u ∨ BR s u v ∨ BR s v u ∨ Rj s u v,
    fun s hs h1 => (hT s hs).1 h1,
    fun s hs h0 => ⟨((hT s hs).2 h0).1, ((hT s hs).2 h0).2.1, ((hT s hs).2 h0).2.2.2.2.1,
      ((hT s hs).2 h0).2.2.1, ((hT s hs).2 h0).2.2.2.1, ((hT s hs).2 h0).2.2.2.2.2⟩,
    ?_, ?_, ?_, ?_, ?_, fun s u v hG he => Or.inr (Or.inr (Or.inr (Or.inr ⟨hG, he⟩))), ?_, ?_⟩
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
  · intro s hs hl0 u v h
    have hM : IsMES A A₀ B B₀ (J s) := by
      rcases hJ s hs with h' | h'
      · have := h'.2
        omega
      · exact h'
    rcases h with h | h | h | h | h
    · have := hAm s u v (Or.inl h)
      exact Or.inl ⟨mem_union_left _ this.1, mem_union_left _ this.2⟩
    · have := hAm s u v (Or.inr h)
      exact Or.inl ⟨mem_union_left _ this.1, mem_union_left _ this.2⟩
    · have := hBm s u v (Or.inl h)
      exact Or.inr ⟨mem_union_left _ this.1, mem_union_left _ this.2⟩
    · have := hBm s u v (Or.inr h)
      exact Or.inr ⟨mem_union_left _ this.1, mem_union_left _ this.2⟩
    · obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp h.2
      rcases hM.toList_side hq with hq' | hq'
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

  · intro s hs hpos u v
    obtain ⟨h1, h2, h3⟩ := (hT s hs).1 hpos
    refine glue_exact_ham (hEs s) (fun x => by convert hEdeg s hs x) h1 h3 ?_
      (fun u v h => (h2 u).mpr (hEmem s hs u v h)) u v
    rw [length_eq_card_of_nodup_mem h1 h2]
    exact hNA3.trans (card_le_card (fun x hx => mem_union_left _ (mem_union_left _ hx)))
  · intro s hs hl0 u v
    obtain ⟨a1, a2, b1, b2, a3, b3⟩ := (hT s hs).2 hl0
    refine glue_exact_two (hEs s) (fun x => by convert hEdeg s hs x) a1 a3 ?_ b1 b3 ?_ (fun u v h => ?_) u v
    · rw [length_eq_card_of_nodup_mem a1 a2]
      exact hNA3.trans (card_le_card subset_union_left)
    · rw [length_eq_card_of_nodup_mem b1 b2]
      exact hNB3.trans (card_le_card subset_union_left)
    · rcases hEmemM s hs hl0 u v h with h' | h'
      · exact Or.inl ((a2 u).mpr h')
      · exact Or.inr ((b2 u).mpr h')

end CKLOT
