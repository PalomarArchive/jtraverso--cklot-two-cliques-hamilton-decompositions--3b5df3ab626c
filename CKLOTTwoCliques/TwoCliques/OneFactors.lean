/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.RegularBipartite
public import OverfullWork.DenseHall

/-!
# Edge-disjoint perfect matchings with prescribed deletions (CKLOT, Lemma 5.4.3)

`exists_pair_matchings`: in a bipartite graph `R` between `U` and `W` (`|U| = |W| = m`, all degrees
in `[δ, Δ]`), let every `s < q` delete sets `Tl s ⊆ U`, `Hd s ⊆ W` of the same size at most `e₀`,
nonempty only for `s` in a set `T` of at most `P` indices. If
`m ≤ 2 (δ - e₀ - P)` and Lemma 5.1.1 applies to degree `q` after removing `P` edges per vertex,
then there are maps `g s` that are perfect matchings of `R` between `U ∖ Tl s` and `W ∖ Hd s`,
pairwise edge-disjoint. The indices of `T` are treated one by one with Hall's theorem for dense
graphs (PALOMAR-2026-11-22-000032, `DenseHall.exists_matching_on`), the others with a `q`-regular
subgraph decomposed into perfect matchings.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- The perfect matchings at the indices of `T`, one after the other (Hall). -/
theorem exists_pair_matchings_touching {U W : Finset X} {m δ e₀ P q : ℕ} (R : X → X → Prop)
    (hU : #U = m) (hW : #W = m)
    (hδU : ∀ u ∈ U, δ ≤ #(W.filter (R u ·))) (hδW : ∀ w ∈ W, δ ≤ #(U.filter (R · w)))
    (Tl Hd : Fin q → Finset X) (hTl : ∀ s, Tl s ⊆ U) (hHd : ∀ s, Hd s ⊆ W)
    (hTH : ∀ s, #(Tl s) = #(Hd s)) (he₀ : ∀ s, #(Hd s) ≤ e₀) (T : Finset (Fin q))
    (hT : #T ≤ P) (hsize : m ≤ 2 * (δ - e₀ - P)) :
    ∃ g : Fin q → X → X, ∀ s ∈ T,
      (∀ u ∈ U \ Tl s, g s u ∈ W \ Hd s ∧ R u (g s u)) ∧ Set.InjOn (g s) ↑(U \ Tl s) ∧
      ∀ s' ∈ T, s ≠ s' → ∀ u ∈ U \ Tl s, u ∈ U \ Tl s' → g s u ≠ g s' u := by
  suffices h : ∀ T' ⊆ T, ∃ g : Fin q → X → X, ∀ s ∈ T',
      (∀ u ∈ U \ Tl s, g s u ∈ W \ Hd s ∧ R u (g s u)) ∧ Set.InjOn (g s) ↑(U \ Tl s) ∧
      ∀ s' ∈ T', s ≠ s' → ∀ u ∈ U \ Tl s, u ∈ U \ Tl s' → g s u ≠ g s' u from h T subset_rfl
  intro T'
  induction T' using Finset.induction_on with
  | empty => intro _; exact ⟨fun _ x => x, by simp⟩
  | insert s₀ T' hs₀ ih =>
    intro hsub
    obtain ⟨g, hg⟩ := ih ((subset_insert _ _).trans hsub)
    have hT' : #T' + 1 ≤ P := by
      have := card_le_card hsub
      rw [card_insert_of_notMem hs₀] at this
      omega
    -- the edges still available
    let R' : X → X → Prop := fun u w => R u w ∧ ∀ s ∈ T', u ∈ U \ Tl s → g s u ≠ w
    set A := U \ Tl s₀ with hA
    set B := W \ Hd s₀ with hB
    have hAc : #A = m - #(Tl s₀) := by rw [hA, card_sdiff_of_subset (hTl s₀), hU]
    have hBc : #B = m - #(Hd s₀) := by rw [hB, card_sdiff_of_subset (hHd s₀), hW]
    have hblockA : ∀ a ∈ A, #(W.filter (R a ·)) ≤ #(B.filter (R' a ·)) + #(Hd s₀) + #T' := by
      intro a ha
      have h1 : W.filter (R a ·) ⊆ B.filter (R' a ·) ∪ Hd s₀ ∪ T'.image (fun s => g s a) := by
        intro w hw
        simp only [mem_filter] at hw
        simp only [mem_union, mem_filter, mem_image, hB, mem_sdiff]
        by_cases hwH : w ∈ Hd s₀
        · exact Or.inl (Or.inr hwH)
        · by_cases hblk : ∃ s ∈ T', a ∈ U \ Tl s ∧ g s a = w
          · obtain ⟨s, hs, -, hsw⟩ := hblk
            exact Or.inr ⟨s, hs, hsw⟩
          · push Not at hblk
            exact Or.inl (Or.inl ⟨⟨hw.1, hwH⟩, hw.2, hblk⟩)
      calc #(W.filter (R a ·)) ≤ #(B.filter (R' a ·) ∪ Hd s₀ ∪ T'.image (fun s => g s a)) :=
            card_le_card h1
        _ ≤ #(B.filter (R' a ·) ∪ Hd s₀) + #(T'.image (fun s => g s a)) := card_union_le _ _
        _ ≤ #(B.filter (R' a ·)) + #(Hd s₀) + #T' :=
            Nat.add_le_add (card_union_le _ _) card_image_le
    have hblockB : ∀ b ∈ B, #(U.filter (R · b)) ≤ #(A.filter (R' · b)) + #(Tl s₀) + #T' := by
      intro b hb
      -- every earlier matching blocks at most one vertex `a` with `g s a = b`
      have h1 : U.filter (R · b) ⊆ A.filter (R' · b) ∪ Tl s₀ ∪
          (T'.biUnion fun s => (U \ Tl s).filter (fun a => g s a = b)) := by
        intro a ha
        simp only [mem_filter] at ha
        simp only [mem_union, mem_filter, mem_biUnion, hA, mem_sdiff]
        by_cases haT : a ∈ Tl s₀
        · exact Or.inl (Or.inr haT)
        · by_cases hblk : ∃ s ∈ T', a ∈ U \ Tl s ∧ g s a = b
          · obtain ⟨s, hs, has, hsb⟩ := hblk
            exact Or.inr ⟨s, hs, (mem_sdiff.mp has), hsb⟩
          · push Not at hblk
            exact Or.inl (Or.inl ⟨⟨ha.1, haT⟩, ha.2, hblk⟩)
      have h2 : ∀ s ∈ T', #((U \ Tl s).filter (fun a => g s a = b)) ≤ 1 := by
        intro s hs
        rw [card_le_one]
        intro a ha a' ha'
        simp only [mem_filter] at ha ha'
        exact (hg s hs).2.1 (by simpa using ha.1) (by simpa using ha'.1)
          (ha.2.trans ha'.2.symm)
      calc #(U.filter (R · b)) ≤ #(A.filter (R' · b) ∪ Tl s₀ ∪
            (T'.biUnion fun s => (U \ Tl s).filter (fun a => g s a = b))) := card_le_card h1
        _ ≤ #(A.filter (R' · b) ∪ Tl s₀) +
            #(T'.biUnion fun s => (U \ Tl s).filter (fun a => g s a = b)) := card_union_le _ _
        _ ≤ #(A.filter (R' · b)) + #(Tl s₀) + ∑ s ∈ T', 1 :=
            Nat.add_le_add (card_union_le _ _) (card_biUnion_le.trans (sum_le_sum h2))
        _ = #(A.filter (R' · b)) + #(Tl s₀) + #T' := by simp
    have hTe : #(Tl s₀) ≤ e₀ := (hTH s₀).trans_le (he₀ s₀)
    have hHe : #(Hd s₀) ≤ e₀ := he₀ s₀
    obtain ⟨f, hf⟩ := OverfullWork.DenseHall.exists_matching_on A B R' (δ - e₀ - P)
      (by rw [hAc, hBc, hTH]) (by rw [hBc]; omega)
      (fun a ha => by
        have h1 := hblockA a ha
        have h2 := hδU a (mem_sdiff.mp ha).1
        have h4 : δ - e₀ - P ≤ #(B.filter (R' a ·)) := by omega
        refine le_trans h4 (le_of_eq ?_)
        congr 1
        ext x
        simp only [mem_filter])
      (fun b hb => by
        have h1 := hblockB b hb
        have h2 := hδW b (mem_sdiff.mp hb).1
        have h4 : δ - e₀ - P ≤ #(A.filter (R' · b)) := by omega
        refine le_trans h4 (le_of_eq ?_)
        congr 1
        ext x
        simp only [mem_filter])
    let g' : Fin q → X → X := fun s x =>
      if s = s₀ then (if hx : x ∈ A then (f ⟨x, hx⟩ : X) else x) else g s x
    have hg's₀ : ∀ x (hx : x ∈ A), g' s₀ x = f ⟨x, hx⟩ := by
      intro x hx; simp only [g', hx, ↓reduceIte, ↓reduceDIte]
    have hg's : ∀ s, s ≠ s₀ → g' s = g s := by
      intro s hs; funext x; simp only [g', hs, ↓reduceIte]
    refine ⟨g', fun s hs => ?_⟩
    rcases mem_insert.mp hs with rfl | hsT
    · refine ⟨fun u hu => ?_, fun u hu u' hu' huu => ?_, fun s' hs' hne u hu hu' => ?_⟩
      · rw [hg's₀ u hu]
        exact ⟨(f ⟨u, hu⟩).2, (hf ⟨u, hu⟩).1⟩
      · rw [hg's₀ u hu, hg's₀ u' hu'] at huu
        exact congrArg Subtype.val (f.injective (Subtype.ext huu))
      · rcases mem_insert.mp hs' with rfl | hs'
        · exact absurd rfl hne
        · rw [hg's₀ u hu, hg's s' (Ne.symm hne)]
          exact fun h => (hf ⟨u, hu⟩).2 s' hs' hu' h.symm
    · have hne : s ≠ s₀ := fun h => hs₀ (h ▸ hsT)
      rw [hg's s hne]
      refine ⟨(hg s hsT).1, (hg s hsT).2.1,
        fun s' hs' hne' u hu hu' => ?_⟩
      rcases mem_insert.mp hs' with rfl | hsT'
      · rw [hg's₀ u hu']
        exact (hf ⟨u, hu'⟩).2 s hsT hu
      · rw [hg's s' (fun h => hs₀ (h ▸ hsT'))]
        exact (hg s hsT).2.2 s' hsT' hne' u hu hu'

/-- **Edge-disjoint perfect matchings with prescribed deletions** (the matchings `M_i^s` of the
proof of Lemma 5.4.3, for one pair `V_i → V_{i+1}`). -/
theorem exists_pair_matchings {U W : Finset X} {m δ Δ e₀ P q : ℕ} (R : X → X → Prop)
    (hU : #U = m) (hW : #W = m)
    (hδU : ∀ u ∈ U, δ ≤ #(W.filter (R u ·))) (hδW : ∀ w ∈ W, δ ≤ #(U.filter (R · w)))
    (hΔW : ∀ w ∈ W, #(U.filter (R · w)) ≤ Δ)
    (Tl Hd : Fin q → Finset X) (hTl : ∀ s, Tl s ⊆ U) (hHd : ∀ s, Hd s ⊆ W)
    (hTH : ∀ s, #(Tl s) = #(Hd s)) (he₀ : ∀ s, #(Hd s) ≤ e₀) (T : Finset (Fin q))
    (hTout : ∀ s ∉ T, Tl s = ∅ ∧ Hd s = ∅)
    (hT : #T ≤ P) (hsize : m ≤ 2 * (δ - e₀ - P))
    {r₀ : ℕ} (hqr : q ≤ r₀) (hqδ : r₀ ≤ δ - P) (hδΔ : δ - P ≤ Δ) (hqm : r₀ ≤ m)
    (hkey : (m - r₀) * (Δ - r₀) ≤ r₀ * (δ - P - r₀)) :
    ∃ g : Fin q → X → X, ∀ s,
      (∀ u ∈ U \ Tl s, g s u ∈ W \ Hd s ∧ R u (g s u)) ∧ Set.InjOn (g s) ↑(U \ Tl s) ∧
      ∀ s', s ≠ s' → ∀ u ∈ U \ Tl s, u ∈ U \ Tl s' → g s u ≠ g s' u := by
  obtain ⟨g, hg⟩ := exists_pair_matchings_touching R hU hW hδU hδW Tl Hd hTl hHd hTH he₀ T hT
    hsize
  -- the edges not used by the matchings at the indices of `T`
  obtain ⟨R', hR'⟩ : ∃ R' : X → X → Prop,
      ∀ u w, R' u w ↔ R u w ∧ ∀ s ∈ T, u ∈ U \ Tl s → g s u ≠ w := ⟨_, fun _ _ => Iff.rfl⟩
  have hR'U : ∀ u ∈ U, δ - P ≤ #(W.filter (R' u ·)) := by
    intro u hu
    have h1 : W.filter (R u ·) ⊆ W.filter (R' u ·) ∪ T.image (fun s => g s u) := by
      intro w hw
      simp only [mem_filter] at hw
      simp only [mem_union, mem_filter, mem_image]
      by_cases hblk : ∃ s ∈ T, u ∈ U \ Tl s ∧ g s u = w
      · obtain ⟨s, hs, -, hsw⟩ := hblk
        exact Or.inr ⟨s, hs, hsw⟩
      · push Not at hblk
        exact Or.inl ⟨hw.1, (hR' u w).mpr ⟨hw.2, hblk⟩⟩
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 : #(T.image fun s => g s u) ≤ #T := card_image_le
    have h4 := hδU u hu
    omega
  have hR'W : ∀ w ∈ W, δ - P ≤ #(U.filter (R' · w)) := by
    intro w hw
    have h1 : U.filter (R · w) ⊆ U.filter (R' · w) ∪
        (T.biUnion fun s => (U \ Tl s).filter (fun a => g s a = w)) := by
      intro a ha
      simp only [mem_filter] at ha
      simp only [mem_union, mem_filter, mem_biUnion, mem_sdiff]
      by_cases hblk : ∃ s ∈ T, a ∈ U \ Tl s ∧ g s a = w
      · obtain ⟨s, hs, has, hsw⟩ := hblk
        exact Or.inr ⟨s, hs, mem_sdiff.mp has, hsw⟩
      · push Not at hblk
        exact Or.inl ⟨ha.1, (hR' a w).mpr ⟨ha.2, hblk⟩⟩
    have h2 : ∀ s ∈ T, #((U \ Tl s).filter (fun a => g s a = w)) ≤ 1 := by
      intro s hs
      rw [card_le_one]
      intro a ha a' ha'
      simp only [mem_filter] at ha ha'
      exact (hg s hs).2.1 (by simpa using ha.1) (by simpa using ha'.1) (ha.2.trans ha'.2.symm)
    have h3 : #(T.biUnion fun s => (U \ Tl s).filter (fun a => g s a = w)) ≤ #T := by
      calc _ ≤ ∑ s ∈ T, #((U \ Tl s).filter (fun a => g s a = w)) := card_biUnion_le
        _ ≤ ∑ _s ∈ T, 1 := sum_le_sum h2
        _ = #T := by simp
    have h4 := (card_le_card h1).trans (card_union_le _ _)
    have h5 := hδW w hw
    omega
  have hR'Δ : ∀ w ∈ W, #(U.filter (R' · w)) ≤ Δ := fun w hw =>
    (card_le_card fun a ha => by
      simp only [mem_filter] at ha ⊢
      exact ⟨ha.1, ((hR' a w).mp ha.2).1⟩).trans (hΔW w hw)
  obtain ⟨E, hE, hEU, hEW⟩ := exists_regular_bipartite R' hU hW hR'U hR'W hR'Δ hqδ hδΔ hqm hkey
  obtain ⟨f, hfE, hfdis, -⟩ := exists_matching_decomposition (by rw [hU, hW]) E
    (fun p hp => ⟨(hE p hp).1, (hE p hp).2.1⟩) hEU hEW
  have hfR' : ∀ s (u : U), R u (f (Fin.castLE hqr s) u) ∧ ∀ s' ∈ T, (u : X) ∈ U \ Tl s' → g s' u ≠ f (Fin.castLE hqr s) u :=
    fun s u => (hR' _ _).mp (hE _ (hfE _ u)).2.2
  let g' : Fin q → X → X := fun s x =>
    if s ∈ T then g s x else (if hx : x ∈ U then (f (Fin.castLE hqr s) ⟨x, hx⟩ : X) else x)
  have hg'T : ∀ s ∈ T, g' s = g s := fun s hs => by funext x; simp only [g', hs, ↓reduceIte]
  have hg'N : ∀ s ∉ T, ∀ x (hx : x ∈ U), g' s x = f (Fin.castLE hqr s) ⟨x, hx⟩ :=
    fun s hs x hx => by
    simp only [g', hs, hx, ↓reduceIte, ↓reduceDIte]
  refine ⟨g', fun s => ?_⟩
  by_cases hs : s ∈ T
  · rw [hg'T s hs]
    refine ⟨(hg s hs).1, (hg s hs).2.1, fun s' hne u hu hu' => ?_⟩
    by_cases hs' : s' ∈ T
    · rw [hg'T s' hs']
      exact (hg s hs).2.2 s' hs' hne u hu hu'
    · rw [hg'N s' hs' u (mem_sdiff.mp hu).1]
      exact fun h => (hfR' s' ⟨u, (mem_sdiff.mp hu).1⟩).2 s hs hu h
  · obtain ⟨hTl0, hHd0⟩ := hTout s hs
    refine ⟨fun u hu => ?_, fun u hu u' hu' huu => ?_, fun s' hne u hu hu' => ?_⟩
    · have huU : u ∈ U := (mem_sdiff.mp hu).1
      rw [hg'N s hs u huU, hHd0, sdiff_empty]
      exact ⟨(f _ ⟨u, huU⟩).2, (hfR' s ⟨u, huU⟩).1⟩
    · have huU : u ∈ U := (mem_sdiff.mp hu).1
      have hu'U : u' ∈ U := (mem_sdiff.mp hu').1
      rw [hg'N s hs u huU, hg'N s hs u' hu'U] at huu
      exact congrArg Subtype.val ((f _).injective (Subtype.ext huu))
    · have huU : u ∈ U := (mem_sdiff.mp hu).1
      rw [hg'N s hs u huU]
      by_cases hs' : s' ∈ T
      · rw [hg'T s' hs']
        exact fun h => (hfR' s ⟨u, huU⟩).2 s' hs' hu' h.symm
      · rw [hg'N s' hs' u huU]
        exact fun h => hfdis _ _ (fun h' => hne (Fin.castLE_injective hqr h')) ⟨u, huU⟩
          (Subtype.ext h)

end CKLOT
