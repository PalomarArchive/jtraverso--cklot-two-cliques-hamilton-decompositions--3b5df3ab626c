/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import LeanPool.Vizing.Main

@[expose] public section

/-!
# Lemma 2.6.1: decomposing `G[A₀] + G[B₀]` into matchings

`exists_matching_decomposition_261`: every graph `H` decomposes into `N ≥ Δ(H) + 1` (possibly empty)
matchings `M_0, …, M_{N-1}`, given as involutions `mate s` (Vizing's theorem, through the line
graph colouring `LeanPool.Vizing.lineGraph_colorable` required by PALOMAR-2026-11-22-000032), with
a prescribed edge `w₁w₂` (if present) in `M_0`. This is the decomposition of `G'[A₀] + G'[B₀]` in
the proof of Lemma 2.6.1.
-/

namespace CKLOT

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Matching decomposition** (Vizing), with a prescribed edge in the first matching. -/
theorem exists_matching_decomposition_261 (H : SimpleGraph V) [DecidableRel H.Adj] (N : ℕ)
    (hN : H.maxDegree + 1 ≤ N) (w₁ w₂ : V) :
    ∃ mate : ℕ → V → V, (∀ s v, mate s (mate s v) = v) ∧
      (∀ s v, mate s v ≠ v → H.Adj v (mate s v)) ∧
      (∀ u v, H.Adj u v → ∃ s < N, mate s u = v) ∧
      (∀ s t v, s ≠ t → mate s v ≠ v → mate t v ≠ mate s v) ∧
      (∀ s, N ≤ s → ∀ v, mate s v = v) ∧
      (H.Adj w₁ w₂ → mate 0 w₁ = w₂) := by
  obtain ⟨C⟩ := LeanPool.Vizing.lineGraph_colorable H
  set k := H.maxDegree + 1 with hk
  -- normalize the colour of `w₁w₂` to `0`
  let σ : Equiv.Perm (Fin k) :=
    if h : H.Adj w₁ w₂ then Equiv.swap (C ⟨s(w₁, w₂), (SimpleGraph.mem_edgeSet H).mpr h⟩)
      ⟨0, by omega⟩ else 1
  let col : H.edgeSet → ℕ := fun e => (σ (C e)).val
  have hcol_lt : ∀ e, col e < N := fun e => lt_of_lt_of_le (σ (C e)).isLt hN
  have hcol0 : ∀ h : H.Adj w₁ w₂, col ⟨s(w₁, w₂), (SimpleGraph.mem_edgeSet H).mpr h⟩ = 0 := by
    intro h
    simp only [col, σ, dif_pos h, Equiv.swap_apply_left]
  -- distinct edges at a common vertex get distinct colours
  have huniq : ∀ v w w' (h : H.Adj v w) (h' : H.Adj v w'),
      col ⟨s(v, w), (SimpleGraph.mem_edgeSet H).mpr h⟩ =
        col ⟨s(v, w'), (SimpleGraph.mem_edgeSet H).mpr h'⟩ → w = w' := by
    intro v w w' h h' hc
    by_contra hne
    have hne' : (⟨s(v, w), (SimpleGraph.mem_edgeSet H).mpr h⟩ : H.edgeSet) ≠
        ⟨s(v, w'), (SimpleGraph.mem_edgeSet H).mpr h'⟩ := by
      intro he
      have := congrArg Subtype.val he
      simp only [Sym2.eq_iff] at this
      rcases this with ⟨-, h2⟩ | ⟨h1, h2⟩
      · exact hne h2
      · exact hne (h2.trans h1)
    have hadj : H.lineGraph.Adj ⟨s(v, w), (SimpleGraph.mem_edgeSet H).mpr h⟩
        ⟨s(v, w'), (SimpleGraph.mem_edgeSet H).mpr h'⟩ :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne', v, Sym2.mem_mk_left _ _,
        Sym2.mem_mk_left _ _⟩
    have hC := C.valid hadj
    exact hC (σ.injective (Fin.ext hc))
  have hsymm : ∀ v w (h : H.Adj v w), col ⟨s(v, w), (SimpleGraph.mem_edgeSet H).mpr h⟩ =
      col ⟨s(w, v), (SimpleGraph.mem_edgeSet H).mpr h.symm⟩ := by
    intro v w h
    congr 2
    exact Sym2.eq_swap
  let P : ℕ → V → Prop := fun s v => ∃ w, ∃ h : H.Adj v w,
    col ⟨s(v, w), (SimpleGraph.mem_edgeSet H).mpr h⟩ = s
  let mate : ℕ → V → V := fun s v => if h : P s v then Classical.choose h else v
  have hspec : ∀ s v (h : P s v), ∃ hh : H.Adj v (mate s v),
      col ⟨s(v, mate s v), (SimpleGraph.mem_edgeSet H).mpr hh⟩ = s := by
    intro s v h
    have e : mate s v = Classical.choose h := dif_pos h
    obtain ⟨hh, hc⟩ := Classical.choose_spec h
    rw [e]
    exact ⟨hh, hc⟩
  have hnot : ∀ s v, ¬ P s v → mate s v = v := fun s v h => dif_neg h
  have heq : ∀ s v w (h : H.Adj v w), col ⟨s(v, w), (SimpleGraph.mem_edgeSet H).mpr h⟩ = s →
      mate s v = w := by
    intro s v w h hc
    have hP : P s v := ⟨w, h, hc⟩
    obtain ⟨hh, hc'⟩ := hspec s v hP
    exact huniq v _ _ hh h (hc'.trans hc.symm)
  have hne_of : ∀ s v, mate s v ≠ v → P s v := by
    intro s v hm
    by_contra hP
    exact hm (hnot s v hP)
  refine ⟨mate, fun s v => ?_, fun s v hm => ?_, fun u v h => ?_, fun s t v hst hm => ?_,
    fun s hs v => ?_, fun h => ?_⟩
  · by_cases hP : P s v
    · obtain ⟨hh, hc⟩ := hspec s v hP
      exact heq s (mate s v) v hh.symm (by rw [← hsymm v (mate s v) hh]; exact hc)
    · rw [hnot s v hP, hnot s v hP]
  · exact (hspec s v (hne_of s v hm)).1
  · exact ⟨col ⟨s(u, v), (SimpleGraph.mem_edgeSet H).mpr h⟩, hcol_lt _, heq _ u v h rfl⟩
  · intro he
    obtain ⟨hh, hc⟩ := hspec s v (hne_of s v hm)
    by_cases hPt : P t v
    · obtain ⟨hh', hc'⟩ := hspec t v hPt
      have hkey : ∀ x y (hx : H.Adj v x) (hy : H.Adj v y), x = y →
          col ⟨s(v, x), (SimpleGraph.mem_edgeSet H).mpr hx⟩ =
            col ⟨s(v, y), (SimpleGraph.mem_edgeSet H).mpr hy⟩ := by
        rintro x y hx hy rfl
        rfl
      exact hst (hc'.symm.trans ((hkey _ _ hh' hh he).trans hc)).symm
    · rw [hnot t v hPt] at he
      exact hm he.symm
  · by_contra hm
    obtain ⟨hh, hc⟩ := hspec s v (hne_of s v hm)
    have := hcol_lt ⟨s(v, mate s v), (SimpleGraph.mem_edgeSet H).mpr hh⟩
    omega
  · exact heq 0 w₁ w₂ h (hcol0 h)

end CKLOT
