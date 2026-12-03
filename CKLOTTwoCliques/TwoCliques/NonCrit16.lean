/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.NonCrit15

/-!
# Own edges of the localized systems (CKLOT, proof of Lemma 3.2.6)

* `own_count_sys324`: a system of Lemma 3.2.4 uses `2 - d_E(w)` own-side edges at `w ∈ V₀`;
* `newEdge_of_own`: its own-side edges at `w` are edges of the host.
-/

@[expose] public section

namespace CKLOT

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem own_count_sys324 {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀) {H : SimpleGraph V}
    {ε₀ : ℝ} {E : Finset (V × V)} {F : ExcCand V} {J : ExcSys V}
    (hJ : IsSys324 H A A₀ B B₀ ε₀ E F J) (hE : ∀ p ∈ E, p.1 ∈ A ∪ A₀ ∧ p.2 ∈ B ∪ B₀)
    {w : V} {X Y : Finset V}
    (hw : (w ∈ A₀ ∧ X = A ∧ Y = B ∪ B₀) ∨ (w ∈ B₀ ∧ X = B ∧ Y = A ∪ A₀)) :
    #(X.filter fun x => s(w, x) ∈ J.edges) + edgeDeg E w = 2 := by
  have hST := hP.ST
  have hwV : w ∈ A₀ ∪ B₀ := by
    rcases hw with ⟨h, -⟩ | ⟨h, -⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ h
  have hwn := hP.V₀_not_cluster hwV
  refine card_own_add_edgeDeg (Y := Y) hP hJ.hes.toIsExcCover hE hwV ?_ ?_ hJ.cross ?_ ?_
  · rcases hw with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact disjoint_union_right.mpr ⟨hP.hAB, hP.hAB₀⟩
    · exact disjoint_union_right.mpr ⟨hP.hAB.symm, hP.hA₀B.symm⟩
  · intro p hp hpw
    have hp' := hE p hp
    unfold otherEnd'
    rcases hw with ⟨hwA, -, rfl⟩ | ⟨hwB, -, rfl⟩
    · split_ifs with h
      · exact hp'.2
      · exact absurd ((hpw.resolve_left h) ▸ hp'.2)
          (disjoint_left.mp hST (mem_union_right _ hwA))
    · split_ifs with h
      · exact absurd (h ▸ hp'.1) (disjoint_left.mp hST.symm (mem_union_right _ hwB))
      · exact hp'.1
  · intro x hx
    rcases hJ.edges _ hx with ⟨p, hp, he⟩ | ⟨u, v, hn, he⟩
    · right
      have hp' := hE p hp
      rcases hw with ⟨hwA, -, rfl⟩ | ⟨hwB, -, rfl⟩
      · rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2]; exact hp'.2
        · exact absurd (h1 ▸ hp'.2) (disjoint_left.mp hST (mem_union_right _ hwA))
      · rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (h1 ▸ hp'.1) (disjoint_left.mp hST.symm (mem_union_right _ hwB))
        · rw [h2]; exact hp'.1
    · left
      obtain ⟨-, hs⟩ := hn
      rcases hw with ⟨hwA, rfl, -⟩ | ⟨hwB, rfl, -⟩ <;>
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        first
        | exact h1
        | exact h2
        | exact absurd h1 hwn.1
        | exact absurd h2 hwn.1
        | exact absurd h1 hwn.2
        | exact absurd h2 hwn.2
        | exact absurd h1 (disjoint_left.mp hP.hA₀B₀ hwA)
        | exact absurd h2 (disjoint_left.mp hP.hA₀B₀ hwA)
        | exact absurd hwB (disjoint_left.mp hP.hA₀B₀ h1)
        | exact absurd hwB (disjoint_left.mp hP.hA₀B₀ h2)
  · intro x hxY hx
    rcases hJ.edges _ hx with ⟨p, hp, he⟩ | ⟨u, v, hn, he⟩
    · exact ⟨p, hp, he⟩
    · exfalso
      have hsd := hn.sides
      rcases hw with ⟨hwA, -, rfl⟩ | ⟨hwB, -, rfl⟩ <;>
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hsd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact disjoint_left.mp hST h2 hxY
      · exact disjoint_left.mp hST (mem_union_right _ hwA) h1
      · exact disjoint_left.mp hST h1 hxY
      · exact disjoint_left.mp hST (mem_union_right _ hwA) h2
      · exact disjoint_left.mp hST h1 (mem_union_right _ hwB)
      · exact disjoint_left.mp hST hxY h2
      · exact disjoint_left.mp hST h2 (mem_union_right _ hwB)
      · exact disjoint_left.mp hST hxY h1

/-- The own-side edges of a system of Lemma 3.2.4 at an exceptional vertex are host edges. -/
theorem host_adj_of_own {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀) {H : SimpleGraph V}
    {ε₀ : ℝ} {E : Finset (V × V)} {F : ExcCand V} {J : ExcSys V}
    (hJ : IsSys324 H A A₀ B B₀ ε₀ E F J) (hE : ∀ p ∈ E, p.1 ∈ A ∪ A₀ ∧ p.2 ∈ B ∪ B₀)
    {w x : V} (hwx : (w ∈ A₀ ∧ x ∈ A) ∨ (w ∈ B₀ ∧ x ∈ B)) (he : s(w, x) ∈ J.edges) :
    H.Adj w x := by
  have hST := hP.ST
  rcases hJ.edges _ he with ⟨p, hp, he'⟩ | ⟨u, v, hn, he'⟩
  · exfalso
    have hsd : (w ∈ A ∪ A₀ ∧ x ∈ A ∪ A₀) ∨ (w ∈ B ∪ B₀ ∧ x ∈ B ∪ B₀) := by
      rcases hwx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨mem_union_right _ h1, mem_union_left _ h2⟩
      · exact Or.inr ⟨mem_union_right _ h1, mem_union_left _ h2⟩
    exact sym2_eq_cross_false hST hsd (hE p hp).1 (hE p hp).2 he'
  · rcases Sym2.eq_iff.mp he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hn.1
    · exact hn.1.symm

end CKLOT
