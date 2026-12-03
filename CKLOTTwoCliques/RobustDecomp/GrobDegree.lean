/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.SlotAssignment
public import OverfullWork.DirectedRobustExpansion

@[expose] public section

/-!
# Degrees of the reserve graph of Corollary 2.9.5

The reserve graph `Grob` of Corollary 2.9.5 consists of the two side reserves `RobA`, `RobB`
(digraphs on the sides with in- and outdegrees at most `D`) and the padding pairs of the rows. A
vertex `v` of a side lies in at most one pair of every row (`RobustSideHyp.ends`), so it has at
most one padding neighbour per label, and `deg_Grob v ≤ 2D + #labels`.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The neighbours of `v ∈ S` through the reserve of the side `S` and the padding pairs of its
rows: at most `2D + #labels`. -/
theorem side_nbrs_le (S : Finset V) {ι : Type*} [Fintype ι] {T : ℕ} (Rob : Digraph S)
    (rows : ι → Fin T → S × S) (pad : ι → Fin T → Prop) (D : ℕ)
    (hd : ∀ x, inDegree Rob x ≤ D ∧ outDegree Rob x ≤ D)
    (hends : ∀ c k k', k ≠ k' → Disjoint (pairEnds (rows c k)) (pairEnds (rows c k')))
    (hdiff : ∀ c k, (rows c k).1 ≠ (rows c k).2) (v : V) (hv : v ∈ S) :
    #((univ : Finset V).filter (fun w =>
      (∃ (hu : v ∈ S) (hw : w ∈ S), Rob.Adj ⟨v,hu⟩ ⟨w,hw⟩) ∨
      (∃ (hw : w ∈ S) (hu : v ∈ S), Rob.Adj ⟨w,hw⟩ ⟨v,hu⟩) ∨
      (∃ c k, pad c k ∧ ((rows c k).1 : V) = v ∧ ((rows c k).2 : V) = w) ∨
      (∃ c k, pad c k ∧ ((rows c k).1 : V) = w ∧ ((rows c k).2 : V) = v))) ≤
      2*D + Fintype.card ι := by
  let x : S := ⟨v,hv⟩
  let emb : S ↪ V := Function.Embedding.subtype _
  let outN := ((univ : Finset S).filter (fun y => Rob.Adj x y)).map emb
  let inN := ((univ : Finset S).filter (fun y => Rob.Adj y x)).map emb
  let other (c : ι) (k : Fin T) : V :=
    if (rows c k).1 = x then ((rows c k).2 : V) else ((rows c k).1 : V)
  let padN := (univ : Finset ι).biUnion (fun c =>
    ((univ : Finset (Fin T)).filter (fun k => (rows c k).1 = x ∨ (rows c k).2 = x)).image (other c))
  have hsub : (univ : Finset V).filter (fun w =>
      (∃ (hu : v ∈ S) (hw : w ∈ S), Rob.Adj ⟨v,hu⟩ ⟨w,hw⟩) ∨
      (∃ (hw : w ∈ S) (hu : v ∈ S), Rob.Adj ⟨w,hw⟩ ⟨v,hu⟩) ∨
      (∃ c k, pad c k ∧ ((rows c k).1 : V) = v ∧ ((rows c k).2 : V) = w) ∨
      (∃ c k, pad c k ∧ ((rows c k).1 : V) = w ∧ ((rows c k).2 : V) = v)) ⊆
      (outN ∪ inN) ∪ padN := by
    intro w hw
    simp only [mem_filter,mem_univ,true_and] at hw
    rcases hw with ⟨hu,hw',h⟩ | ⟨hw',hu,h⟩ | ⟨c,k,-,h1,h2⟩ | ⟨c,k,-,h1,h2⟩
    · apply mem_union_left
      apply mem_union_left
      exact mem_map.mpr ⟨⟨w,hw'⟩,by simp only [mem_filter,mem_univ,true_and]; exact h,rfl⟩
    · apply mem_union_left
      apply mem_union_right
      exact mem_map.mpr ⟨⟨w,hw'⟩,by simp only [mem_filter,mem_univ,true_and]; exact h,rfl⟩
    · apply mem_union_right
      have hk : (rows c k).1 = x := Subtype.ext h1
      refine mem_biUnion.mpr ⟨c,mem_univ _,mem_image.mpr ⟨k,?_,?_⟩⟩
      · simp only [mem_filter,mem_univ,true_and]
        exact Or.inl hk
      · simp only [other,if_pos hk]
        exact h2
    · apply mem_union_right
      have hk : (rows c k).2 = x := Subtype.ext h2
      refine mem_biUnion.mpr ⟨c,mem_univ _,mem_image.mpr ⟨k,?_,?_⟩⟩
      · simp only [mem_filter,mem_univ,true_and]
        exact Or.inr hk
      · have hne : (rows c k).1 ≠ x := fun h => hdiff c k (h.trans hk.symm)
        simp only [other,if_neg hne]
        exact h1
  have hone (c : ι) :
      #((univ : Finset (Fin T)).filter (fun k => (rows c k).1 = x ∨ (rows c k).2 = x)) ≤ 1 := by
    apply card_le_one.mpr
    intro k hk k' hk'
    simp only [mem_filter,mem_univ,true_and] at hk hk'
    by_contra hkk
    have h1 : x ∈ pairEnds (rows c k) :=
      mem_pairEnds.mpr (hk.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))
    have h2 : x ∈ pairEnds (rows c k') :=
      mem_pairEnds.mpr (hk'.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))
    exact disjoint_left.mp (hends c k k' hkk) h1 h2
  have hout : #outN ≤ D := by
    rw [card_map]
    exact (hd x).2
  have hin : #inN ≤ D := by
    rw [card_map]
    exact (hd x).1
  have hpad : #padN ≤ Fintype.card ι := by
    refine card_biUnion_le.trans ?_
    calc
      ∑ c : ι, #(((univ : Finset (Fin T)).filter
          (fun k => (rows c k).1 = x ∨ (rows c k).2 = x)).image (other c))
          ≤ ∑ _c : ι, 1 := sum_le_sum (fun c _ => card_image_le.trans (hone c))
      _ = Fintype.card ι := by simp
  calc
    _ ≤ #((outN ∪ inN) ∪ padN) := card_le_card hsub
    _ ≤ #(outN ∪ inN) + #padN := card_union_le _ _
    _ ≤ (#outN + #inN) + #padN := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ 2*D + Fintype.card ι := by omega

/-- The degree of the reserve graph of Corollary 2.9.5: `RobA ∪ RobB ∪` padding, at most
`2D + #labels` at every vertex. -/
theorem grob_nbrs_le (A B : Finset V) (hAB : Disjoint A B) {ι : Type*} [Fintype ι] {T : ℕ}
    (RobA : Digraph A) (RobB : Digraph B) (rowsA : ι → Fin T → A × A) (rowsB : ι → Fin T → B × B)
    (padA padB : ι → Fin T → Prop) (D : ℕ)
    (hdA : ∀ x, inDegree RobA x ≤ D ∧ outDegree RobA x ≤ D)
    (hdB : ∀ x, inDegree RobB x ≤ D ∧ outDegree RobB x ≤ D)
    (hendsA : ∀ c k k', k ≠ k' → Disjoint (pairEnds (rowsA c k)) (pairEnds (rowsA c k')))
    (hendsB : ∀ c k k', k ≠ k' → Disjoint (pairEnds (rowsB c k)) (pairEnds (rowsB c k')))
    (hdiffA : ∀ c k, (rowsA c k).1 ≠ (rowsA c k).2) (hdiffB : ∀ c k, (rowsB c k).1 ≠ (rowsB c k).2)
    (v : V) :
    let RG : V → V → Prop := fun u w =>
      (∃ (hu : u ∈ A) (hw : w ∈ A), RobA.Adj ⟨u,hu⟩ ⟨w,hw⟩) ∨
      (∃ (hu : u ∈ B) (hw : w ∈ B), RobB.Adj ⟨u,hu⟩ ⟨w,hw⟩) ∨
      (∃ c k, padA c k ∧ ((rowsA c k).1 : V) = u ∧ ((rowsA c k).2 : V) = w) ∨
      (∃ c k, padB c k ∧ ((rowsB c k).1 : V) = u ∧ ((rowsB c k).2 : V) = w);
    #((univ : Finset V).filter (fun w => RG v w ∨ RG w v)) ≤ 2*D + Fintype.card ι := by
  intro RG
  by_cases hvA : v ∈ A
  · have hvB : v ∉ B := disjoint_left.mp hAB hvA
    refine le_trans (card_le_card ?_) (side_nbrs_le A RobA rowsA padA D hdA hendsA hdiffA v hvA)
    intro w hw
    simp only [mem_filter,mem_univ,true_and] at hw ⊢
    rcases hw with (h | ⟨hu,-,-⟩ | h | ⟨c,k,-,h1,-⟩) | (⟨hw',hu,h⟩ | ⟨-,hu,-⟩ | h | ⟨c,k,-,-,h2⟩)
    · exact Or.inl h
    · exact absurd hu hvB
    · exact Or.inr (Or.inr (Or.inl h))
    · exact absurd (h1 ▸ (rowsB c k).1.2) hvB
    · exact Or.inr (Or.inl ⟨hw',hu,h⟩)
    · exact absurd hu hvB
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd (h2 ▸ (rowsB c k).2.2) hvB
  · by_cases hvB : v ∈ B
    · refine le_trans (card_le_card ?_)
        (side_nbrs_le B RobB rowsB padB D hdB hendsB hdiffB v hvB)
      intro w hw
      simp only [mem_filter,mem_univ,true_and] at hw ⊢
      rcases hw with (⟨hu,-,-⟩ | h | ⟨c,k,-,h1,-⟩ | h) | (⟨-,hu,-⟩ | ⟨hw',hu,h⟩ | ⟨c,k,-,-,h2⟩ | h)
      · exact absurd hu hvA
      · exact Or.inl h
      · exact absurd (h1 ▸ (rowsA c k).1.2) hvA
      · exact Or.inr (Or.inr (Or.inl h))
      · exact absurd hu hvA
      · exact Or.inr (Or.inl ⟨hw',hu,h⟩)
      · exact absurd (h2 ▸ (rowsA c k).2.2) hvA
      · exact Or.inr (Or.inr (Or.inr h))
    · have hempty : (univ : Finset V).filter (fun w => RG v w ∨ RG w v) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro w hw
        simp only [mem_filter,mem_univ,true_and] at hw
        rcases hw with (⟨hu,-,-⟩ | ⟨hu,-,-⟩ | ⟨c,k,-,h1,-⟩ | ⟨c,k,-,h1,-⟩) |
            (⟨-,hu,-⟩ | ⟨-,hu,-⟩ | ⟨c,k,-,-,h2⟩ | ⟨c,k,-,-,h2⟩)
        · exact hvA hu
        · exact hvB hu
        · exact hvA (h1 ▸ (rowsA c k).1.2)
        · exact hvB (h1 ▸ (rowsB c k).1.2)
        · exact hvA hu
        · exact hvB hu
        · exact hvA (h2 ▸ (rowsA c k).2.2)
        · exact hvB (h2 ▸ (rowsB c k).2.2)
      rw [hempty,card_empty]
      exact Nat.zero_le _

end CKLOT
