/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.IndexedPacking
public import CKLOTTwoCliques.RobustDecomp.Packing
public import OverfullWork.KuhnOsthusWindingExceptionalDegrees

@[expose] public section

/-!
# Factor packings whose pieces use prescribed exceptional arcs

The rounds of a factor packing are built one after the other (`exists_disjoint_indexed_packing`).
The piece of round `a` on interval and style `i` is built in the residual host from which the
exceptional arcs reserved for all other pieces have been removed (`reservedElsewhere`), so it uses
its own prescribed exceptional arcs. The single-piece construction is a hypothesis here
(`hLocal`); in CKLOT it is discharged by `exists_original_interval_after_prefix_deletion_of_endpoints`.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedSpanningConfiguration
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The exceptional arcs of `G` other than the given ones `own`. -/
def reservedElsewhere (G own : Digraph V) (Z : Finset V) : Digraph V :=
  ⟨fun x y => G.Adj x y ∧ (x ∈ Z ∨ y ∈ Z) ∧ ¬ own.Adj x y⟩

omit [Fintype V] in
theorem reservedElsewhere_exceptional (G own : Digraph V) (Z : Finset V) (x y : V)
    (h : (reservedElsewhere G own Z).Adj x y) : x ∈ Z ∨ y ∈ Z := h.2.1

omit [Fintype V] in
/-- In `(G' \ H) \ reservedElsewhere G own Z`, every exceptional arc is an arc of `own`. -/
theorem exceptional_arc_own {G H own : Digraph V} {Z : Finset V} {x y : V}
    (h : ((G \ H) \ reservedElsewhere G own Z).Adj x y) (hxy : x ∈ Z ∨ y ∈ Z) : own.Adj x y := by
  by_contra hn
  exact h.2 ⟨h.1.1,hxy,hn⟩

set_option maxHeartbeats 400000 in
/-- Build a packing of `r` rounds of interval pieces in `G`, the piece `(a, i)` lying in the
residual host minus the exceptional arcs reserved elsewhere. -/
theorem exists_prescribed_rounds {J : Type*} [Fintype J] {f q r : ℕ} (G : Digraph V)
    (Z : Finset V) (C : J × Fin (f*q) → Finset V) (hq : 0 < q) (hf : 2 ≤ f)
    (m : ℕ) (hSize : ∀ i, (C i).card = m)
    (hDis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hCover : ∀ x ∉ Z, ∃ i, x ∈ C i)
    (own : Fin r → J × Fin f → Digraph V) :
    let next : Equiv.Perm (J × Fin f) := (Equiv.refl J).prodCongr (finRotate f)
    let U (i : J × Fin f) := univ.biUnion (fun p => C (i.1,intervalPosition i.2 p))
    let S (i : J × Fin f) := C (i.1,intervalPosition i.2 ⟨0,hq⟩)
    (∀ (a : Fin r) i (H : Digraph V), H ≤ G →
      (∀ x y, H.Adj x y → (x ∈ Z ∨ y ∈ Z) → ∃ b : Fin r, b.val < a.val ∧ ∃ i', (own b i').Adj x y) →
      (∀ v ∉ Z, inDegree H v ≤ a.val ∧ outDegree H v ≤ a.val) →
      (∀ v ∈ Z, inDegree H v ≤ a.val*(Fintype.card J*f) ∧
        outDegree H v ≤ a.val*(Fintype.card J*f)) →
      Nonempty (OriginalInterval ((G \ H) \ reservedElsewhere G (own a i) Z) Z
        (U i ∪ S (next i)) (S i) (S (next i)))) →
    ∃ P : Fin r → ∀ i, OriginalInterval G Z (U i ∪ S (next i)) (S i) (S (next i)),
      Pairwise (fun a b => Disjoint (⨆ i, (P a i).digraph) (⨆ i, (P b i).digraph)) ∧
      (∀ a i, (P a i).digraph ≤ G \ reservedElsewhere G (own a i) Z) ∧
      ∀ x, let d := if x ∈ Z then (Fintype.card J*f)*r else r
        inDegree (⨆ a, ⨆ i, (P a i).digraph) x = d ∧
          outDegree (⨆ a, ⨆ i, (P a i).digraph) x = d := by
  intro next U S hLocal
  let b (v : V) := if v ∈ Z then Fintype.card J*f else 1
  let IsRound (t : ℕ) (F : Digraph V) : Prop := ∃ ht : t < r,
    ∃ P : ∀ i, OriginalInterval G Z (U i ∪ S (next i)) (S i) (S (next i)),
      F = ⨆ i, (P i).digraph ∧ ∀ i, (P i).digraph ≤ G \ reservedElsewhere G (own ⟨t,ht⟩ i) Z
  have hRoundDeg (P : ∀ i, OriginalInterval G Z (U i ∪ S (next i)) (S i) (S (next i))) (v : V) :
      inDegree (⨆ i, (P i).digraph) v = b v ∧ outDegree (⨆ i, (P i).digraph) v = b v :=
    (winding_interval_factor_exact_semidegrees C hq hf m hSize hDis hCover P).2 v
  obtain ⟨F,hF,hFDis,_⟩ := exists_disjoint_indexed_packing G r b IsRound (by
    intro t ht F hFG hFDis hFDeg
    let H := ⨆ i, F i
    have hHG : H ≤ G := iSup_le (fun i => (hFG i).1)
    have hLoss (v : V) : inDegree H v ≤ t*b v ∧ outDegree H v ≤ t*b v := by
      rw [inDegree_iSup_of_disjoint F hFDis,outDegree_iSup_of_disjoint F hFDis]
      have h₁ := sum_le_sum (s := (univ : Finset (Fin t))) (fun i _ => (hFDeg i v).1)
      have h₂ := sum_le_sum (s := (univ : Finset (Fin t))) (fun i _ => (hFDeg i v).2)
      simpa only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] using And.intro h₁ h₂
    have hOwnH (x y : V) (hxy : H.Adj x y) (hZ : x ∈ Z ∨ y ∈ Z) :
        ∃ b : Fin r, b.val < t ∧ ∃ i', (own b i').Adj x y := by
      obtain ⟨c,hc⟩ := Digraph.iSup_adj.mp hxy
      obtain ⟨hcr,Pc,hFc,hPc⟩ := (hFG c).2
      rw [hFc] at hc
      obtain ⟨i',hi'⟩ := Digraph.iSup_adj.mp hc
      exact ⟨⟨c.val,hcr⟩,c.isLt,i',exceptional_arc_own (H := ⊥)
        (by simpa [Digraph.sdiff_adj] using hPc i' hi') hZ⟩
    have hPiece (i : J × Fin f) := Classical.choice (hLocal ⟨t,ht⟩ i H hHG hOwnH
      (fun v hv => by simpa only [b,if_neg hv,mul_one] using hLoss v)
      (fun v hv => by simpa only [b,if_pos hv] using hLoss v))
    let P (i : J × Fin f) : OriginalInterval G Z (U i ∪ S (next i)) (S i) (S (next i)) :=
      originalIntervalMono (hPiece i) (fun _ _ h => h.1.1)
    refine ⟨⨆ i, (P i).digraph,?_,⟨ht,P,rfl,fun i => ?_⟩,fun v => ?_⟩
    · apply iSup_le
      intro i x y h
      exact (hPiece i).le h |>.1
    · intro x y h
      have h' := (hPiece i).le h
      exact ⟨h'.1.1,h'.2⟩
    · have h := hRoundDeg P v
      exact ⟨h.1.le,h.2.le⟩)
  choose ht P hFP hPown using fun t : Fin r => (hF t).2
  have hRD : Pairwise (fun a c => Disjoint (⨆ i, (P a i).digraph) (⨆ i, (P c i).digraph)) := by
    intro a c hac
    show Disjoint (⨆ i, (P a i).digraph) (⨆ i, (P c i).digraph)
    rw [←hFP a,←hFP c]
    exact hFDis hac
  refine ⟨P,hRD,hPown,?_⟩
  intro x
  exact winding_exceptional_reserve_exact_semidegrees C hq hf m hSize hDis hCover P hRD x

end CKLOT
