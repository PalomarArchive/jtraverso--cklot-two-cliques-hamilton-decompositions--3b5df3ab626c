/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import OverfullWork.KuhnOsthusExceptionalFactorPacking

@[expose] public section

/-!
# Sequential packing with an index-dependent construction

A variant of `exists_disjoint_exceptional_factor_packing` (PALOMAR-2026-11-22-000032) in which the
`t`-th step may depend on `t` and sees the factors already chosen (not only a deletion graph with
small degrees). CKLOT needs this because every special path system has its own prescribed
exceptional arcs, which must still be available when it is built.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Choose arc-disjoint digraphs `F 0, …, F (r-1)` one after the other; the `t`-th is chosen in
`G` minus the earlier ones, with the property `IsFactor t`, knowing the earlier ones. -/
theorem exists_disjoint_indexed_packing (G : Digraph V) (r : ℕ) (b : V → ℕ)
    (IsFactor : ℕ → Digraph V → Prop)
    (hPick : ∀ t < r, ∀ F : Fin t → Digraph V, (∀ i, F i ≤ G ∧ IsFactor i (F i)) →
      Pairwise (fun i j => Disjoint (F i) (F j)) →
      (∀ i v, inDegree (F i) v ≤ b v ∧ outDegree (F i) v ≤ b v) →
      ∃ E : Digraph V, E ≤ G \ (⨆ i, F i) ∧ IsFactor t E ∧
        ∀ v, inDegree E v ≤ b v ∧ outDegree E v ≤ b v) :
    ∃ F : Fin r → Digraph V, (∀ i, F i ≤ G ∧ IsFactor i (F i)) ∧
      Pairwise (fun i j => Disjoint (F i) (F j)) ∧
      ∀ i v, inDegree (F i) v ≤ b v ∧ outDegree (F i) v ≤ b v := by
  classical
  have hPrefix (t : ℕ) (ht : t ≤ r) :
      ∃ F : Fin t → Digraph V, (∀ i, F i ≤ G ∧ IsFactor i (F i)) ∧
        Pairwise (fun i j => Disjoint (F i) (F j)) ∧
        ∀ i v, inDegree (F i) v ≤ b v ∧ outDegree (F i) v ≤ b v := by
    induction t with
    | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
    | succ t ih =>
      obtain ⟨F,hF,hDis,hDeg⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨E,hEH,hE,hEDeg⟩ := hPick t (by omega) F hF hDis hDeg
      have hEG : E ≤ G := hEH.trans (fun _ _ h => h.1)
      have hFresh (i : Fin t) : Disjoint (F i) E := by
        rw [disjoint_iff_inf_le]
        intro x y h
        exact (hEH h.2).2 (Digraph.iSup_adj.mpr ⟨i,h.1⟩)
      refine ⟨Fin.snoc F E,?_,?_,?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.snoc_last,Fin.val_last] using And.intro hEG hE
        · simpa only [Fin.snoc_castSucc,Fin.val_castSucc] using hF j
      · intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun h => (h rfl).elim) (fun j' _ => ?_) j
          simpa only [Fin.snoc_last,Fin.snoc_castSucc] using (hFresh j').symm
        · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) j
          · simpa only [Fin.snoc_last,Fin.snoc_castSucc] using hFresh i'
          · simpa only [Fin.snoc_castSucc] using hDis (fun h' => h (congrArg Fin.castSucc h'))
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.snoc_last] using hEDeg
        · simpa only [Fin.snoc_castSucc] using hDeg j
  exact hPrefix r le_rfl

end CKLOT
