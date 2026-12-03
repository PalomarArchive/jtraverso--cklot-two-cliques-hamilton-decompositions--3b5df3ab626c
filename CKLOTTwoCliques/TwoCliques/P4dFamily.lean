/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Thm133Assemble

@[expose] public section

/-!
# P4d, Step 8: from an indexed family of cycles to the output of `Steps2to8`

`p4d_pieces_of_family`: a family `c : ι` of pieces, each either a Hamilton cycle `T c`
(`ham c`) or a pair of even cycles `TA c`, `TB c` on `X` and on `V ∖ X`, with edge relations
`E c` equal to the cycle adjacencies, pairwise disjoint and with union `R`, is re-indexed into
`a` Hamilton cycles (`Fin a`) and `b` pairs (`Fin b`) in the `pieceRel` form of `Steps2to8`
(no perfect matchings). Every new Hamilton cycle is one of the old ones, and `b = 0` if all
pieces are Hamilton cycles.
-/

namespace CKLOT

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Re-indexing a family of pieces** (see the module docstring). -/
theorem p4d_pieces_of_family {ι : Type*} [Fintype ι] (R : V → V → Prop) (X : Finset V)
    (ham : ι → Prop) (T TA TB : ι → List V) (E : ι → V → V → Prop)
    (hT : ∀ c, ham c → (T c).Nodup ∧ (∀ v, v ∈ T c) ∧ 3 ≤ (T c).length)
    (hTA : ∀ c, ¬ ham c → (TA c).Nodup ∧ (∀ v, v ∈ TA c ↔ v ∈ X) ∧ 3 ≤ (TA c).length ∧
      Even (TA c).length)
    (hTB : ∀ c, ¬ ham c → (TB c).Nodup ∧ (∀ v, v ∈ TB c ↔ v ∉ X) ∧ 3 ≤ (TB c).length ∧
      Even (TB c).length)
    (hEh : ∀ c, ham c → ∀ u v, E c u v ↔ CycAdj (T c) u v)
    (hEm : ∀ c, ¬ ham c → ∀ u v, E c u v ↔ CycAdj (TA c) u v ∨ CycAdj (TB c) u v)
    (hcov : ∀ u v, R u v ↔ ∃ c, E c u v)
    (hdisj : ∀ c c' u v, c ≠ c' → E c u v → ¬ E c' u v) :
    ∃ (a b : ℕ) (T' : Fin a → List V) (TA' TB' : Fin b → List V),
      (∀ i, (T' i).Nodup ∧ (∀ v, v ∈ T' i) ∧ 3 ≤ (T' i).length) ∧
      (∀ i, (TA' i).Nodup ∧ (∀ v, v ∈ TA' i ↔ v ∈ X) ∧ 3 ≤ (TA' i).length ∧
        Even (TA' i).length) ∧
      (∀ i, (TB' i).Nodup ∧ (∀ v, v ∈ TB' i ↔ v ∉ X) ∧ 3 ≤ (TB' i).length ∧
        Even (TB' i).length) ∧
      (∀ u v, R u v ↔ ∃ c, pieceRel T' TA' TB' (Fin.elim0 : Fin 0 → V → V) c u v) ∧
      (∀ c c' u v, c ≠ c' → pieceRel T' TA' TB' (Fin.elim0 : Fin 0 → V → V) c u v →
        ¬ pieceRel T' TA' TB' (Fin.elim0 : Fin 0 → V → V) c' u v) ∧
      ((∀ c, ham c) → b = 0) ∧ (∀ i, ∃ c, ham c ∧ T' i = T c) := by
  let eh : Fin (Fintype.card {c // ham c}) ≃ {c // ham c} := (Fintype.equivFin _).symm
  let em : Fin (Fintype.card {c // ¬ ham c}) ≃ {c // ¬ ham c} := (Fintype.equivFin _).symm
  let f : Fin (Fintype.card {c // ham c}) ⊕ Fin (Fintype.card {c // ¬ ham c}) ⊕ Fin 0 → ι
    | Sum.inl i => (eh i).1
    | Sum.inr (Sum.inl i) => (em i).1
    | Sum.inr (Sum.inr t) => t.elim0
  have hf : ∀ k u v, pieceRel (fun i => T (eh i).1) (fun i => TA (em i).1)
      (fun i => TB (em i).1) (Fin.elim0 : Fin 0 → V → V) k u v ↔ E (f k) u v := by
    intro k u v
    rcases k with i | i | t
    · exact (hEh _ (eh i).2 u v).symm
    · exact (hEm _ (em i).2 u v).symm
    · exact t.elim0
  have hfinj : Function.Injective f := by
    intro k k' h
    rcases k with i | i | t <;> rcases k' with i' | i' | t'
    · exact congrArg Sum.inl (eh.injective (Subtype.ext h))
    · exfalso
      have h' : (eh i).1 = (em i').1 := h
      exact (em i').2 (h' ▸ (eh i).2)
    · exact t'.elim0
    · exfalso
      have h' : (em i).1 = (eh i').1 := h
      exact (em i).2 (h' ▸ (eh i').2)
    · exact congrArg (fun x => Sum.inr (Sum.inl x)) (em.injective (Subtype.ext h))
    · exact t'.elim0
    · exact t.elim0
    · exact t.elim0
    · exact t.elim0
  refine ⟨_, _, fun i => T (eh i).1, fun i => TA (em i).1, fun i => TB (em i).1,
    fun i => hT _ (eh i).2, fun i => hTA _ (em i).2, fun i => hTB _ (em i).2, ?_, ?_, ?_, ?_⟩
  · intro u v
    rw [hcov]
    constructor
    · rintro ⟨c, hc⟩
      by_cases h : ham c
      · refine ⟨Sum.inl (eh.symm ⟨c, h⟩), (hf _ u v).mpr ?_⟩
        simp only [f, Equiv.apply_symm_apply]; exact hc
      · refine ⟨Sum.inr (Sum.inl (em.symm ⟨c, h⟩)), (hf _ u v).mpr ?_⟩
        simp only [f, Equiv.apply_symm_apply]; exact hc
    · rintro ⟨k, hk⟩
      exact ⟨f k, (hf k u v).mp hk⟩
  · intro k k' u v hne h1 h2
    exact hdisj (f k) (f k') u v (fun h => hne (hfinj h)) ((hf k u v).mp h1) ((hf k' u v).mp h2)
  · intro hall
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun x => x.2 (hall x.1)⟩
  · intro i
    exact ⟨(eh i).1, (eh i).2, rfl⟩

end CKLOT
