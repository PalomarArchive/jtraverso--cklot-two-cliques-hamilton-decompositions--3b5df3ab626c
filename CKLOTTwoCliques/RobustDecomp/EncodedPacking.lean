/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.PrescribedWinding
public import CKLOTTwoCliques.RobustDecomp.Encoded
public import CKLOTTwoCliques.RobustDecomp.Decode

@[expose] public section

/-!
# Discharging the encoded hypotheses of the prescribed packing

For the encoded host `encodedHost G₀ rows` on `α ⊕ Fin T`, with rows indexed by rounds and
pieces, the hypotheses of `prescribed_intervals_on_winding_intervals` about the own exceptional
arcs, the endpoints and the ordinary part hold; and its output is a factor packing.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] {T : ℕ}

/-- The ordinary part of the encoded host, as a digraph on `α ⊕ Fin T`. -/
def ordinaryLift (G₀ : Digraph α) : Digraph (α ⊕ Fin T) :=
  ⟨fun u v => ∃ a b, u = Sum.inl a ∧ v = Sum.inl b ∧ G₀.Adj a b⟩

omit [Fintype α] [DecidableEq α] in
theorem ordinaryLift_agree {ι : Type*} (G₀ : Digraph α) (rows : ι → Fin T → α × α) [Fintype α]
    (x y : α ⊕ Fin T) (hx : x ∉ dummies α T) (hy : y ∉ dummies α T) :
    (ordinaryLift G₀).Adj x y ↔ (encodedHost G₀ rows).Adj x y := by
  rcases x with a | k
  · rcases y with b | k
    · rw [encodedHost_inl_inl]
      constructor
      · rintro ⟨a',b',ha,hb,h⟩
        rw [Sum.inl.injEq] at ha hb
        subst ha hb
        exact h
      · exact fun h => ⟨a,b,rfl,rfl,h⟩
    · exact (hy ((mem_dummies _).mpr ⟨k,rfl⟩)).elim
  · exact (hx ((mem_dummies _).mpr ⟨k,rfl⟩)).elim

/-- The availability hypothesis of the prescribed packing, for the encoded host. -/
theorem encoded_avail {r K l : ℕ} (G₀ : Digraph α)
    (rows : Fin r × (Fin K × Fin l) → Fin T → α × α)
    (hslot : ∀ k p q, p ≠ q → (rows p k).1 ≠ (rows q k).1 ∧ (rows p k).2 ≠ (rows q k).2)
    (t : Fin r) (j : Fin K × Fin l) (H : Digraph (α ⊕ Fin T))
    (hH : ∀ x y, H.Adj x y → (x ∈ dummies α T ∨ y ∈ dummies α T) →
      ∃ b : Fin r, b.val < t.val ∧ ∃ i', (rowArcs (rows (b,i'))).Adj x y)
    (z : ↥(dummies α T)) :
    let G := encodedHost G₀ rows
    let O := reservedElsewhere G (rowArcs (rows (t,j))) (dummies α T)
    ((G \ H) \ O).Adj (rowEndpoint (rows (t,j)) (false,z)) z ∧
      ((G \ H) \ O).Adj z (rowEndpoint (rows (t,j)) (true,z)) := by
  intro G O
  have hz := dummySlot_spec z
  have h := own_arcs_available G₀ rows (t,j) H (by
      intro x y hxy hZ
      obtain ⟨b,hb,i',hi'⟩ := hH x y hxy hZ
      refine ⟨(b,i'),fun he => ?_,hi'⟩
      have := congrArg (fun p => p.1.val) he
      simp only at this
      omega)
    (fun k q hq => hslot k q (t,j) hq) (dummySlot z)
  simp only [rowEndpoint,Bool.false_eq_true,if_false,if_true]
  rw [hz]
  exact h

/-- Decoding one Hamilton cycle of the encoded host that contains the exceptional arcs of a row:
the contracted cycle on `α` sends every start `(row k).1` to its end `(row k).2`, and all its
other arcs are ordinary arcs of the original cycle. -/
theorem decode_row_cycle (σ : Equiv.Perm (α ⊕ Fin T))
    (hσ : OverfullWork.DirectedRobustExpansion.HasSpanningCycle (fun x y => σ x = y))
    (row : Fin T → α × α) (hown : ∀ x y, (rowArcs row).Adj x y → σ x = y) :
    ∃ τ : Equiv.Perm α, (∀ x y, τ.SameCycle x y) ∧ (∀ k, τ (row k).1 = (row k).2) ∧
      ∀ x, σ (Sum.inl x) = Sum.inl (τ x) ∨ ∃ k, x = (row k).1 ∧ τ x = (row k).2 := by
  have hb (k : Fin T) : σ (Sum.inr k) = Sum.inl (row k).2 :=
    hown _ _ ((rowArcs_inr.2).mpr rfl)
  have ha (k : Fin T) : σ (Sum.inl (row k).1) = Sum.inr k :=
    hown _ _ ((rowArcs_inr.1).mpr rfl)
  obtain ⟨τ,hτ,hstep⟩ := decode_cycle σ (sameCycle_of_hasSpanningCycle hσ) (fun k => (row k).2) hb
  refine ⟨τ,hτ,fun k => ?_,fun x => ?_⟩
  · rcases hstep (row k).1 with h | ⟨k',h,hk'⟩
    · rw [ha k] at h
      exact (Sum.inr_ne_inl h).elim
    · rw [ha k,Sum.inr.injEq] at h
      subst h
      exact hk'.symm
  · rcases hstep x with h | ⟨k,h,hk⟩
    · exact Or.inl h
    · refine Or.inr ⟨k,?_,hk.symm⟩
      have : σ (Sum.inl x) = σ (Sum.inl (row k).1) := by rw [h,ha k]
      exact Sum.inl_injective (σ.injective this)

end CKLOT
