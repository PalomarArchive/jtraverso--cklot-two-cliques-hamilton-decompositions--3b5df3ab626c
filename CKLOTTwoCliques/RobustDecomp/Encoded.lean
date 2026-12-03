/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.PrescribedPacking
public import CKLOTTwoCliques.RobustDecomp.SlotAssignment

@[expose] public section

/-!
# The encoded host

Fictive arcs (and padding arcs) of the special path systems are encoded through dummy exceptional
vertices `Fin T`: the host on `α ⊕ Fin T` consists of the ordinary arcs of `G₀` and, for every
piece `p` and slot `k`, the arcs `inl (rows p k).1 → inr k → inl (rows p k).2`.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] {T : ℕ} {ι : Type*}

/-- The dummy exceptional vertices. -/
def dummies (α : Type*) [Fintype α] (T : ℕ) : Finset (α ⊕ Fin T) :=
  univ.map ⟨Sum.inr,Sum.inr_injective⟩

omit [Fintype α] [DecidableEq α] in
theorem mem_dummies {α : Type*} [Fintype α] {T : ℕ} (u : α ⊕ Fin T) :
    u ∈ dummies α T ↔ ∃ k, u = Sum.inr k := by
  simp [dummies,eq_comm]

/-- The exceptional arcs of one row of pairs. -/
def rowArcs (row : Fin T → α × α) : Digraph (α ⊕ Fin T) :=
  ⟨fun u v => (∃ k, u = Sum.inl (row k).1 ∧ v = Sum.inr k) ∨
    (∃ k, u = Sum.inr k ∧ v = Sum.inl (row k).2)⟩

/-- The encoded host: ordinary arcs of `G₀` and the exceptional arcs of all rows. -/
def encodedHost (G₀ : Digraph α) (rows : ι → Fin T → α × α) : Digraph (α ⊕ Fin T) :=
  ⟨fun u v => (∃ a b, u = Sum.inl a ∧ v = Sum.inl b ∧ G₀.Adj a b) ∨
    ∃ p, (rowArcs (rows p)).Adj u v⟩

omit [Fintype α] [DecidableEq α] in
theorem encodedHost_inl_inl (G₀ : Digraph α) (rows : ι → Fin T → α × α) (a b : α) :
    (encodedHost G₀ rows).Adj (Sum.inl a) (Sum.inl b) ↔ G₀.Adj a b := by
  constructor
  · rintro (⟨a',b',ha,hb,h⟩ | ⟨p,⟨k,h1,h2⟩ | ⟨k,h1,h2⟩⟩)
    · rw [Sum.inl.injEq] at ha hb
      subst ha hb
      exact h
    · exact (Sum.inl_ne_inr h2).elim
    · exact (Sum.inl_ne_inr h1).elim
  · intro h
    exact Or.inl ⟨a,b,rfl,rfl,h⟩

omit [Fintype α] [DecidableEq α] in
theorem rowArcs_le_encodedHost (G₀ : Digraph α) (rows : ι → Fin T → α × α) (p : ι) :
    rowArcs (rows p) ≤ encodedHost G₀ rows :=
  fun _ _ h => Or.inr ⟨p,h⟩

omit [Fintype α] [DecidableEq α] in
/-- A row arc ending at `inr k` starts at the `k`-th start, a row arc leaving `inr k` ends at
the `k`-th end. -/
theorem rowArcs_inr {row : Fin T → α × α} {u : α ⊕ Fin T} {k : Fin T} :
    ((rowArcs row).Adj u (Sum.inr k) ↔ u = Sum.inl (row k).1) ∧
      ((rowArcs row).Adj (Sum.inr k) u ↔ u = Sum.inl (row k).2) := by
  constructor
  · constructor
    · rintro (⟨k',h1,h2⟩ | ⟨k',h1,h2⟩)
      · rw [Sum.inr.injEq] at h2
        subst h2
        exact h1
      · exact (Sum.inl_ne_inr h2.symm).elim
    · rintro rfl
      exact Or.inl ⟨k,rfl,rfl⟩
  · constructor
    · rintro (⟨k',h1,h2⟩ | ⟨k',h1,h2⟩)
      · exact (Sum.inl_ne_inr h1.symm).elim
      · rw [Sum.inr.injEq] at h1
        subst h1
        exact h2
    · rintro rfl
      exact Or.inr ⟨k,rfl,rfl⟩

/-- The own exceptional arcs of a piece survive the deletion of exceptional arcs of other pieces
and of the arcs reserved for other pieces, when starts and ends differ slot by slot. -/
theorem own_arcs_available (G₀ : Digraph α) (rows : ι → Fin T → α × α) (p : ι)
    (H : Digraph (α ⊕ Fin T))
    (hH : ∀ x y, H.Adj x y → (x ∈ dummies α T ∨ y ∈ dummies α T) →
      ∃ q, q ≠ p ∧ (rowArcs (rows q)).Adj x y)
    (hslot : ∀ k q, q ≠ p → (rows q k).1 ≠ (rows p k).1 ∧ (rows q k).2 ≠ (rows p k).2)
    (k : Fin T) :
    let G := encodedHost G₀ rows
    let O := reservedElsewhere G (rowArcs (rows p)) (dummies α T)
    ((G \ H) \ O).Adj (Sum.inl (rows p k).1) (Sum.inr k) ∧
      ((G \ H) \ O).Adj (Sum.inr k) (Sum.inl (rows p k).2) := by
  intro G O
  have hk : (Sum.inr k : α ⊕ Fin T) ∈ dummies α T := (mem_dummies _).mpr ⟨k,rfl⟩
  have hown1 : (rowArcs (rows p)).Adj (Sum.inl (rows p k).1) (Sum.inr k) :=
    (rowArcs_inr.1).mpr rfl
  have hown2 : (rowArcs (rows p)).Adj (Sum.inr k) (Sum.inl (rows p k).2) :=
    (rowArcs_inr.2).mpr rfl
  refine ⟨⟨⟨rowArcs_le_encodedHost G₀ rows p hown1,?_⟩,fun h => h.2.2 hown1⟩,
    ⟨⟨rowArcs_le_encodedHost G₀ rows p hown2,?_⟩,fun h => h.2.2 hown2⟩⟩
  · intro hH'
    obtain ⟨q,hqp,hq⟩ := hH _ _ hH' (Or.inr hk)
    have := (rowArcs_inr.1).mp hq
    exact (hslot k q hqp).1 (Sum.inl_injective this).symm
  · intro hH'
    obtain ⟨q,hqp,hq⟩ := hH _ _ hH' (Or.inl hk)
    have := (rowArcs_inr.2).mp hq
    exact (hslot k q hqp).2 (Sum.inl_injective this).symm

/-- The slot of a dummy vertex. -/
def dummySlot (z : ↥(dummies α T)) : Fin T :=
  match z.val with
  | Sum.inl _ => ⟨0,by
      obtain ⟨k,hk⟩ := (mem_dummies _).mp z.prop
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩
  | Sum.inr k => k

omit [DecidableEq α] in
theorem dummySlot_spec (z : ↥(dummies α T)) : z.val = Sum.inr (dummySlot z) := by
  obtain ⟨k,hk⟩ := (mem_dummies _).mp z.prop
  unfold dummySlot
  rw [hk]

/-- The exceptional endpoints of a piece with row `row`. -/
def rowEndpoint (row : Fin T → α × α) (p : Bool × ↥(dummies α T)) : α ⊕ Fin T :=
  if p.1 then Sum.inl (row (dummySlot p.2)).2 else Sum.inl (row (dummySlot p.2)).1

theorem rowEndpoint_injective (row : Fin T → α × α)
    (hl : ∀ k, (row k).1 ≠ (row k).2)
    (hd : ∀ k l, k ≠ l → Disjoint (pairEnds (row k)) (pairEnds (row l))) :
    Function.Injective (rowEndpoint row) := by
  classical
  have hslot : Function.Injective (dummySlot (α := α) (T := T)) := by
    intro z z' h
    apply Subtype.ext
    rw [dummySlot_spec z,dummySlot_spec z',h]
  rintro ⟨b,z⟩ ⟨b',z'⟩ h
  simp only [rowEndpoint] at h
  have key : ∀ (c c' : Bool) (k l : Fin T),
      (if c then (row k).2 else (row k).1) = (if c' then (row l).2 else (row l).1) → k = l := by
    intro c c' k l hkl
    by_contra hne
    have hx : (if c then (row k).2 else (row k).1) ∈ pairEnds (row k) := by
      cases c <;> simp [mem_pairEnds]
    have hy : (if c' then (row l).2 else (row l).1) ∈ pairEnds (row l) := by
      cases c' <;> simp [mem_pairEnds]
    exact disjoint_left.mp (hd k l hne) hx (hkl ▸ hy)
  have h' : (if b then (row (dummySlot z)).2 else (row (dummySlot z)).1) =
      (if b' then (row (dummySlot z')).2 else (row (dummySlot z')).1) := by
    cases b <;> cases b' <;> simpa using h
  have hzz := key b b' _ _ h'
  have hz : z = z' := hslot hzz
  subst hz
  cases b <;> cases b'
  · rfl
  · exact absurd (by simpa using h') (hl (dummySlot z))
  · exact absurd (by simpa using h'.symm) (hl (dummySlot z))
  · rfl

end CKLOT
