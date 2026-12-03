/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

/-!
# Steps of a family of side cycles

On one side of the two-cliques scheme, the robust decomposition gives permutations `σ c` (one per
label `c`) sending the start of every pair of the row `rows c` to its end, whose other arcs are
exactly the arcs of an antisymmetric digraph `O` (the oriented leftover plus the reserve), each used
by one cycle. The pairs of a row are fictive (they belong to the exceptional system `c`) or
padding (real edges, not in `O` in either direction, pairwise distinct as undirected edges).

A *step* of `σ c` is an arc `x → σ c x` whose tail is not a fictive start. Steps of distinct
cycles are distinct, no two steps are reverse to each other, every step is an arc of `O` or a
padding pair, and every arc of `O` and every padding pair is a step.
-/

namespace CKLOT

variable {α ι : Type*} {T : ℕ}

theorem step_classify (σ : ι → Equiv.Perm α) (rows : ι → Fin T → α × α) (fict : ι → α → Prop)
    (O : Digraph α) (h1 : ∀ c k, σ c (rows c k).1 = (rows c k).2)
    (h3 : ∀ x y, O.Adj x y ↔ ∃ c, (∀ k, (rows c k).1 ≠ x) ∧ σ c x = y)
    {c : ι} {x y : α} (hx : ¬ fict c x) (hy : σ c x = y) :
    ((∀ k, (rows c k).1 ≠ x) ∧ O.Adj x y) ∨
      ∃ k, (rows c k).1 = x ∧ (rows c k).2 = y ∧ ¬ fict c (rows c k).1 := by
  by_cases hk : ∃ k, (rows c k).1 = x
  · obtain ⟨k,hk⟩ := hk
    right
    refine ⟨k,hk,?_,by rw [hk]; exact hx⟩
    rw [←hy,←hk,h1]
  · push_neg at hk
    exact Or.inl ⟨hk,(h3 x y).mpr ⟨c,hk,hy⟩⟩

/-- Steps of distinct cycles are distinct, and no two steps are reverse to each other. -/
theorem steps_disjoint (σ : ι → Equiv.Perm α) (rows : ι → Fin T → α × α) (fict : ι → α → Prop)
    (O : Digraph α) (h1 : ∀ c k, σ c (rows c k).1 = (rows c k).2)
    (h2 : ∀ c c' x, c ≠ c' → (∀ k, (rows c k).1 ≠ x) → (∀ k, (rows c' k).1 ≠ x) →
      σ c x ≠ σ c' x)
    (h3 : ∀ x y, O.Adj x y ↔ ∃ c, (∀ k, (rows c k).1 ≠ x) ∧ σ c x = y)
    (h5 : ∀ c k, ¬ fict c (rows c k).1 →
      ¬ O.Adj (rows c k).1 (rows c k).2 ∧ ¬ O.Adj (rows c k).2 (rows c k).1)
    (h6 : ∀ x y, ¬ (O.Adj x y ∧ O.Adj y x))
    (h7 : ∀ c k c' k', ¬ fict c (rows c k).1 → ¬ fict c' (rows c' k').1 →
      s((rows c k).1,(rows c k).2) = s((rows c' k').1,(rows c' k').2) → c = c' ∧ k = k')
    (h8 : ∀ c k, (rows c k).1 ≠ (rows c k).2) :
    (∀ c c' x y, ¬ fict c x → σ c x = y → ¬ fict c' x → σ c' x = y → c = c') ∧
      (∀ c c' x y, ¬ fict c x → σ c x = y → ¬ fict c' y → σ c' y = x → False) := by
  constructor
  · intro c c' x y hx hy hx' hy'
    by_contra hcc
    rcases step_classify σ rows fict O h1 h3 hx hy with ⟨hn,ho⟩ | ⟨k,hk1,hk2,hkf⟩ <;>
      rcases step_classify σ rows fict O h1 h3 hx' hy' with ⟨hn',ho'⟩ | ⟨k',hk1',hk2',hkf'⟩
    · exact h2 c c' x hcc hn hn' (hy.trans hy'.symm)
    · exact (h5 c' k' hkf').1 (by rw [hk1',hk2']; exact ho)
    · exact (h5 c k hkf).1 (by rw [hk1,hk2]; exact ho')
    · exact hcc (h7 c k c' k' hkf hkf' (by rw [hk1,hk2,hk1',hk2'])).1
  · intro c c' x y hx hy hx' hy'
    rcases step_classify σ rows fict O h1 h3 hx hy with ⟨hn,ho⟩ | ⟨k,hk1,hk2,hkf⟩ <;>
      rcases step_classify σ rows fict O h1 h3 hx' hy' with ⟨hn',ho'⟩ | ⟨k',hk1',hk2',hkf'⟩
    · exact h6 x y ⟨ho,ho'⟩
    · exact (h5 c' k' hkf').2 (by rw [hk1',hk2']; exact ho)
    · exact (h5 c k hkf).2 (by rw [hk1,hk2]; exact ho')
    · obtain ⟨rfl,rfl⟩ := h7 c k c' k' hkf hkf' (by rw [hk1,hk2,hk1',hk2']; exact Sym2.eq_swap)
      exact h8 c k (hk1.trans hk2'.symm)

end CKLOT
