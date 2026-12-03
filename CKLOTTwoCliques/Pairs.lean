/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseHamDecomp.Robust

/-!
# Counting adjacent ordered pairs

`pairs G A B` is the set of ordered pairs `(a, b)` with `a ∈ A`, `b ∈ B` and `a ~ b`.
`e(A) = |pairs G A A| / 2` and `e(A, V ∖ A) = |pairs G A Aᶜ|`.

* `card_pairs`: `|pairs G A B| = ∑_{a ∈ A} |N(a) ∩ B|`;
* `card_pairs_comm`: `|pairs G A B| = |pairs G B A|`;
* `card_pairs_le_of_symmDiff`: moving the vertices of `D` changes `|pairs G A Aᶜ|` and
  `|pairs G A A|` by at most `2 n |D|`.
-/

@[expose] public section

namespace CKLOT

open OverfullWork.PrunedCore Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Ordered adjacent pairs from `A` to `B`. -/
def pairs (A B : Finset V) : Finset (V × V) :=
  univ.filter fun p => p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2

theorem card_pairs (A B : Finset V) : #(pairs G A B) = ∑ a ∈ A, neighboursIn G B a := by
  have h1 : pairs G A B = (A ×ˢ B).filter (fun p => G.Adj p.1 p.2) := by
    ext p; simp [pairs, and_assoc]
  rw [h1, card_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [← card_filter]
  unfold neighboursIn
  congr 1
  ext b
  simp [SimpleGraph.mem_neighborFinset, and_comm]

theorem card_pairs_comm (A B : Finset V) : #(pairs G A B) = #(pairs G B A) := by
  refine card_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_) (fun p _ q _ h => ?_) (fun q hq => ?_)
  · simp only [pairs, mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · refine ⟨(q.2, q.1), ?_, rfl⟩
    simp only [pairs, mem_filter, mem_univ, true_and] at hq ⊢
    exact ⟨hq.2.1, hq.1, hq.2.2.symm⟩

theorem card_pairs_le_mul (A B : Finset V) : #(pairs G A B) ≤ #A * #B := by
  rw [card_pairs]
  calc ∑ a ∈ A, neighboursIn G B a ≤ ∑ _a ∈ A, #B :=
        sum_le_sum fun a _ => DenseHamDecomp.neighboursIn_le_card G B a
    _ = #A * #B := by rw [sum_const, smul_eq_mul]

/-- The pairs touching a set `D` of vertices. -/
theorem card_touching_le (D : Finset V) :
    #((univ : Finset (V × V)).filter fun p => p.1 ∈ D ∨ p.2 ∈ D) ≤ 2 * Fintype.card V * #D := by
  have h : (univ : Finset (V × V)).filter (fun p => p.1 ∈ D ∨ p.2 ∈ D) ⊆
      (D ×ˢ univ) ∪ (univ ×ˢ D) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    simp only [mem_union, mem_product, mem_univ, and_true, true_and]
    exact hp
  refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
  rw [card_product, card_product, card_univ]
  nlinarith

theorem card_pairs_compl_le (A S : Finset V) :
    #(pairs G A Aᶜ) ≤ #(pairs G S Sᶜ) + 2 * Fintype.card V * #(symmDiff A S) := by
  have h : pairs G A Aᶜ ⊆ pairs G S Sᶜ ∪
      (univ : Finset (V × V)).filter (fun p => p.1 ∈ symmDiff A S ∨ p.2 ∈ symmDiff A S) := by
    intro p hp
    simp only [pairs, mem_filter, mem_univ, true_and, mem_compl] at hp
    simp only [pairs, mem_union, mem_filter, mem_univ, true_and, mem_compl, mem_symmDiff]
    by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S
    · right; right; exact Or.inr ⟨h2, hp.2.1⟩
    · left; exact ⟨h1, h2, hp.2.2⟩
    · right; left; exact Or.inl ⟨hp.1, h1⟩
    · right; left; exact Or.inl ⟨hp.1, h1⟩
  exact (card_le_card h).trans ((card_union_le _ _).trans (by
    have := card_touching_le (symmDiff A S); omega))

theorem card_pairs_self_le (A S : Finset V) :
    #(pairs G A A) ≤ #(pairs G S S) + 2 * Fintype.card V * #(symmDiff A S) := by
  have h : pairs G A A ⊆ pairs G S S ∪
      (univ : Finset (V × V)).filter (fun p => p.1 ∈ symmDiff A S ∨ p.2 ∈ symmDiff A S) := by
    intro p hp
    simp only [pairs, mem_filter, mem_univ, true_and] at hp
    simp only [pairs, mem_union, mem_filter, mem_univ, true_and, mem_symmDiff]
    by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S
    · left; exact ⟨h1, h2, hp.2.2⟩
    · right; right; exact Or.inl ⟨hp.2.1, h2⟩
    · right; left; exact Or.inl ⟨hp.1, h1⟩
    · right; left; exact Or.inl ⟨hp.1, h1⟩
  exact (card_le_card h).trans ((card_union_le _ _).trans (by
    have := card_touching_le (symmDiff A S); omega))

/-- Any set can be resized to any size `m ≤ n` by changing `|m - |S||` vertices. -/
theorem exists_resize (S : Finset V) {m : ℕ} (hm : m ≤ Fintype.card V) :
    ∃ A : Finset V, #A = m ∧ #(symmDiff A S) = max m #S - min m #S := by
  rcases le_total m #S with h | h
  · obtain ⟨A, hAS, hA⟩ := exists_subset_card_eq h
    refine ⟨A, hA, ?_⟩
    rw [symmDiff_of_le hAS, card_sdiff_of_subset hAS, hA]
    omega
  · obtain ⟨A, hSA, hA⟩ := exists_superset_card_eq h (by simpa using hm)
    refine ⟨A, hA, ?_⟩
    rw [symmDiff_of_ge hSA, card_sdiff_of_subset hSA, hA]
    omega

end CKLOT
