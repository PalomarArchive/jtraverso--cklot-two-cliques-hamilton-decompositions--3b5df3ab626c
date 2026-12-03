/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Lemma263
public import CKLOTTwoCliques.TwoCliques.BridgeExtendMES

/-!
# Lemma 2.6.3 of CKLOT (unconditional)

`lemma_2_6_3`: `lemma_2_6_3_of_mes` with Lemma 2.6.2 for matching exceptional systems supplied by
`exists_extend_mes` (whose statement is `MESExtension263`).
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

universe u

theorem mesExtension263 : MESExtension263.{u} := exists_extend_mes.{u}

/-- **Lemma 2.6.3** (CKLOT). -/
theorem lemma_2_6_3 :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {D : ℕ} {ε₀ : ℝ} {K : ℕ} {A A₀ B B₀ : Finset V} {w₁ w₂ : V} (ñ : ℕ),
      N ≤ Fintype.card V →
      (∀ v, G.degree v = D) → Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D →
      IsFramework G ε₀ K A A₀ B B₀ →
      (∀ v, 2 * edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ D) →
      w₁ ≠ w₂ →
      (∀ v, edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) w₁) →
      (∀ v, v ≠ w₁ →
        edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) w₂) →
      0 ≤ ε₀ → ε₀ ≤ 1 / 64 → 256 ≤ Fintype.card V → 4 ≤ √ε₀ * Fintype.card V →
      ε₀ * Fintype.card V + 1 ≤ ñ → 8 ≤ ñ → 12 * ñ ≤ D →
      √ε₀ * Fintype.card V + 2 * ñ + ε₀ * Fintype.card V + 2 ≤ (D : ℝ) / 2 →
      100 * ñ ≤ Fintype.card V →
      ε₀ * Fintype.card V + 1 ≤ (1/1000 : ℝ)^4 * (Fintype.card V / 4) →
      Concl263 G D A A₀ B B₀ w₁ w₂ ñ :=
  lemma_2_6_3_of_mes mesExtension263.{u}

end CKLOT
