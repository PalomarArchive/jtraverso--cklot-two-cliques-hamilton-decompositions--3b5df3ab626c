/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Thm133Combine

@[expose] public section

/-!
# P4d: both sides of a small cut are even

`p4d_even_sides_of_cut_lt`: in a `D`-regular graph with `D ≥ n - 2⌊n/4⌋ - 1`, a cut `S` with
both sides nonempty and fewer than `D` edges has `|S| = |Sᶜ| = n/2` with `4 ∣ n`, so both
sides are even (the proof of `even_card_of_cut_lt`). Used for the parity of the cycles of the
matching exceptional systems (Step 8).
-/

namespace CKLOT

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Both sides of a small cut are even.** -/
theorem p4d_even_sides_of_cut_lt (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
    (hreg : ∀ v, G.degree v = D)
    (hD : Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D) {S : Finset V}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (hlt : #(pairs G S Sᶜ) < D) :
    Even #S ∧ Even #Sᶜ := by
  have hbig : ∀ T : Finset V, T.Nonempty → #(pairs G T Tᶜ) < D → D + 1 ≤ #T := by
    intro T hT hTl
    by_contra hk
    push Not at hk
    have hge := card_pairs_compl_ge G (D := D) (fun v => (hreg v).ge) T
    have h1 : 1 ≤ #T := card_pos.mpr hT
    -- `(D + 1 - k) k ≥ D` for `1 ≤ k ≤ D`
    have h2 : D ≤ (D + 1 - #T) * #T := by
      obtain ⟨k, hk'⟩ : ∃ k, #T = k + 1 := ⟨#T - 1, by omega⟩
      rw [hk']
      have : D + 1 - (k + 1) = D - k := by omega
      rw [this]
      have hkD : k + 1 ≤ D := by omega
      obtain ⟨c, hc⟩ : ∃ c, D = k + 1 + c := ⟨D - (k + 1), by omega⟩
      subst hc
      rw [show k + 1 + c - k = c + 1 by omega]
      nlinarith
    omega
  have hS' := hbig S hS hlt
  have hcomp : #(pairs G Sᶜ Sᶜᶜ) = #(pairs G S Sᶜ) := by
    rw [compl_compl]
    have hmap : pairs G Sᶜ S = (pairs G S Sᶜ).map (Equiv.prodComm V V).toEmbedding := by
      ext p
      rw [mem_map_equiv]
      simp only [pairs, mem_filter, mem_univ, true_and, Equiv.prodComm_symm,
        Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3.symm⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3.symm⟩
    rw [hmap, card_map]
  have hSc' := hbig Sᶜ hSc (by rw [hcomp]; exact hlt)
  have hsum : #S + #Sᶜ = Fintype.card V := by
    rw [← card_union_of_disjoint disjoint_compl_right, union_compl, card_univ]
  have hn4 : Fintype.card V % 4 = 0 ∧ #S = Fintype.card V / 2 := by omega
  exact ⟨⟨Fintype.card V / 4, by omega⟩, ⟨Fintype.card V / 4, by omega⟩⟩

end CKLOT
