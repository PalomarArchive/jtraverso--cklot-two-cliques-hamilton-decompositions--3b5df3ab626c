/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Thm133Pieces
public import CKLOTTwoCliques.TwoCliques.Lemma263
public import CKLOTTwoCliques.TwoCliques.Counting22

@[expose] public section

/-!
# Theorem 1.3.3: combining Lemma 2.6.3 with the rest of the decomposition

`hamMatchDecomp_combine`: the decomposition of `G₀ = H'₁` given by Lemma 2.6.3 (`h` Hamilton
cycles in edge-relation form, `m` perfect matchings) and a decomposition of `G - G₀` into `a`
Hamilton cycles and `b` pairs of even cycles on `X` and `V ∖ X` (the output of Steps 2–8 of
the memoir) together form a `HamMatchDecomp G (h + a) (b·2 + m)`.

Also: `exists_two_max` (the vertices `w₁, w₂` of largest degree in `G[A', B']`) and
`even_card_of_cut_lt` (a cut with fewer than `D` edges in a `D`-regular graph with
`D ≥ n - 2⌊n/4⌋ - 1` has an even side, so it has an even number of edges).
-/

namespace CKLOT

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Combination.** -/
theorem hamMatchDecomp_combine (G G₀ : SimpleGraph V) (X : Finset V) {h m a b : ℕ}
    (T : ℕ → List V) (E : ℕ → V → V → Prop) (M : ℕ → V → V) (h3 : 3 ≤ Fintype.card V)
    (hG₀ : G₀ ≤ G)
    (hT : ∀ s < h, (T s).Nodup ∧ (∀ v, v ∈ T s) ∧ CycChain (E s) (T s) ∧
      ∀ v, #(univ.filter (E s v)) = 2)
    (hEs : ∀ s u v, E s u v → E s v u)
    (hM : ∀ t < m, ∀ v, M t (M t v) = v ∧ M t v ≠ v)
    (hG₀adj : ∀ u v, G₀.Adj u v ↔ (∃ s < h, E s u v) ∨ ∃ t < m, M t u = v)
    (hEdisj : ∀ s < h, ∀ s' < h, s ≠ s' → ∀ u v, E s u v → ¬ E s' u v)
    (hMdisj : ∀ t < m, ∀ t' < m, t ≠ t' → ∀ v, M t v ≠ M t' v)
    (hEM : ∀ s < h, ∀ t < m, ∀ v, ¬ E s v (M t v))
    (T' : Fin a → List V) (TA TB : Fin b → List V)
    (hT' : ∀ i, (T' i).Nodup ∧ (∀ v, v ∈ T' i) ∧ 3 ≤ (T' i).length)
    (hTA : ∀ i, (TA i).Nodup ∧ (∀ v, v ∈ TA i ↔ v ∈ X) ∧ 3 ≤ (TA i).length ∧
      Even (TA i).length)
    (hTB : ∀ i, (TB i).Nodup ∧ (∀ v, v ∈ TB i ↔ v ∉ X) ∧ 3 ≤ (TB i).length ∧
      Even (TB i).length)
    (hrest : ∀ u v, (G.Adj u v ∧ ¬ G₀.Adj u v) ↔
      ∃ c, pieceRel T' TA TB (Fin.elim0 : Fin 0 → V → V) c u v)
    (hrestDisj : ∀ c c' u v, c ≠ c' → pieceRel T' TA TB (Fin.elim0 : Fin 0 → V → V) c u v →
      ¬ pieceRel T' TA TB (Fin.elim0 : Fin 0 → V → V) c' u v) :
    HamMatchDecomp G (h + a) (b * 2 + m) := by
  -- the cycles of Lemma 2.6.3 as `CycAdj`
  have hlen : ∀ s < h, 3 ≤ (T s).length := by
    intro s hs
    have h1 : (T s).toFinset = univ := by
      ext v; simp [(hT s hs).2.1 v]
    rw [← List.toFinset_card_of_nodup (hT s hs).1, h1, card_univ]
    exact h3
  have hEc : ∀ s < h, ∀ u v, E s u v ↔ CycAdj (T s) u v := by
    intro s hs u v
    exact rel_iff_cycAdj_of_card_two (hT s hs).1 (hlen s hs) (hEs s) (hT s hs).2.2.1
      (fun v _ => (hT s hs).2.2.2 v) (fun u _ _ => (hT s hs).2.1 u) u v
  -- the combined families
  let T₁ : Fin h ⊕ Fin a → List V
    | Sum.inl s => T s
    | Sum.inr i => T' i
  let M₁ : Fin m → V → V := fun t => M t
  have hT₁ : ∀ i, (T₁ i).Nodup ∧ (∀ v, v ∈ T₁ i) ∧ 3 ≤ (T₁ i).length := by
    rintro (s | i)
    · exact ⟨(hT s s.isLt).1, (hT s s.isLt).2.1, hlen s s.isLt⟩
    · exact hT' i
  have hM₁ : ∀ t v, M₁ t (M₁ t v) = v ∧ M₁ t v ≠ v := fun t v => hM t t.isLt v
  -- relations of the combined pieces
  have hrel : ∀ (c : (Fin h ⊕ Fin a) ⊕ Fin b ⊕ Fin m) u v, pieceRel T₁ TA TB M₁ c u v ↔
      match c with
      | Sum.inl (Sum.inl s) => E s u v
      | Sum.inl (Sum.inr i) => pieceRel T' TA TB (Fin.elim0 : Fin 0 → V → V) (Sum.inl i) u v
      | Sum.inr (Sum.inl i) => pieceRel T' TA TB (Fin.elim0 : Fin 0 → V → V)
          (Sum.inr (Sum.inl i)) u v
      | Sum.inr (Sum.inr t) => M t u = v := by
    rintro ((s | i) | i | t) u v
    · exact (hEc s s.isLt u v).symm
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
  have hG₀side : ∀ (c : (Fin h ⊕ Fin a) ⊕ Fin b ⊕ Fin m) u v, pieceRel T₁ TA TB M₁ c u v →
      ((∃ s : Fin h, c = Sum.inl (Sum.inl s)) ∨ (∃ t : Fin m, c = Sum.inr (Sum.inr t))) →
      G₀.Adj u v := by
    rintro c u v hc (⟨s, rfl⟩ | ⟨t, rfl⟩)
    · rw [hrel] at hc
      exact (hG₀adj u v).mpr (Or.inl ⟨s, s.isLt, hc⟩)
    · rw [hrel] at hc
      exact (hG₀adj u v).mpr (Or.inr ⟨t, t.isLt, hc⟩)
  have hrestSide : ∀ (c : (Fin h ⊕ Fin a) ⊕ Fin b ⊕ Fin m) u v, pieceRel T₁ TA TB M₁ c u v →
      ((∃ i : Fin a, c = Sum.inl (Sum.inr i)) ∨ (∃ i : Fin b, c = Sum.inr (Sum.inl i))) →
      G.Adj u v ∧ ¬ G₀.Adj u v := by
    rintro c u v hc (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · rw [hrel] at hc
      exact (hrest u v).mpr ⟨_, hc⟩
    · rw [hrel] at hc
      exact (hrest u v).mpr ⟨_, hc⟩
  have hX := hamMatchDecomp_of_pieces G X T₁ TA TB M₁ hT₁ hTA hTB hM₁ ?_ ?_
  · simpa [Fintype.card_sum, Fintype.card_fin] using hX
  · -- every edge of `G` is in exactly one piece
    intro u v
    constructor
    · intro huv
      by_cases h0 : G₀.Adj u v
      · rcases (hG₀adj u v).mp h0 with ⟨s, hs, hE⟩ | ⟨t, ht, hMt⟩
        · exact ⟨Sum.inl (Sum.inl ⟨s, hs⟩), (hrel _ u v).mpr hE⟩
        · exact ⟨Sum.inr (Sum.inr ⟨t, ht⟩), (hrel _ u v).mpr hMt⟩
      · obtain ⟨c, hc⟩ := (hrest u v).mp ⟨huv, h0⟩
        rcases c with i | i | t
        · exact ⟨Sum.inl (Sum.inr i), (hrel _ u v).mpr hc⟩
        · exact ⟨Sum.inr (Sum.inl i), (hrel _ u v).mpr hc⟩
        · exact t.elim0
    · rintro ⟨c, hc⟩
      rcases c with (s | i) | i | t
      · exact hG₀ (hG₀side _ u v hc (Or.inl ⟨s, rfl⟩))
      · exact (hrestSide _ u v hc (Or.inl ⟨i, rfl⟩)).1
      · exact (hrestSide _ u v hc (Or.inr ⟨i, rfl⟩)).1
      · exact hG₀ (hG₀side _ u v hc (Or.inr ⟨t, rfl⟩))
  · -- disjointness
    intro c c' u v hne hc hc'
    rcases c with (s | i) | i | t <;> rcases c' with (s' | i') | i' | t'
    -- Lemma 2.6.3 cycles and matchings among themselves
    · rw [hrel] at hc hc'
      exact hEdisj s s.isLt s' s'.isLt (fun h => hne (by rw [Fin.ext h])) u v hc hc'
    · exact (hrestSide _ u v hc' (Or.inl ⟨i', rfl⟩)).2 (hG₀side _ u v hc (Or.inl ⟨s, rfl⟩))
    · exact (hrestSide _ u v hc' (Or.inr ⟨i', rfl⟩)).2 (hG₀side _ u v hc (Or.inl ⟨s, rfl⟩))
    · rw [hrel] at hc hc'
      subst hc'
      exact hEM s s.isLt t' t'.isLt u hc
    · exact (hrestSide _ u v hc (Or.inl ⟨i, rfl⟩)).2 (hG₀side _ u v hc' (Or.inl ⟨s', rfl⟩))
    · rw [hrel] at hc hc'
      exact hrestDisj (Sum.inl i) (Sum.inl i') u v (fun h => hne (by
        rw [Sum.inl_injective h])) hc hc'
    · rw [hrel] at hc hc'
      exact hrestDisj (Sum.inl i) (Sum.inr (Sum.inl i')) u v Sum.inl_ne_inr hc hc'
    · exact (hrestSide _ u v hc (Or.inl ⟨i, rfl⟩)).2 (hG₀side _ u v hc' (Or.inr ⟨t', rfl⟩))
    · exact (hrestSide _ u v hc (Or.inr ⟨i, rfl⟩)).2 (hG₀side _ u v hc' (Or.inl ⟨s', rfl⟩))
    · rw [hrel] at hc hc'
      exact hrestDisj (Sum.inr (Sum.inl i)) (Sum.inl i') u v Sum.inr_ne_inl hc hc'
    · rw [hrel] at hc hc'
      exact hrestDisj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i')) u v (fun h => hne (by
        rw [Sum.inl_injective (Sum.inr_injective h)])) hc hc'
    · exact (hrestSide _ u v hc (Or.inr ⟨i, rfl⟩)).2 (hG₀side _ u v hc' (Or.inr ⟨t', rfl⟩))
    · rw [hrel] at hc hc'
      subst hc
      have hsym : E s' (M t u) u := hEs s' _ _ hc'
      have hinv := (hM t t.isLt u).1
      have := hEM s' s'.isLt t t.isLt (M t u)
      rw [hinv] at this
      exact this hsym
    · exact (hrestSide _ u v hc' (Or.inl ⟨i', rfl⟩)).2 (hG₀side _ u v hc (Or.inr ⟨t, rfl⟩))
    · exact (hrestSide _ u v hc' (Or.inr ⟨i', rfl⟩)).2 (hG₀side _ u v hc (Or.inr ⟨t, rfl⟩))
    · rw [hrel] at hc hc'
      exact hMdisj t t.isLt t' t'.isLt (fun h => hne (by rw [Fin.ext h])) u (hc.trans hc'.symm)

/-- The two vertices of largest degree. -/
theorem exists_two_max (f : V → ℕ) (h2 : 2 ≤ Fintype.card V) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ (∀ v, f v ≤ f w₁) ∧ ∀ v, v ≠ w₁ → f v ≤ f w₂ := by
  have hne : (univ : Finset V).Nonempty := univ_nonempty_iff.mpr (by
    rw [← Fintype.card_pos_iff]; omega)
  obtain ⟨w₁, -, hw₁⟩ := exists_max_image univ f hne
  have hne' : (univ.erase w₁).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ _), card_univ]; omega
  obtain ⟨w₂, hw₂m, hw₂⟩ := exists_max_image (univ.erase w₁) f hne'
  exact ⟨w₁, w₂, fun h => (mem_erase.mp hw₂m).1 h.symm, fun v => hw₁ v (mem_univ _),
    fun v hv => hw₂ v (mem_erase.mpr ⟨hv, mem_univ _⟩)⟩

/-- **Small cuts are even** (Proposition 2.2.1(ii)): in a `D`-regular graph with
`D ≥ n - 2⌊n/4⌋ - 1`, a cut `S` (both sides nonempty) with fewer than `D` edges has
`|S| = n/2` even, hence an even number of edges. -/
theorem even_card_of_cut_lt (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
    (hreg : ∀ v, G.degree v = D)
    (hD : Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D) {S : Finset V}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (hlt : #(pairs G S Sᶜ) < D) :
    Even #(pairs G S Sᶜ) := by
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
  have hSeven : ¬ Odd #S := by
    rw [Nat.not_odd_iff_even]
    exact ⟨Fintype.card V / 4, by omega⟩
  rw [← Nat.not_odd_iff_even, odd_card_pairs_compl_iff G hreg S]
  exact fun h => hSeven h.1

end CKLOT
