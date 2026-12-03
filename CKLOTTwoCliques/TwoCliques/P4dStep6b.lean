/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.EllExact
public import CKLOTTwoCliques.TwoCliques.P4dRowsJ

@[expose] public section

/-!
# P4d, Step 6 (end): Lemma 2.6.2 on the non-localized systems of the second application

`exists_h2`: in a graph `G₄` whose sides `A`, `B` have minimum degree `≥ 4/5·|A|`, `4/5·|B|`,
the systems `J i i' s` with `s ∈ [L - r, L)` (the `K²r` non-localized systems of the second
application of Lemmas 2.7.3–2.7.5; each an HES or an MES, paths in `G₄`, pairwise edge-disjoint)
extend to Hamilton cycles (HES) resp. pairs of cycles on `A ∪ A₀`, `B ∪ B₀` (MES), by
`exists_extend_mixed_ell_exact` (Lemma 2.6.2). The family is indexed by `Fin K × Fin K × Fin r`
(`x ↦ J x.1 x.2.1 (L - r + x.2.2)`); the edge relations are the cycle adjacencies, edges of `G₄`,
pairwise disjoint, and use only side edges and the edges of their own system.
-/

namespace CKLOT

open Finset
open scoped Classical

universe u

/-- The empty exceptional system (a filler outside the range of a family). -/
def p4d_emptySys (V : Type*) : ExcSys V := ⟨0, Fin.elim0, Fin.elim0, 0, Fin.elim0, 0, Fin.elim0⟩

set_option maxHeartbeats 2000000 in
/-- **Lemma 2.6.2 for the non-localized systems of the second application.** -/
theorem exists_h2 :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G₄ : SimpleGraph V)
      [DecidableRel G₄.Adj] (A A₀ B B₀ : Finset V) {K : ℕ} (J : Fin K → Fin K → ℕ → ExcSys V)
      (L r : ℕ) (ε₀ : ℝ),
      N ≤ #A → N ≤ #B → Disjoint A B → Disjoint A (A₀ ∪ B₀) → Disjoint B (A₀ ∪ B₀) →
      Disjoint A₀ B₀ → r ≤ L →
      (∀ v ∈ A, (4/5 : ℝ) * #A ≤ #(A.filter (G₄.Adj v ·))) →
      (∀ v ∈ B, (4/5 : ℝ) * #B ≤ #(B.filter (G₄.Adj v ·))) →
      40 * (K * (K * r)) ≤ #A → 40 * (K * (K * r)) ≤ #B →
      √ε₀ * Fintype.card V / 2 + #(A₀ ∪ B₀) ≤ (1/4000 : ℝ)^4 * #A →
      √ε₀ * Fintype.card V / 2 + #(A₀ ∪ B₀) ≤ (1/4000 : ℝ)^4 * #B →
      (∀ i i', ∀ s < L, IsHES A A₀ B B₀ ε₀ (Fintype.card V) (J i i' s) ∨
        IsMES A A₀ B B₀ (J i i' s)) →
      (∀ i i', ∀ s < L, ∀ q ∈ (J i i' s).paths, Link G₄.Adj q.src q.inner q.tgt) →
      (∀ i i' j j', ∀ s < L, ∀ s' < L, (i, i', s) ≠ (j, j', s') →
        ∀ e ∈ (J i i' s).edges, e ∉ (J j j' s').edges) →
      ∃ (T TA TB : Fin K × Fin K × Fin r → List V) (E : Fin K × Fin K × Fin r → V → V → Prop),
        (∀ x, 0 < (J x.1 x.2.1 (L - r + x.2.2)).ℓ → (T x).Nodup ∧
          (∀ v, v ∈ T x ↔ v ∈ A ∪ B ∪ (A₀ ∪ B₀)) ∧ CycChain (E x) (T x)) ∧
        (∀ x, (J x.1 x.2.1 (L - r + x.2.2)).ℓ = 0 →
          (TA x).Nodup ∧ (∀ v, v ∈ TA x ↔ v ∈ A ∪ A₀) ∧ CycChain (E x) (TA x) ∧
          (TB x).Nodup ∧ (∀ v, v ∈ TB x ↔ v ∈ B ∪ B₀) ∧ CycChain (E x) (TB x)) ∧
        (∀ x u v, E x u v → G₄.Adj u v) ∧ (∀ x u v, E x u v → E x v u) ∧
        (∀ x y u v, x ≠ y → E x u v → ¬ E y u v) ∧
        (∀ x u v, E x u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨
          s(u, v) ∈ (J x.1 x.2.1 (L - r + x.2.2)).edges) ∧
        (∀ x u v, G₄.Adj u v → s(u, v) ∈ (J x.1 x.2.1 (L - r + x.2.2)).edges → E x u v) ∧
        (∀ x, 0 < (J x.1 x.2.1 (L - r + x.2.2)).ℓ → ∀ u v, E x u v ↔ CycAdj (T x) u v) ∧
        (∀ x, (J x.1 x.2.1 (L - r + x.2.2)).ℓ = 0 → ∀ u v,
          E x u v ↔ CycAdj (TA x) u v ∨ CycAdj (TB x) u v) := by
  obtain ⟨N, hN⟩ := exists_extend_mixed_ell_exact.{u}
  refine ⟨N, ?_⟩
  intro V _ _ G₄ _ A A₀ B B₀ K J L r ε₀ hNA hNB hAB hA0 hB0 h0 hrL hdA hdB hqA hqB hsA hsB hJ
    hlink hdisj
  have hlt : ∀ x : Fin K × Fin K × Fin r, L - r + (x.2.2 : ℕ) < L := fun x => by
    have := x.2.2.isLt; omega
  let e : Fin K × Fin K × Fin r ≃ Fin (K * (K * r)) :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  let sys : Fin K × Fin K × Fin r → ExcSys V := fun x => J x.1 x.2.1 (L - r + x.2.2)
  let J' : ℕ → ExcSys V := fun s =>
    if h : s < K * (K * r) then sys (e.symm ⟨s, h⟩) else p4d_emptySys V
  have hJ' : ∀ s (h : s < K * (K * r)), J' s = sys (e.symm ⟨s, h⟩) := fun s h => dif_pos h
  have hJe : ∀ x, J' (e x : ℕ) = sys x := by
    intro x; rw [hJ' _ (e x).isLt]; simp
  -- the hypotheses of Lemma 2.6.2 for the family `J'`
  have hsysJ : ∀ x, (IsExcCover A A₀ B B₀ (sys x) ∧ 0 < (sys x).ℓ) ∨
      IsMES A A₀ B B₀ (sys x) := by
    intro x
    rcases hJ x.1 x.2.1 _ (hlt x) with h | h
    · exact Or.inl ⟨h.toIsExcCover, h.pos⟩
    · exact Or.inr h
  have hℓ : ∀ x, ((sys x).ℓ : ℝ) ≤ √ε₀ * Fintype.card V / 2 := by
    intro x
    rcases hJ x.1 x.2.1 _ (hlt x) with h | h
    · have h2 := h.es3
      push_cast at h2
      change (((J x.1 x.2.1 (L - r + x.2.2)).ℓ : ℕ) : ℝ) ≤ _
      linarith
    · change (((J x.1 x.2.1 (L - r + x.2.2)).ℓ : ℕ) : ℝ) ≤ _
      rw [h.no_ab]
      push_cast
      have : 0 ≤ √ε₀ * Fintype.card V := by positivity
      linarith
  have hcov : ∀ x, IsExcCover A A₀ B B₀ (sys x) := fun x =>
    (hsysJ x).elim (fun h => h.1) (fun h => h.toIsExcCover)
  have hLx : ∀ x, (((sys x).ℓ + (sys x).na : ℕ) : ℝ) ≤ (1/4000 : ℝ)^4 * #A ∧
      (((sys x).ℓ + (sys x).nb : ℕ) : ℝ) ≤ (1/4000 : ℝ)^4 * #B := by
    intro x
    have ha : ((sys x).na : ℝ) ≤ #(A₀ ∪ B₀) := by exact_mod_cast (hcov x).na_le
    have hb : ((sys x).nb : ℝ) ≤ #(A₀ ∪ B₀) := by exact_mod_cast (hcov x).nb_le
    have := hℓ x
    push_cast
    constructor <;> linarith
  have hsdisj : ∀ x y, ∀ f ∈ (sys x).edges, f ∈ (sys y).edges → x = y := by
    intro x y f hx hy
    by_contra hne
    have hne' : (x.1, x.2.1, L - r + (x.2.2 : ℕ)) ≠ (y.1, y.2.1, L - r + (y.2.2 : ℕ)) := by
      intro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      apply hne
      refine Prod.ext h1 (Prod.ext h2 (Fin.ext ?_))
      omega
    exact hdisj x.1 x.2.1 y.1 y.2.1 _ (hlt x) _ (hlt y) hne' f hx hy
  obtain ⟨T, TA, TB, E, h1, h2, h3, h4, h5, -, h7, h8, h9, h10⟩ :=
    hN G₄ A A₀ B B₀ (K * (K * r)) J' hNA hNB hAB hA0 hB0 h0 hdA hdB hqA hqB
      (fun s hs => by rw [hJ' s hs]; exact hsysJ _)
      (fun s hs => by rw [hJ' s hs]; exact hLx _)
      (fun s hs => by
        rw [hJ' s hs]
        exact hlink _ _ _ (hlt _))
      (fun s hs t ht f hf hf' => by
        rw [hJ' s hs] at hf
        rw [hJ' t ht] at hf'
        have := hsdisj _ _ f hf hf'
        have := congrArg e this
        simp only [Equiv.apply_symm_apply, Fin.mk.injEq] at this
        exact this)
  refine ⟨fun x => T (e x), fun x => TA (e x), fun x => TB (e x), fun x => E (e x),
    fun x hx => ?_, fun x hx => ?_, fun x => h3 _ (e x).isLt, fun x => h4 _,
    fun x y u v hxy => h5 _ (e x).isLt _ (e y).isLt u v (fun h => hxy (e.injective (Fin.ext h))),
    fun x u v huv => ?_, fun x u v huv hf => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have := h1 _ (e x).isLt (by rw [hJe]; exact hx); exact this
  · have := h2 _ (e x).isLt (by rw [hJe]; exact hx); exact this
  · have := h7 (e x) u v huv; rw [hJe] at this; exact this
  · exact h8 (e x) u v huv (by rw [hJe]; exact hf)
  · exact h9 _ (e x).isLt (by rw [hJe]; exact hx)
  · exact h10 _ (e x).isLt (by rw [hJe]; exact hx)

end CKLOT
