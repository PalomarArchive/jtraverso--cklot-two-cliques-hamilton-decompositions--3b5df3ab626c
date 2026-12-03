/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.EllExactMu
public import CKLOTTwoCliques.TwoCliques.P4dGroups

@[expose] public section

/-!
# P4d, Step 7: Lemma 2.5.4 on the localized systems of the second application

`exists_h3`: `exists_approx_decomposition_ell_mu_exact` (Lemma 2.5.4, density deficit `μ₀`)
applied to the `K₂² L'` localized systems `J i i' s` (`s < L'`, localized at `(A_i, B_{i'})`)
of the second application, `K₂ = 2K' + 1`, with the groups `p4d_grp` (`P4dGroups`): a group has
at most `K₂ (K₂ L'/K' + 2)` systems, and at most `K₂ L'/K' + 2K₂` with a given `A`- or
`B`-cluster. The family of cycles is indexed by `Fin K₂ × Fin K₂ × Fin L'`.
-/

namespace CKLOT

open Finset
open scoped Classical

universe u

set_option maxHeartbeats 2000000 in
/-- **Lemma 2.5.4 for the localized systems of the second application.** -/
theorem exists_h3 (K' : ℕ) (hK' : 2 ≤ K') (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1 / 16) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G₅ : SimpleGraph V)
      [DecidableRel G₅.Adj] (m L' Lℓ r' : ℕ) (ε₀ θ ρ μ₀ : ℝ) (A₀ B₀ : Finset V)
      (Acl Bcl : Fin (2 * K' + 1) → Finset V)
      (J : Fin (2 * K' + 1) → Fin (2 * K' + 1) → ℕ → ExcSys V),
      N ≤ m → IsKMPartition (2 * K' + 1) m ε₀ A₀ B₀ Acl Bcl →
      (∀ a b, a ≠ b → ∀ v ∈ Acl a, (1 - μ₀ - θ) * m ≤ (#((Acl b).filter (G₅.Adj v ·)) : ℝ) ∧
        (#((Acl b).filter (G₅.Adj v ·)) : ℝ) ≤ (1 - μ₀ + θ) * m) →
      (∀ a b, a ≠ b → ∀ v ∈ Bcl a, (1 - μ₀ - θ) * m ≤ (#((Bcl b).filter (G₅.Adj v ·)) : ℝ) ∧
        (#((Bcl b).filter (G₅.Adj v ·)) : ℝ) ≤ (1 - μ₀ + θ) * m) →
      (∀ i i', ∀ s < L', IsExcCover (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ (J i i' s) ∧
        (J i i' s).IsLocalized A₀ B₀ (Acl i) (Bcl i') ∧
        (0 < (J i i' s).ℓ ∨ IsMES (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ (J i i' s))) →
      (∀ i i', ∀ s < L', ∀ q ∈ (J i i' s).paths, Link G₅.Adj q.src q.inner q.tgt) →
      (∀ i i' j j', ∀ s < L', ∀ s' < L', (i, i', s) ≠ (j, j', s') →
        ∀ e ∈ (J i i' s).edges, e ∉ (J j j' s').edges) →
      (∀ i i', ∀ s < L', (J i i' s).ℓ + (J i i' s).na ≤ Lℓ ∧
        (J i i' s).ℓ + (J i i' s).nb ≤ Lℓ) →
      (2 * K' + 1) * L' / K' + 2 * (2 * K' + 1) ≤ r' * (m / Lℓ) →
      0 ≤ θ → 0 ≤ μ₀ → μ₀ + θ + ((K' * r' : ℕ) : ℝ) / m ≤ (1 / 10240) ^ 2 / 4 →
      (((2 * K' + 1) * L' / K' + 2 * (2 * K' + 1) : ℕ) : ℝ) ≤ (1 / 10240) ^ 2 * p * m / 4 →
      ((2 * Lℓ : ℕ) : ℝ) ≤ m / 16 →
      θ + 2 * p + (2 * (((2 * K' + 1) * L' / K' + 2 * (2 * K' + 1) : ℕ) : ℝ) + 2) / m ≤
        ρ / 8 →
      ρ ≤ 1 / 8 →
      (((2 * K' + 1) * ((2 * K' + 1) * L' / K' + 2) : ℕ) : ℝ) ≤
        (1 - μ₀ - ((K' * r' : ℕ) : ℝ) / m - ρ) * m →
      256 / p ^ 2 ≤ m →
      (∀ i i', ∀ s < L', ((J i i' s).ℓ : ℝ) ≤ (p ^ 3 * (1 / 10240) / 32768) ^ 3 * m) →
      ∃ (T TA TB : Fin (2 * K' + 1) × Fin (2 * K' + 1) × Fin L' → List V)
        (E : Fin (2 * K' + 1) × Fin (2 * K' + 1) × Fin L' → V → V → Prop),
        (∀ x, 0 < (J x.1 x.2.1 x.2.2).ℓ → (T x).Nodup ∧ (∀ v, v ∈ T x) ∧
          CycChain (E x) (T x)) ∧
        (∀ x, (J x.1 x.2.1 x.2.2).ℓ = 0 →
          (TA x).Nodup ∧ (∀ v, v ∈ TA x ↔ v ∈ clusterUnion Acl ∪ A₀) ∧
            CycChain (E x) (TA x) ∧
          (TB x).Nodup ∧ (∀ v, v ∈ TB x ↔ v ∈ clusterUnion Bcl ∪ B₀) ∧
            CycChain (E x) (TB x)) ∧
        (∀ x u v, E x u v → G₅.Adj u v) ∧ (∀ x u v, E x u v → E x v u) ∧
        (∀ x y u v, x ≠ y → E x u v → ¬ E y u v) ∧
        (∀ x u v, E x u v → (u ∈ clusterUnion Acl ∧ v ∈ clusterUnion Acl) ∨
          (u ∈ clusterUnion Bcl ∧ v ∈ clusterUnion Bcl) ∨
          s(u, v) ∈ (J x.1 x.2.1 x.2.2).edges) ∧
        (∀ x u v, G₅.Adj u v → s(u, v) ∈ (J x.1 x.2.1 x.2.2).edges → E x u v) ∧
        (∀ x, 0 < (J x.1 x.2.1 x.2.2).ℓ → ∀ u v, E x u v ↔ CycAdj (T x) u v) ∧
        (∀ x, (J x.1 x.2.1 x.2.2).ℓ = 0 → ∀ u v,
          E x u v ↔ CycAdj (TA x) u v ∨ CycAdj (TB x) u v) := by
  obtain ⟨N, hN⟩ := exists_approx_decomposition_ell_mu_exact.{u} K' hK' p hp hp1
  refine ⟨N, ?_⟩
  intro V _ _ G₅ _ m L' Lℓ r' ε₀ θ ρ μ₀ A₀ B₀ Acl Bcl J hNm hKM hdegA hdegB hJ hlink hdisj hL
    hPr hθ hμ₀ hθr hPε hLm hρ hρ8 hq hm hlen
  have hK'0 : 0 < K' := by omega
  have hK₂0 : 0 < 2 * K' + 1 := by omega
  let e : Fin (2 * K' + 1) × Fin (2 * K' + 1) × Fin L' ≃
      Fin ((2 * K' + 1) * ((2 * K' + 1) * L')) :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  let sys : Fin (2 * K' + 1) × Fin (2 * K' + 1) × Fin L' → ExcSys V :=
    fun x => J x.1 x.2.1 x.2.2
  let Jf : Fin ((2 * K' + 1) * ((2 * K' + 1) * L')) → ExcSys V := fun s => sys (e.symm s)
  let cA : Fin ((2 * K' + 1) * ((2 * K' + 1) * L')) → Fin (2 * K' + 1) := fun s => (e.symm s).1
  let cB : Fin ((2 * K' + 1) * ((2 * K' + 1) * L')) → Fin (2 * K' + 1) :=
    fun s => (e.symm s).2.1
  let grp : Fin ((2 * K' + 1) * ((2 * K' + 1) * L')) → Fin K' :=
    fun s => p4d_grp K' hK'0 (e.symm s)
  have hJe : ∀ x, Jf (e x) = sys x := fun x => by simp [Jf]
  -- the group counts
  have hcount : ∀ (Q : Fin (2 * K' + 1) × Fin (2 * K' + 1) × Fin L' → Prop) [DecidablePred Q],
      #(univ.filter fun s : Fin ((2 * K' + 1) * ((2 * K' + 1) * L')) => Q (e.symm s)) ≤
        #(univ.filter Q) := by
    intro Q _
    refine card_le_card_of_injOn (fun s => e.symm s) (fun s hs => ?_) e.symm.injective.injOn
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hs ⊢
    exact hs
  have hPA : ∀ j i, #(univ.filter fun s => grp s = j ∧ cA s = i) ≤
      (2 * K' + 1) * L' / K' + 2 * (2 * K' + 1) := fun j i => by
    convert (hcount fun x => p4d_grp K' hK'0 x = j ∧ x.1 = i).trans
      (p4d_card_grp_cluster_le hK₂0 hK'0 j i).1
  have hPB : ∀ j i, #(univ.filter fun s => grp s = j ∧ cB s = i) ≤
      (2 * K' + 1) * L' / K' + 2 * (2 * K' + 1) := fun j i => by
    convert (hcount fun x => p4d_grp K' hK'0 x = j ∧ x.2.1 = i).trans
      (p4d_card_grp_cluster_le hK₂0 hK'0 j i).2
  have hgrp : ∀ j, (#(univ.filter fun s => grp s = j) : ℝ) ≤
      (1 - μ₀ - ((K' * r' : ℕ) : ℝ) / m - ρ) * m := by
    intro j
    refine le_trans ?_ hq
    have h := (hcount fun x => p4d_grp K' hK'0 x = j).trans (p4d_card_grp hK'0 j)
    have h' : #(univ.filter fun s => grp s = j) ≤ (2 * K' + 1) * ((2 * K' + 1) * L' / K' + 2) := by
      convert h
    exact_mod_cast h'
  have hlt : ∀ x : Fin (2 * K' + 1) × Fin (2 * K' + 1) × Fin L', (x.2.2 : ℕ) < L' :=
    fun x => x.2.2.isLt
  obtain ⟨T, TA, TB, E, h1, h2, h3, h4, h5, -, h7, h8, h9, h10⟩ :=
    hN G₅ m _ ((2 * K' + 1) * L' / K' + 2 * (2 * K' + 1)) Lℓ r' ε₀ θ ρ μ₀ A₀ B₀ Acl Bcl Jf cA
      cB grp hNm hKM hdegA hdegB
      (fun s => hJ _ _ _ (hlt _))
      (fun s => hlink _ _ _ (hlt _))
      (fun s t f hs ht => by
        by_contra hne
        have hne' : ((e.symm s).1, (e.symm s).2.1, ((e.symm s).2.2 : ℕ)) ≠
            ((e.symm t).1, (e.symm t).2.1, ((e.symm t).2.2 : ℕ)) := by
          intro h
          simp only [Prod.mk.injEq] at h
          obtain ⟨ha, hb, hc⟩ := h
          apply hne
          apply e.symm.injective
          exact Prod.ext ha (Prod.ext hb (Fin.ext hc))
        exact hdisj _ _ _ _ _ (hlt _) _ (hlt _) hne' f hs ht)
      (fun s => hL _ _ _ (hlt _)) hPA hPB hPr hθ hμ₀ hθr hPε hLm hρ hρ8 hgrp hm
      (fun s => hlen _ _ _ (hlt _))
  refine ⟨fun x => T (e x), fun x => TA (e x), fun x => TB (e x), fun x => E (e x),
    fun x hx => ?_, fun x hx => ?_, fun x => h3 _, fun x => h4 _,
    fun x y u v hxy => h5 _ _ u v (fun h => hxy (e.injective h)),
    fun x u v huv => ?_, fun x u v huv hf => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact h1 _ (by rw [hJe]; exact hx)
  · exact h2 _ (by rw [hJe]; exact hx)
  · have := h7 (e x) u v huv; rw [hJe] at this; exact this
  · exact h8 (e x) u v huv (by rw [hJe]; exact hf)
  · exact h9 _ (by rw [hJe]; exact hx)
  · exact h10 _ (by rw [hJe]; exact hx)

end CKLOT
