/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.CorSide
public import CKLOTTwoCliques.TwoCliques.BridgeCycAdj

@[expose] public section

/-!
# Theorem 1.3.3, Step 3: assigning localized exceptional systems to the pieces of `G^rob`

The robust decomposition lemma (Corollary 2.9.5) has one exceptional system per piece label:
chord labels `(ρ, h, b)` (round, style, interval) and parity labels `(σ, 0, b')`. The chord system
must be localized at fine clusters `(h, i₁)`, `(h, i₂)` whose coarse positions `i₁, i₂` lie in the
eligible positions `windingEndpointPositions 0` of the interval `b` (one cluster further inside
than in the memoir); the parity system at fine clusters `(h₁, i₁)`, `(h₂, i₂)` with `i₁, i₂`
eligible in the parity interval `b'`. Lemmas 2.7.3–2.7.5 give, for every pair of fine clusters,
`t` systems with the required properties (indices `s < t`).

* `exists_class_embedding`: labels grouped into classes with pairwise disjoint allowed sets `Q g`
  embed injectively into `κ × Fin t`, each label into `Q (class) × Fin t`, as soon as every class
  has at most `|Q g| · t` labels;
* `card_windingEndpointPositions`: `j - 3` eligible positions (`j ≥ 3`);
* `exists_chord_assignment`, `exists_parity_assignment`: the two assignments.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

/-- **Labels into classes.** -/
theorem exists_class_embedding {ι Γ κ : Type*} [Fintype ι] (γ : ι → Γ) (Q : Γ → Finset κ)
    (hQ : ∀ g g', g ≠ g' → Disjoint (Q g) (Q g')) (t : ℕ)
    (hcard : ∀ g, #(univ.filter fun c => γ c = g) ≤ #(Q g) * t) :
    ∃ f : ι → κ × Fin t, Function.Injective f ∧ ∀ c, (f c).1 ∈ Q (γ c) := by
  have hemb : ∀ g, Nonempty (↥(univ.filter fun c => γ c = g) ↪ ↥(Q g ×ˢ (univ : Finset (Fin t)))) := by
    intro g
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_coe, card_product, card_univ, Fintype.card_fin]
    exact hcard g
  let e := fun g => Classical.choice (hemb g)
  let E : Γ → ι → κ × Fin t := fun g c =>
    if h : γ c = g then ((e g) ⟨c, mem_filter.mpr ⟨mem_univ _, h⟩⟩ : κ × Fin t)
    else ((e (γ c)) ⟨c, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩ : κ × Fin t)
  have hE : ∀ g c (h : γ c = g),
      E g c = ((e g) ⟨c, mem_filter.mpr ⟨mem_univ _, h⟩⟩ : κ × Fin t) := by
    intro g c h; simp only [E, dif_pos h]
  let f : ι → κ × Fin t := fun c => E (γ c) c
  have hmem : ∀ c, (f c).1 ∈ Q (γ c) := by
    intro c
    show (E (γ c) c).1 ∈ Q (γ c)
    rw [hE (γ c) c rfl]
    have := ((e (γ c)) ⟨c, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩).2
    exact (mem_product.mp this).1
  refine ⟨f, ?_, hmem⟩
  intro c c' hcc
  have hg : γ c = γ c' := by
    by_contra hne
    exact disjoint_left.mp (hQ _ _ hne) (hmem c) (hcc ▸ hmem c')
  have h2 : E (γ c) c = E (γ c) c' := by
    have : f c' = E (γ c) c' := by simp only [f]; rw [hg]
    rw [← this]; exact hcc
  rw [hE (γ c) c rfl, hE (γ c) c' hg.symm] at h2
  have := (e (γ c)).injective (Subtype.ext h2)
  exact congrArg Subtype.val this

/-- Positions of different intervals are different. -/
theorem intervalPosition_inj {p q : ℕ} (hq : 0 < q) {b b' : Fin p} {t t' : Fin q}
    (h : intervalPosition b t = intervalPosition b' t') : b = b' ∧ t = t' := by
  have h' := congrArg Fin.val h
  simp only [intervalPosition_val] at h'
  have e1 : (t.val + q * b.val) / q = b.val := by
    rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt t.isLt, zero_add]
  have e2 : (t'.val + q * b'.val) / q = b'.val := by
    rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt t'.isLt, zero_add]
  have hb : b.val = b'.val := by rw [← e1, ← e2, h']
  refine ⟨Fin.ext hb, Fin.ext ?_⟩
  rw [hb] at h'
  omega

/-- The eligible positions of a cyclic interval of length `j ≥ 3`. -/
theorem card_windingEndpointPositions {j : ℕ} (hj : 3 ≤ j) (b : Fin j) :
    #(windingEndpointPositions b) = j - 3 := by
  unfold windingEndpointPositions
  have h1 : finRotate j b ≠ b := by
    intro h
    have h' := congrArg Fin.val h
    rw [val_finRotate] at h'
    split_ifs at h' <;> omega
  have h2 : (finRotate j).symm b ≠ b := by
    intro h
    apply h1
    have := congrArg (finRotate j) h
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  have h3 : finRotate j b ≠ (finRotate j).symm b := by
    intro h
    have : finRotate j (finRotate j b) = b := by rw [h, Equiv.apply_symm_apply]
    have h' := congrArg Fin.val this
    rw [val_finRotate, val_finRotate] at h'
    have hb := b.isLt
    split_ifs at h' <;> omega
  have hc : #({b, finRotate j b, (finRotate j).symm b} : Finset (Fin j)) = 3 := by
    rw [card_insert_of_notMem, card_pair h3]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h => h1 h.symm, fun h => h2 h.symm⟩
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hc]

/-- **The chord assignment.** Chord labels `(ρ, h, b)`; class `(h, b)`; allowed fine pairs:
`((h, i₁), (h, i₂))` with `i₁ = intervalPosition b t₁`, `i₂ = intervalPosition b t₂`,
`t₁, t₂` eligible. Each class has `r₃` labels; it suffices that `r₃ ≤ (j-3)² tc`. -/
theorem exists_chord_assignment {L f j r₃ tc : ℕ} (hj : 0 < j) (h3 : 3 ≤ j)
    (hcap : r₃ ≤ (j - 3) ^ 2 * tc) :
    ∃ g : Fin r₃ × (Fin L × Fin f) → ((Fin L × Fin (f * j)) × (Fin L × Fin (f * j))) × Fin tc,
      Function.Injective g ∧ ∀ c, ∃ t₁ ∈ windingEndpointPositions (⟨0, hj⟩ : Fin j),
        ∃ t₂ ∈ windingEndpointPositions (⟨0, hj⟩ : Fin j),
          (g c).1 = ((c.2.1, intervalPosition c.2.2 t₁), (c.2.1, intervalPosition c.2.2 t₂)) := by
  let W := windingEndpointPositions (⟨0, hj⟩ : Fin j)
  let Q : Fin L × Fin f → Finset ((Fin L × Fin (f * j)) × (Fin L × Fin (f * j))) := fun hb =>
    (W ×ˢ W).image fun tt => ((hb.1, intervalPosition hb.2 tt.1), (hb.1, intervalPosition hb.2 tt.2))
  have hQcard : ∀ hb, #(Q hb) = (j - 3) ^ 2 := by
    intro hb
    rw [card_image_of_injective, card_product, card_windingEndpointPositions h3]
    · ring
    · intro x y hxy
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext ((intervalPosition hb.2).injective hxy.1.2)
        ((intervalPosition hb.2).injective hxy.2.2)
  have hQdis : ∀ g g', g ≠ g' → Disjoint (Q g) (Q g') := by
    intro g g' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Q, mem_image, mem_product] at hx hx'
    obtain ⟨tt, -, rfl⟩ := hx
    obtain ⟨tt', -, h⟩ := hx'
    simp only [Prod.mk.injEq] at h
    apply hne
    exact Prod.ext h.1.1.symm (intervalPosition_inj hj h.1.2).1.symm
  obtain ⟨e, he, hmem⟩ := exists_class_embedding (ι := Fin r₃ × (Fin L × Fin f))
    (fun c => c.2) Q hQdis tc (by
      intro hb
      rw [hQcard]
      calc _
          ≤ #((univ : Finset (Fin r₃)) ×ˢ {hb}) := by
            apply card_le_card
            intro c hc
            simp only [mem_filter, mem_univ, true_and] at hc
            exact mem_product.mpr ⟨mem_univ _, mem_singleton.mpr hc⟩
        _ = r₃ := by simp
        _ ≤ (j - 3) ^ 2 * tc := hcap)
  refine ⟨e, he, fun c => ?_⟩
  have := hmem c
  simp only [Q, W, mem_image, mem_product] at this
  obtain ⟨tt, ⟨h1, h2⟩, htt⟩ := this
  exact ⟨tt.1, h1, tt.2, h2, htt.symm⟩

/-- **The parity assignment.** Parity labels `(σ, 0, b')`; class `b'`; allowed fine pairs:
`((h₁, i₁), (h₂, i₂))` with `i₁, i₂` eligible positions of the parity interval `b'` (as positions
of `Fin (7 jP) = Fin (f j)`). Each class has `s` labels; it suffices that
`s ≤ L² (jP-3)² tp`. -/
theorem exists_parity_assignment {L f j jP s tp : ℕ} (hiP : f * j = 7 * jP) (hjP : 0 < jP)
    (h3 : 3 ≤ jP) (hcap : s ≤ L ^ 2 * (jP - 3) ^ 2 * tp) :
    ∃ g : Fin s × (Fin 1 × Fin 7) → ((Fin L × Fin (f * j)) × (Fin L × Fin (f * j))) × Fin tp,
      Function.Injective g ∧ ∀ c, ∃ t₁ ∈ windingEndpointPositions (⟨0, hjP⟩ : Fin jP),
        ∃ t₂ ∈ windingEndpointPositions (⟨0, hjP⟩ : Fin jP),
          (g c).1.1.2 = finCongr hiP.symm (intervalPosition c.2.2 t₁) ∧
          (g c).1.2.2 = finCongr hiP.symm (intervalPosition c.2.2 t₂) := by
  let W := windingEndpointPositions (⟨0, hjP⟩ : Fin jP)
  let pos : Fin 7 → Fin jP → Fin (f * j) := fun b t => finCongr hiP.symm (intervalPosition b t)
  have hpos : ∀ b t b' t', pos b t = pos b' t' → b = b' ∧ t = t' := by
    intro b t b' t' h
    exact intervalPosition_inj hjP ((finCongr hiP.symm).injective h)
  let Q : Fin 1 × Fin 7 → Finset ((Fin L × Fin (f * j)) × (Fin L × Fin (f * j))) := fun b =>
    ((univ : Finset (Fin L × Fin L)) ×ˢ (W ×ˢ W)).image fun x =>
      ((x.1.1, pos b.2 x.2.1), (x.1.2, pos b.2 x.2.2))
  have hQcard : ∀ b, #(Q b) = L ^ 2 * (jP - 3) ^ 2 := by
    intro b
    rw [card_image_of_injective, card_product, card_product, card_univ, Fintype.card_prod,
      Fintype.card_fin, card_windingEndpointPositions h3]
    · ring
    · intro x y hxy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨⟨h1, h2⟩, h3', h4⟩ := hxy
      exact Prod.ext (Prod.ext h1 h3') (Prod.ext (hpos _ _ _ _ h2).2 (hpos _ _ _ _ h4).2)
  have hQdis : ∀ g g', g ≠ g' → Disjoint (Q g) (Q g') := by
    intro g g' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Q, mem_image, mem_product] at hx hx'
    obtain ⟨y, -, rfl⟩ := hx
    obtain ⟨y', -, h⟩ := hx'
    simp only [Prod.mk.injEq] at h
    apply hne
    exact Prod.ext (Subsingleton.elim _ _) (hpos _ _ _ _ h.1.2).1.symm
  obtain ⟨e, he, hmem⟩ := exists_class_embedding (ι := Fin s × (Fin 1 × Fin 7))
    (fun c => c.2) Q hQdis tp (by
      intro b
      rw [hQcard]
      calc _
          ≤ #((univ : Finset (Fin s)) ×ˢ {b}) := by
            apply card_le_card
            intro c hc
            simp only [mem_filter, mem_univ, true_and] at hc
            exact mem_product.mpr ⟨mem_univ _, mem_singleton.mpr hc⟩
        _ = s := by simp
        _ ≤ L ^ 2 * (jP - 3) ^ 2 * tp := hcap)
  refine ⟨e, he, fun c => ?_⟩
  have := hmem c
  simp only [Q, W, mem_image, mem_product, mem_univ, true_and] at this
  obtain ⟨y, ⟨h1, h2⟩, hy⟩ := this
  refine ⟨y.2.1, h1, y.2.2, h2, ?_, ?_⟩
  · rw [← hy]
  · rw [← hy]

end CKLOT
