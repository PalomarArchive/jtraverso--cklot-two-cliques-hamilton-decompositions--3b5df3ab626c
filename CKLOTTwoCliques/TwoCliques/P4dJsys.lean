/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dFirstSys
public import CKLOTTwoCliques.RobustDecomp.P4dLabels

@[expose] public section

/-!
# Theorem 1.3.3, Step 3: the exceptional systems of the pieces of `G^rob`

`exists_label_systems`: from the systems `J i i' s` (`s < t`) of the first application of
Lemmas 2.7.3–2.7.5 (`FirstSysSpec`), indexed by pairs of fine clusters `e (h, i)`
(`h` the style, `i` the coarse position), and the assignments `exists_chord_assignment`,
`exists_parity_assignment` (slot ranges `[0, t_c)` and `[t_c, t_c + t_p)`), every piece label
of Corollary 2.9.5 gets its own exceptional system `Jsys c`: Hamilton with `ℓ = 1` or matching,
paths in `G`, pairwise edge-disjoint, localized at fine clusters in eligible positions of its
interval (chord labels: style of the label, both clusters; parity labels: any styles).
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The systems of the piece labels.** -/
theorem exists_label_systems {G G₀ : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G₀.Adj]
    {D K Lst f j jP r₃ s tc tp t : ℕ} {ε₀ : ℝ} {A A₀ B B₀ : Finset V}
    {Acl Bcl : Fin K → Finset V} {w₁ w₂ : V} {J : Fin K → Fin K → ℕ → ExcSys V}
    (hJ : FirstSysSpec G G₀ D A A₀ B B₀ Acl Bcl ε₀ t w₁ w₂ J)
    (e : Fin Lst × Fin (f * j) ≃ Fin K)
    (hj : 0 < j) (hj3 : 3 ≤ j) (hiP : f * j = 7 * jP) (hjP : 0 < jP) (hjP3 : 3 ≤ jP)
    (hcapC : r₃ ≤ (j - 3) ^ 2 * tc) (hcapP : s ≤ Lst ^ 2 * (jP - 3) ^ 2 * tp)
    (ht : tc + tp ≤ t) :
    ∃ Jsys : (Fin r₃ × (Fin Lst × Fin f)) ⊕ (Fin s × (Fin 1 × Fin 7)) → ExcSys V,
      (∀ c, ∃ i i', ∃ s' < t, Jsys c = J i i' s') ∧
      (∀ c, (IsExcCover A A₀ B B₀ (Jsys c) ∧ (Jsys c).ℓ = 1) ∨ IsMES A A₀ B B₀ (Jsys c)) ∧
      (∀ c, ∀ p ∈ (Jsys c).paths, Link (crossGraph (G \ G₀) A B).Adj p.src p.inner p.tgt) ∧
      (∀ c c', ∀ x ∈ (Jsys c).edges, x ∈ (Jsys c').edges → c = c') ∧
      (∀ b, ∃ t₁ ∈ windingEndpointPositions (⟨0, hj⟩ : Fin j),
        ∃ t₂ ∈ windingEndpointPositions (⟨0, hj⟩ : Fin j),
          (Jsys (Sum.inl b)).IsLocalized A₀ B₀ (Acl (e (b.2.1, intervalPosition b.2.2 t₁)))
            (Bcl (e (b.2.1, intervalPosition b.2.2 t₂)))) ∧
      (∀ b, ∃ h₁ h₂ : Fin Lst, ∃ t₁ ∈ windingEndpointPositions (⟨0, hjP⟩ : Fin jP),
        ∃ t₂ ∈ windingEndpointPositions (⟨0, hjP⟩ : Fin jP),
          (Jsys (Sum.inr b)).IsLocalized A₀ B₀
            (Acl (e (h₁, finCongr hiP.symm (intervalPosition b.2.2 t₁))))
            (Bcl (e (h₂, finCongr hiP.symm (intervalPosition b.2.2 t₂))))) ∧
      (∃ idx : (Fin r₃ × (Fin Lst × Fin f)) ⊕ (Fin s × (Fin 1 × Fin 7)) → Fin K × Fin K × ℕ,
        Function.Injective idx ∧ ∀ c, (idx c).2.2 < t ∧ Jsys c = J (idx c).1 (idx c).2.1 (idx c).2.2) := by
  obtain ⟨gc, hgc, hposc⟩ := exists_chord_assignment (L := Lst) (f := f) hj hj3 hcapC
  obtain ⟨gp, hgp, hposp⟩ := exists_parity_assignment (L := Lst) hiP hjP hjP3 hcapP
  obtain ⟨hJs, hJd, -⟩ := hJ
  let idx : (Fin r₃ × (Fin Lst × Fin f)) ⊕ (Fin s × (Fin 1 × Fin 7)) → Fin K × Fin K × ℕ :=
    Sum.elim (fun c => (e (gc c).1.1, e (gc c).1.2, ((gc c).2 : ℕ)))
      (fun c => (e (gp c).1.1, e (gp c).1.2, tc + ((gp c).2 : ℕ)))
  have hidx_lt : ∀ c, (idx c).2.2 < t := by
    intro c
    rcases c with c | c
    · have := (gc c).2.isLt; simp only [idx, Sum.elim_inl]; omega
    · have := (gp c).2.isLt; simp only [idx, Sum.elim_inr]; omega
  have hidx_inj : Function.Injective idx := by
    intro c c' h
    rcases c with c | c <;> rcases c' with c' | c' <;>
      simp only [idx, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
    · obtain ⟨h1, h2, h3⟩ := h
      have : gc c = gc c' :=
        Prod.ext (Prod.ext (e.injective h1) (e.injective h2)) (Fin.ext h3)
      rw [hgc this]
    · have := (gc c).2.isLt; omega
    · have := (gc c').2.isLt; omega
    · obtain ⟨h1, h2, h3⟩ := h
      have : gp c = gp c' :=
        Prod.ext (Prod.ext (e.injective h1) (e.injective h2)) (Fin.ext (by omega))
      rw [hgp this]
  refine ⟨fun c => J (idx c).1 (idx c).2.1 (idx c).2.2, fun c => ⟨_, _, _, hidx_lt c, rfl⟩,
    fun c => ?_, fun c => (hJs _ _ _ (hidx_lt c)).2.1, fun c c' x hx hx' => ?_, fun b => ?_,
    fun b => ?_, ⟨idx, hidx_inj, fun c => ⟨hidx_lt c, rfl⟩⟩⟩
  · rcases (hJs _ _ _ (hidx_lt c)).1 with ⟨hh, hℓ, -⟩ | ⟨-, hm, -⟩
    · exact Or.inl ⟨hh.toIsExcCover, hℓ⟩
    · exact Or.inr hm
  · by_contra hne
    have hne' : idx c ≠ idx c' := fun h => hne (hidx_inj h)
    exact hJd _ _ _ _ _ (hidx_lt c) _ (hidx_lt c') (by
      intro h; apply hne'; simpa using h) x hx hx'
  · obtain ⟨t₁, ht₁, t₂, ht₂, hpos⟩ := hposc b
    refine ⟨t₁, ht₁, t₂, ht₂, ?_⟩
    have hloc := (hJs (idx (Sum.inl b)).1 (idx (Sum.inl b)).2.1 _ (hidx_lt (Sum.inl b))).2.2
    simp only [idx, Sum.elim_inl] at hloc ⊢
    have e1 : (b.2.1, intervalPosition b.2.2 t₁) = (gc b).1.1 := by rw [hpos]
    have e2 : (b.2.1, intervalPosition b.2.2 t₂) = (gc b).1.2 := by rw [hpos]
    rw [e1, e2]
    exact hloc
  · obtain ⟨t₁, ht₁, t₂, ht₂, hp1, hp2⟩ := hposp b
    refine ⟨(gp b).1.1.1, (gp b).1.2.1, t₁, ht₁, t₂, ht₂, ?_⟩
    have hloc := (hJs (idx (Sum.inr b)).1 (idx (Sum.inr b)).2.1 _ (hidx_lt (Sum.inr b))).2.2
    simp only [idx, Sum.elim_inr] at hloc ⊢
    rw [← hp1, ← hp2]
    exact hloc

end CKLOT
