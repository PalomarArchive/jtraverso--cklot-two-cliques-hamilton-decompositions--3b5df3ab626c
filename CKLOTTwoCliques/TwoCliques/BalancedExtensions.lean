/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Logic.Embedding.Set

/-!
# Balanced extensions (CKLOT, Lemma 5.3.3)

Clusters `V₀, …, V_{k-1}` lie on the directed cycle `V_t → V_{t+1}` (`finRotate k`), and for every
`t` there are `r` perfect matchings `h t c : V_{t-1} ≃ V_{t+1}` with pairwise distinct edges (a
reserve). Given matchings `M s` (`s < q`) with all vertices in the cluster `V_{home s}`, at most
`L` edges each and at most `P ≤ r ⌊m / L⌋` of them in every cluster,
`exists_balanced_extension` provides matchings `M' s` from `V_{home s - 1}` to `V_{home s + 1}`
inside one reserve matching, with `|M' s| = |M s|`, pairwise disjoint. The path sequence
`M s ∪ M' s` is then locally balanced with respect to the cycle (each `M' s` starts in a block
of `L` consecutive vertices of an enumeration of `V_{home s - 1}`).
-/

@[expose] public section

namespace CKLOT

open Finset

variable {X : Type*} [DecidableEq X]

/-- **Balanced extensions** (Lemma 5.3.3, for matchings inside one cluster). -/
theorem exists_balanced_extension {k m r q L P : ℕ} (cl : Fin k → Finset X)
    (hcard : ∀ t, #(cl t) = m) (hdisj : Pairwise fun a b => Disjoint (cl a) (cl b))
    (h : ∀ t : Fin k, Fin r → (cl ((finRotate k).symm t) ≃ cl (finRotate k t)))
    (hdis : ∀ t c c' x, (h t c x : X) = h t c' x → c = c')
    (M : Fin q → Finset (X × X)) (home : Fin q → Fin k) (hML : ∀ s, #(M s) ≤ L)
    (hP : ∀ i, #(univ.filter fun s => home s = i) ≤ P) (hPr : P ≤ r * (m / L)) :
    ∃ M' : Fin q → Finset (X × X),
      (∀ s, ∀ a ∈ M' s, a.1 ∈ cl ((finRotate k).symm (home s)) ∧
        ∃ c, ∃ hx : a.1 ∈ cl ((finRotate k).symm (home s)), (h (home s) c ⟨a.1, hx⟩ : X) = a.2) ∧
      (∀ s, #(M' s) = #(M s)) ∧
      (∀ s, ∀ a ∈ M' s, ∀ b ∈ M' s, a.1 = b.1 ∨ a.2 = b.2 → a = b) ∧
      (∀ s s', s ≠ s' → Disjoint (M' s) (M' s')) := by
  classical
  set B := m / L with hB
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    exact ⟨fun s => s.elim0, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0,
      fun s => s.elim0⟩
  -- every cluster receives at most `r B` of the matchings, so `r B > 0`
  have hrB : 0 < r * B := by
    have h1 := hP (home ⟨0, hq⟩)
    have h2 : 0 < #(univ.filter fun s => home s = home ⟨0, hq⟩) :=
      card_pos.mpr ⟨⟨0, hq⟩, by simp⟩
    omega
  have hne : Nonempty (Fin r × Fin B) := ⟨(⟨0, Nat.pos_of_mul_pos_right hrB⟩,
    ⟨0, Nat.pos_of_mul_pos_left hrB⟩)⟩
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · simp [hB, h0] at hrB
    · exact h0
  -- an injective choice of a reserve matching and a block, per home cluster
  have hinj : ∀ i : Fin k, ∃ f : Fin q → Fin r × Fin B,
      ∀ s s', home s = i → home s' = i → f s = f s' → s = s' := by
    intro i
    have hcard' : Fintype.card {s // home s = i} ≤ Fintype.card (Fin r × Fin B) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      rw [Fintype.card_subtype]
      exact (hP i).trans hPr
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard'
    refine ⟨fun s => if hs : home s = i then e ⟨s, hs⟩ else hne.some, fun s s' hs hs' hf => ?_⟩
    simp only [hs, hs', ↓reduceDIte] at hf
    exact congrArg Subtype.val (e.injective hf)
  choose f hf using hinj
  let cb : Fin q → Fin r × Fin B := fun s => f (home s) s
  have hcb : ∀ s s', home s = home s' → cb s = cb s' → s = s' := fun s s' hh hc =>
    hf (home s) s s' rfl hh.symm (by simpa [cb, hh] using hc)
  -- enumerations of the clusters
  let φ : ∀ t : Fin k, Fin m ≃ cl t := fun t =>
    ((cl t).equivFin.trans (finCongr (hcard t))).symm
  have hbound : ∀ s (u : Fin #(M s)), (cb s).2.val * L + u.val < m := by
    intro s u
    have h1 := (cb s).2.2
    have h2 : u.val < L := lt_of_lt_of_le u.2 (hML s)
    have h3 : B * L ≤ m := Nat.div_mul_le_self m L
    have h4 : ((cb s).2.val + 1) * L ≤ B * L := Nat.mul_le_mul_right L h1
    rw [Nat.add_mul, one_mul] at h4
    omega
  let tail : ∀ s, Fin #(M s) → cl ((finRotate k).symm (home s)) := fun s u =>
    φ _ ⟨(cb s).2.val * L + u.val, hbound s u⟩
  let M' : Fin q → Finset (X × X) := fun s =>
    univ.image fun u : Fin #(M s) => ((tail s u : X), (h (home s) (cb s).1 (tail s u) : X))
  have htail_inj : ∀ s, Function.Injective (tail s) := by
    intro s u u' huu
    have := (φ _).injective huu
    simp only [Fin.mk.injEq] at this
    exact Fin.ext (by omega)
  have hmem : ∀ s a, a ∈ M' s ↔ ∃ u, a = ((tail s u : X), (h (home s) (cb s).1 (tail s u) : X)) := by
    intro s a
    simp only [M', mem_image, mem_univ, true_and]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, hu.symm⟩⟩
  have keyφ : ∀ (t t' : Fin k) (ht : t = t') (n₁ n₂ : ℕ) (h₁ : n₁ < m) (h₂ : n₂ < m),
      ((φ t ⟨n₁, h₁⟩ : cl t) : X) = ((φ t' ⟨n₂, h₂⟩ : cl t') : X) → n₁ = n₂ := by
    rintro t t' rfl n₁ n₂ h₁ h₂ he
    have := (φ t).injective (Subtype.ext he)
    simpa using this
  have keyh : ∀ (t t' : Fin k) (ht : t = t') (c c' : Fin r)
      (x : cl ((finRotate k).symm t)) (x' : cl ((finRotate k).symm t')),
      (x : X) = x' → (h t c x : X) = h t' c' x' → c = c' := by
    rintro t t' rfl c c' x x' hx he
    have hxx : x = x' := Subtype.ext hx
    subst hxx
    exact hdis t c c' x he
  refine ⟨M', fun s a ha => ?_, fun s => ?_, fun s a ha b hb hab => ?_, fun s s' hss' => ?_⟩
  · obtain ⟨u, rfl⟩ := (hmem s a).mp ha
    exact ⟨(tail s u).2, (cb s).1, (tail s u).2, rfl⟩
  · rw [card_image_of_injective]
    · simp
    · intro u u' huu
      simp only [Prod.mk.injEq] at huu
      exact htail_inj s (Subtype.ext huu.1)
  · obtain ⟨u, rfl⟩ := (hmem s a).mp ha
    obtain ⟨u', rfl⟩ := (hmem s b).mp hb
    rcases hab with hab | hab
    · rw [htail_inj s (Subtype.ext hab)]
    · have := (h (home s) (cb s).1).injective (Subtype.ext hab)
      rw [htail_inj s this]
  · rw [disjoint_left]
    intro a ha ha'
    obtain ⟨u, rfl⟩ := (hmem s a).mp ha
    obtain ⟨u', hu'⟩ := (hmem s' _).mp ha'
    simp only [Prod.mk.injEq] at hu'
    by_cases hh : home s = home s'
    · have hc : cb s ≠ cb s' := fun hc => hss' (hcb s s' hh hc)
      by_cases h1 : (cb s).1 = (cb s').1
      · exfalso
        have hidx := keyφ _ _ (congrArg (finRotate k).symm hh) _ _ _ _ hu'.1
        have hu_lt : u.val < L := lt_of_lt_of_le u.2 (hML s)
        have hu'_lt : u'.val < L := lt_of_lt_of_le u'.2 (hML s')
        have e1 : ((cb s).2.val * L + u.val) / L = (cb s).2.val := by
          rw [add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hu_lt, zero_add]
        have e2 : ((cb s').2.val * L + u'.val) / L = (cb s').2.val := by
          rw [add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hu'_lt, zero_add]
        have h2 : (cb s).2 = (cb s').2 := Fin.ext (by rw [← e1, ← e2, hidx])
        exact hc (Prod.ext h1 h2)
      · exact h1 (keyh _ _ hh _ _ _ _ hu'.1 hu'.2)
    · -- the tails lie in different clusters
      have hne' : (finRotate k).symm (home s) ≠ (finRotate k).symm (home s') :=
        fun h' => hh ((finRotate k).symm.injective h')
      exact disjoint_left.mp (hdisj hne') (tail s u).2 (hu'.1 ▸ (tail s' u').2)

end CKLOT
