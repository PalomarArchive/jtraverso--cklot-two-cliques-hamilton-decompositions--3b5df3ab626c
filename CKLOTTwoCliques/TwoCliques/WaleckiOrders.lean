/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Walecki.Main
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Cyclic orders of the clusters from Walecki's theorem (CKLOT, Lemma 5.3.2(a₁))

`exists_cyclic_orders`: for `K = 2m + 1` there are `m` cyclic orders `e j : Fin K ≃ Fin K` of the
clusters such that the consecutive pairs `{e j t, e j (t + 1)}` (indices modulo `K`) are all
distinct and cover every pair of distinct clusters. This is Walecki's Hamilton decomposition of
`K_{2m+1}` (PALOMAR-2026-11-08-000007, `Walecki.hamiltonian_cycles_odd`), read off the supports
of the Hamilton cycles.
-/

@[expose] public section

namespace CKLOT

open SimpleGraph

/-- The `t`-th vertex after the start of a Hamilton cycle, for `t < |V|`. -/
theorem hamiltonianCycle_tail_facts {V : Type*} [Fintype V] [DecidableEq V] {v : V}
    {c : (⊤ : SimpleGraph V).Walk v v} (hc : c.IsHamiltonianCycle) :
    c.support.tail.length = Fintype.card V ∧ c.support.tail.Nodup ∧
      ∀ (i : ℕ) (h : i < c.support.tail.length), c.support.tail[i] = c.getVert (i + 1) := by
  have hlen := hc.length_eq
  refine ⟨by rw [List.length_tail, Walk.length_support, hlen]; rfl, ?_, ?_⟩
  · rw [List.nodup_iff_count_le_one]
    intro a
    have h := hc.isHamiltonian_tail a
    rw [Walk.support_tail_of_not_nil c hc.1.not_nil] at h
    omega
  · intro i h
    rw [List.getElem_tail, Walk.getVert_eq_support_getElem]
    have : c.support.length = c.length + 1 := Walk.length_support c
    rw [List.length_tail] at h
    omega

/-- **Cyclic orders of the clusters (Walecki).** -/
theorem exists_cyclic_orders (m : ℕ) (hm : 1 ≤ m) :
    ∃ e : Fin m → Fin (2 * m + 1) ≃ Fin (2 * m + 1),
      (∀ a b : Fin (2 * m + 1), a ≠ b →
        ∃ j t, s(a, b) = s(e j t, e j (finRotate _ t))) ∧
      (∀ j t j' t', s(e j t, e j (finRotate _ t)) = s(e j' t', e j' (finRotate _ t')) →
        j = j' ∧ t = t') := by
  classical
  obtain ⟨v, c, hham, hdisj, hcov⟩ :=
    Walecki.hamiltonian_cycles_odd m (V := Fin (2 * m + 1)) (by simp)
  have hfacts := fun j => hamiltonianCycle_tail_facts (hham j)
  have hlenK : ∀ j, (c j).support.tail.length = 2 * m + 1 := fun j => by
    rw [(hfacts j).1, Fintype.card_fin]
  let f : Fin m → Fin (2 * m + 1) → Fin (2 * m + 1) := fun j t =>
    (c j).support.tail[t.val]'(by rw [hlenK j]; exact t.2)
  have hf : ∀ j t, f j t = (c j).getVert (t.val + 1) := fun j t => (hfacts j).2.2 _ _
  have hinj : ∀ j, Function.Injective (f j) := by
    intro j t t' h
    have hnd := (hfacts j).2.1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
  let e : Fin m → Fin (2 * m + 1) ≃ Fin (2 * m + 1) := fun j =>
    Equiv.ofBijective (f j) (Finite.injective_iff_bijective.mp (hinj j))
  have he : ∀ j t, e j t = (c j).getVert (t.val + 1) := fun j t => hf j t
  have hlen : ∀ j, (c j).length = 2 * m + 1 := fun j => by
    rw [(hham j).length_eq, Fintype.card_fin]
  have hlast : ∀ j, (c j).getVert (2 * m + 1) = v := fun j => by
    have h := Walk.getVert_length (c j)
    rwa [hlen j] at h
  have key : ∀ x : Fin (2 * m + 1), (finRotate (2 * m + 1) x : ℕ) =
      if (x : ℕ) = 2 * m then 0 else (x : ℕ) + 1 := by
    intro x
    by_cases hx : (x : ℕ) = 2 * m
    · have : x = Fin.last (2 * m) := Fin.ext hx
      subst this
      simp
    · rw [coe_finRotate_of_ne_last (fun h => hx (by rw [h]; simp))]
      simp [hx]
  -- the consecutive pairs of `e j` are the edges of `c j`
  have hedge : ∀ j t, s(e j t, e j (finRotate _ t)) ∈ (c j).edges := by
    intro j t
    rw [Walk.mk_mem_edges_iff_exists, he, he, key]
    by_cases ht : (t : ℕ) = 2 * m
    · refine ⟨0, by rw [hlen]; omega, ?_⟩
      simp only [ht, ↓reduceIte, zero_add, Walk.getVert_zero]
      rw [Sym2.eq_swap, hlast]
      simp
    · refine ⟨t.val + 1, by rw [hlen]; omega, ?_⟩
      simp only [ht, ↓reduceIte]
  refine ⟨e, fun a b hab => ?_, fun j t j' t' h => ?_⟩
  · obtain ⟨j, hj⟩ := hcov s(a, b) (by simpa using hab)
    rw [Walk.mk_mem_edges_iff_exists] at hj
    obtain ⟨i, hi, hi'⟩ := hj
    rw [hlen] at hi
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨j, ⟨2 * m, by omega⟩, ?_⟩
      rw [← hi', he, he, key]
      simp only [↓reduceIte, zero_add, Walk.getVert_zero]
      rw [Sym2.eq_swap, hlast]
      simp
    · refine ⟨j, ⟨i - 1, by omega⟩, ?_⟩
      rw [← hi', he, he, key]
      have hne : i - 1 ≠ 2 * m := by omega
      simp only [hne, ↓reduceIte]
      congr 2 <;> omega
  · by_cases hjj : j = j'
    · subst hjj
      refine ⟨rfl, ?_⟩
      rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact (e j).injective h1
      · have e1 := (e j).injective h1
        have e2 := (e j).injective h2
        rw [e1] at e2
        exfalso
        have hv := congrArg Fin.val e2
        rw [key, key] at hv
        have := t'.2
        split_ifs at hv <;> omega
    · exact absurd (hedge j' t') (h ▸ hdisj j j' hjj _ (hedge j t))

end CKLOT
