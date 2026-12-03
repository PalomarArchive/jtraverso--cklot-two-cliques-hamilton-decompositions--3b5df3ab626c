/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CycleSegments

/-!
# Cutting an ordered Hamilton cycle at its fictive arcs (any number of arcs)

`exists_seg_of_cycChain`: let `T` be a cyclic list without repetitions following a functional
relation `R` (the enumeration of a directed Hamilton cycle), and let `M = (f₀, …, f_k)` be arcs of
the cycle (`R (M j).1 y → y = (M j).2`) whose tails appear in `T` in the cyclic order
`(M 0).1, (M 1).1, …, (M k).1` (a sublist of `T`). Then the cycle is consistent with `M`: it is cut
by `M` into segments `Q j` from the head of `f_j` to the tail of `f_{j+1}` (`IsSeg`), whose real
steps follow `R` and start outside the tails of `M`.

This is the ordered counterpart of `exists_seg_of_single_cycle` (which re-enumerates the arcs in
the order in which the cycle visits them, valid when only one arc has a prescribed position).
-/

@[expose] public section

namespace CKLOT

open Function

variable {X : Type*}

/-- Rotating a cyclic chain so that it ends at a chosen entry. -/
theorem cycChain_rotate {R : X → X → Prop} {U W : List X} {t : X}
    (h : CycChain R (U ++ t :: W)) : (t :: (W ++ U ++ [t])).IsChain R := by
  unfold CycChain at h
  rcases U with _ | ⟨u, U⟩
  · simpa using h
  · have h' : ((u :: U) ++ t :: (W ++ [u])).IsChain R := by simpa using h
    rw [List.isChain_split] at h'
    have e : (t :: (W ++ (u :: U) ++ [t])) = (t :: W) ++ u :: (U ++ [t]) := by simp
    rw [e, List.isChain_split]
    exact ⟨by simpa using h'.2, by simpa using h'.1⟩

theorem sublist_of_cons_sublist_append {t : X} {r W : List X} :
    ∀ {U : List X}, t ∉ U → (t :: r).Sublist (U ++ t :: W) → r.Sublist W
  | [], _, h => by simpa using h
  | u :: U, hU, h => by
    have hu : t ≠ u := fun e => hU (e ▸ List.mem_cons_self)
    have hU' : t ∉ U := fun e => hU (List.mem_cons_of_mem _ e)
    rw [List.cons_append] at h
    exact sublist_of_cons_sublist_append hU' (h.of_cons_of_ne hu)

theorem ofFn_finRotate_fst {k : ℕ} (M : Fin (k + 1) → X × X) :
    (List.ofFn fun j => (M (finRotate (k + 1) j)).1) =
      (List.ofFn fun j : Fin k => (M j.succ).1) ++ [(M 0).1] := by
  have e : ∀ j : Fin k, finRotate (k + 1) j.castSucc = j.succ := fun j =>
    Fin.ext (by rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last j).ne]; simp)
  rw [List.ofFn_succ']
  simp only [List.concat_eq_append, e, finRotate_last]

/-- **Cutting an ordered path.** `L` is a path following `R` from the head of `M 0` to its tail,
visiting the tails of `M 1, …, M k, M 0` in this order. -/
theorem exists_seg_of_list {R : X → X → Prop} {L : List X} (hL : L.Nodup) (hch : L.IsChain R)
    {k : ℕ} (M : Fin (k + 1) → X × X) (hR : ∀ j y, R (M j).1 y → y = (M j).2)
    (hhead : L.head? = some (M 0).2) (hlast : L.getLast? = some (M 0).1)
    (hsub : (List.ofFn fun j => (M (finRotate (k + 1) j)).1).Sublist L) :
    ∃ Q : Fin (k + 1) → List X,
      IsSeg (fun x y => R x y ∧ ∀ j, (M j).1 ≠ x) M Q ∧ (List.ofFn Q).flatten = L := by
  have hL0 : 0 < L.length := by
    rcases L with _ | ⟨a, L⟩
    · simp at hhead
    · simp
  have hL0get : L[0]'hL0 = (M 0).2 := by
    rcases L with _ | ⟨a, L⟩
    · simp at hL0
    · simpa using hhead
  have hgetLast : L[L.length - 1]'(by omega) = (M 0).1 := by
    rw [List.getLast?_eq_getElem?] at hlast
    rw [List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some.inj hlast
  obtain ⟨p, hp⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
  have hlen : (List.ofFn fun j => (M (finRotate (k + 1) j)).1).length = k + 1 :=
    List.length_ofFn
  set pos : Fin (k + 1) → ℕ := fun j => (p (Fin.cast hlen.symm j) : ℕ) with hpos
  have hposn : ∀ j, pos j < L.length := fun j => (p _).2
  have hposmono : StrictMono pos := fun i j hij => p.strictMono (by
    rw [Fin.lt_def] at hij ⊢
    simpa using hij)
  have hposget : ∀ j, L[pos j]'(hposn j) = (M (finRotate (k + 1) j)).1 := by
    intro j
    have := hp (Fin.cast hlen.symm j)
    simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast] at this
    exact this.symm
  have hposlast : pos (Fin.last k) = L.length - 1 := by
    have h1 := hposget (Fin.last k)
    rw [finRotate_last] at h1
    exact (hL.getElem_inj_iff).mp (h1.trans hgetLast.symm)
  set f : ℕ → X := fun a => (L[a]?).getD (M 0).1 with hf
  have hfL : ∀ a (h : a < L.length), f a = L[a] := fun a h => by
    simp only [hf, List.getElem?_eq_getElem h, Option.getD_some]
  -- the cutting points
  set e' : ℕ → ℕ := fun a => if h : a < k + 1 then pos ⟨a, h⟩ else L.length - 1 with he'
  set g : ℕ → ℕ := fun a => if a = 0 then 0 else e' (a - 1) + 1 with hg
  have hg0 : g 0 = 0 := by simp [hg]
  have hgS : ∀ a, g (a + 1) = e' a + 1 := by
    intro a
    show (if a + 1 = 0 then 0 else e' (a + 1 - 1) + 1) = e' a + 1
    simp only [show a + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
  have hgs : ∀ i : Fin (k + 1), g ((i : ℕ) + 1) = pos i + 1 := by
    intro i
    rw [hgS]
    show (if h : (i : ℕ) < k + 1 then pos ⟨i, h⟩ else L.length - 1) + 1 = pos i + 1
    simp only [i.2, ↓reduceDIte]
  have hgk : g (k + 1) = L.length := by
    have := hgs (Fin.last k)
    rw [Fin.val_last, hposlast] at this
    omega
  have he'mono : Monotone e' := by
    intro a b hab
    simp only [he']
    by_cases hb : b < k + 1
    · simp only [show a < k + 1 by omega, hb, ↓reduceDIte]
      exact hposmono.monotone (Fin.mk_le_mk.mpr hab)
    · simp only [hb, ↓reduceDIte]
      split_ifs with ha
      · have := hposn ⟨a, ha⟩; omega
      · exact le_rfl
  have hgmono : Monotone g := by
    apply monotone_nat_of_le_succ
    intro a
    rcases a with _ | b
    · rw [hg0]; exact Nat.zero_le _
    · rw [hgS, hgS]
      have := he'mono (show b ≤ b + 1 by omega)
      omega
  have hge : ∀ i : Fin (k + 1), g i ≤ pos i := by
    intro i
    obtain ⟨a, ha⟩ : ∃ a, (i : ℕ) = a := ⟨_, rfl⟩
    rcases a with _ | a
    · rw [ha, hg0]; exact Nat.zero_le _
    · have hlt : a < k + 1 := by omega
      have h1 := hgs ⟨a, hlt⟩
      simp only at h1
      rw [ha, h1]
      have : (⟨a, hlt⟩ : Fin (k + 1)) < i := Fin.mk_lt_mk.mpr (by omega)
      exact Nat.succ_le_of_lt (hposmono this)
  refine ⟨fun i => (List.range' (g i) (g ((i : ℕ) + 1) - g i)).map f, ?_, ?_⟩
  · intro i
    have hlen : 0 < g ((i : ℕ) + 1) - g i := by have := hge i; rw [hgs i]; omega
    have hgi := hgs i
    have hgei := hge i
    have hpi := hposn i
    refine ⟨isChain_map_range' f _ _ fun a ha hb => ⟨?_, fun j hj => ?_⟩, ?_, ?_⟩
    · -- a real step
      have hb' : a + 1 < L.length := by omega
      rw [hfL a (by omega), hfL (a + 1) hb']
      exact hch.getElem a hb'
    · -- no fictive tail inside a segment
      have ha' : a < pos i := by omega
      obtain ⟨j', rfl⟩ : ∃ j', j = finRotate (k + 1) j' :=
        ⟨_, (Equiv.apply_symm_apply _ _).symm⟩
      rw [hfL a (by omega)] at hj
      have hpj : pos j' = a := (hL.getElem_inj_iff).mp ((hposget j').trans hj)
      have hlt : j' < i := hposmono.lt_iff_lt.mp (by rw [hpj]; exact ha')
      obtain ⟨b, hb'⟩ : ∃ b, (i : ℕ) = b := ⟨_, rfl⟩
      rcases b with _ | b
      · exact absurd hlt (by simp [Fin.lt_def, hb'])
      · have hblt : b < k + 1 := by omega
        have h1 := hgs ⟨b, hblt⟩
        simp only at h1
        rw [hb', h1] at ha
        have : (⟨b, hblt⟩ : Fin (k + 1)) < j' := hposmono.lt_iff_lt.mp (by rw [hpj]; omega)
        rw [Fin.lt_def] at this hlt
        simp only at this
        omega
    · -- the head
      show ((List.range' (g i) (g ((i : ℕ) + 1) - g i)).map f).head? = some (M i).2
      obtain ⟨n', hn'⟩ : ∃ n', g ((i : ℕ) + 1) - g i = n' + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos hlen).symm⟩
      rw [hn', List.range'_succ, List.map_cons, List.head?_cons]
      congr 1
      obtain ⟨b, hb'⟩ : ∃ b, (i : ℕ) = b := ⟨_, rfl⟩
      rcases b with _ | b
      · have hi0 : i = 0 := Fin.ext hb'
        subst hi0
        rw [show ((0 : Fin (k + 1)) : ℕ) = 0 from rfl, hg0, hfL 0 hL0]
        exact hL0get
      · have hblt : b < k + 1 := by omega
        have hi : i = ⟨b + 1, by omega⟩ := Fin.ext hb'
        have h1 := hgs ⟨b, hblt⟩
        simp only at h1
        have hbi : (⟨b, hblt⟩ : Fin (k + 1)) < i := by rw [Fin.lt_def]; simp only; omega
        have hlt' : pos ⟨b, hblt⟩ + 1 < L.length := by
          have := hposmono hbi
          omega
        rw [hb', h1, hfL _ hlt']
        have h2 := hposget ⟨b, hblt⟩
        have h3 : finRotate (k + 1) ⟨b, hblt⟩ = i := by
          rw [hi]
          apply Fin.ext
          rw [coe_finRotate_of_ne_last (by simp [Fin.ext_iff]; omega)]
        rw [h3] at h2
        have h4 := hch.getElem _ hlt'
        rw [h2] at h4
        exact hR i _ h4
    · -- the last vertex
      show ((List.range' (g i) (g ((i : ℕ) + 1) - g i)).map f).getLast? =
        some (M (finRotate (k + 1) i)).1
      rw [List.getLast?_eq_some_getLast (by simp; omega), List.getLast_map,
        List.getLast_range']
      congr 1
      have e : g i + (g ((i : ℕ) + 1) - g i) - 1 = pos i := by omega
      rw [e, hfL _ hpi]
      exact hposget i
  · -- the segments concatenate to `L`
    have hflat : (List.ofFn fun i : Fin (k + 1) =>
        (List.range' (g i) (g ((i : ℕ) + 1) - g i)).map f).flatten =
        (List.range' 0 L.length).map f := by
      have : (List.ofFn fun i : Fin (k + 1) =>
          (List.range' (g i) (g ((i : ℕ) + 1) - g i)).map f) =
          (List.ofFn fun i : Fin (k + 1) => List.range' (g i) (g ((i : ℕ) + 1) - g i)).map
            (List.map f) := by
        rw [List.map_ofFn]; rfl
      rw [this, ← List.map_flatten, flatten_ofFn_range' g hgmono, hg0, hgk, Nat.sub_zero]
    rw [hflat]
    apply List.ext_getElem (by simp)
    intro a h1 h2
    rw [List.getElem_map, List.getElem_range']
    simp only [zero_add, one_mul]
    exact hfL a (by simpa using h1)

/-- **Cutting an ordered Hamilton cycle at its fictive arcs.** A cyclic enumeration `T` of a
directed Hamilton cycle (following the functional relation `R`) whose fictive arcs `M j` have
their tails in the cyclic order `(M 0).1, …, (M k).1` is consistent with `M`. -/
theorem exists_seg_of_cycChain {R : X → X → Prop} {T : List X} (hT : T.Nodup)
    (hch : CycChain R T) {k : ℕ} (M : Fin (k + 1) → X × X)
    (hR : ∀ j y, R (M j).1 y → y = (M j).2)
    (hsub : (List.ofFn fun j => (M j).1).Sublist T) :
    ∃ Q : Fin (k + 1) → List X,
      IsSeg (fun x y => R x y ∧ ∀ j, (M j).1 ≠ x) M Q ∧ (List.ofFn Q).flatten.Perm T := by
  have ht0 : (M 0).1 ∈ T := hsub.subset (List.mem_ofFn.mpr ⟨0, rfl⟩)
  obtain ⟨U, W, rfl⟩ := List.append_of_mem ht0
  have hU : (M 0).1 ∉ U := fun h => List.disjoint_of_nodup_append hT h List.mem_cons_self
  have hrot := cycChain_rotate hch
  have hperm : (W ++ U ++ [(M 0).1]).Perm (U ++ (M 0).1 :: W) :=
    (List.perm_append_singleton _ _).trans
      ((List.perm_append_comm.cons _).trans List.perm_middle.symm)
  have hLnd : (W ++ U ++ [(M 0).1]).Nodup := hperm.nodup_iff.mpr hT
  have hhead : (W ++ U ++ [(M 0).1]).head? = some (M 0).2 := by
    obtain ⟨y, hy⟩ : ∃ y, (W ++ U ++ [(M 0).1]).head? = some y := by
      rcases W with _ | ⟨w, W⟩
      · rcases U with _ | ⟨u, U⟩ <;> simp
      · simp
    rw [hy, hR 0 y ((List.isChain_cons.mp hrot).1 y hy)]
  have hlast : (W ++ U ++ [(M 0).1]).getLast? = some (M 0).1 := by simp
  have hsub' : (List.ofFn fun j => (M (finRotate (k + 1) j)).1).Sublist
      (W ++ U ++ [(M 0).1]) := by
    rw [List.ofFn_succ] at hsub
    rw [ofFn_finRotate_fst]
    have := sublist_of_cons_sublist_append hU hsub
    exact (this.trans (List.sublist_append_left W U)).append (List.Sublist.refl _)
  obtain ⟨Q, hQ, hflat⟩ := exists_seg_of_list hLnd hrot.tail M hR hhead hlast hsub'
  exact ⟨Q, hQ, hflat ▸ hperm⟩

end CKLOT
