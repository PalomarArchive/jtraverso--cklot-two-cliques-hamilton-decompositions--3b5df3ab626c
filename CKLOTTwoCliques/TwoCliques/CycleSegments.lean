/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Exceptional
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.Finset.Sort

/-!
# Cutting a Hamilton cycle at its fictive arcs

`exists_seg_of_single_cycle`: a permutation `σ` with a single orbit (a directed Hamilton cycle)
that contains the arcs `M j` (`σ (M j).1 = (M j).2`, distinct tails) is the cycle of a
segmentation `IsSeg` of the arcs `M`, enumerated in the order in which `σ` visits them, starting
with `M 0`. The real arcs of the segmentation are the arcs `x → σ x` of `σ` whose tail is not a
tail of some `M j`.
-/

@[expose] public section

namespace CKLOT

open Finset Function

variable {X : Type*}

theorem flatten_ofFn_range' (g : ℕ → ℕ) (hg : Monotone g) (n : ℕ) :
    (List.ofFn fun i : Fin n => List.range' (g i) (g ((i : ℕ) + 1) - g i)).flatten =
      List.range' (g 0) (g n - g 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append]
    simp only [Fin.val_castSucc, Fin.val_last, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    rw [ih]
    obtain ⟨d, hd⟩ : ∃ d, g n = g 0 + d := ⟨g n - g 0, by have := hg (Nat.zero_le n); omega⟩
    obtain ⟨c, hc⟩ : ∃ c, g (n + 1) = g 0 + d + c :=
      ⟨g (n + 1) - g n, by have := hg (show n ≤ n + 1 by omega); omega⟩
    rw [hc, hd, show g 0 + d - g 0 = d by omega, show g 0 + d + c - (g 0 + d) = c by omega,
      show g 0 + d + c - g 0 = d + c by omega, List.range'_append_1]

theorem isChain_map_range' {R : X → X → Prop} (f : ℕ → X) : ∀ (n s : ℕ),
    (∀ a, s ≤ a → a + 1 < s + n → R (f a) (f (a + 1))) → ((List.range' s n).map f).IsChain R
  | 0, s, _ => by simp
  | 1, s, _ => by simp
  | n + 2, s, h => by
    rw [List.range'_succ, List.map_cons, List.range'_succ, List.map_cons, List.isChain_cons_cons]
    refine ⟨h s le_rfl (by omega), ?_⟩
    have := isChain_map_range' f (n + 1) (s + 1) (fun a ha hb => h a (by omega) (by omega))
    rwa [List.range'_succ, List.map_cons] at this

theorem finRotate_symm_succ {k a : ℕ} (h : a + 1 < k + 1) :
    (finRotate (k + 1)).symm ⟨a + 1, h⟩ = ⟨a, by omega⟩ := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  rw [coe_finRotate_of_ne_last]
  simp only [ne_eq, Fin.ext_iff, Fin.val_last]
  omega

variable [Fintype X]

/-- **Cutting a Hamilton cycle at its fictive arcs.** -/
theorem exists_seg_of_single_cycle (σ : Equiv.Perm X) (hσ : ∀ x y, σ.SameCycle x y) {k : ℕ}
    (M : Fin (k + 1) → X × X) (hM : ∀ j, σ (M j).1 = (M j).2)
    (hinj : Function.Injective fun j => (M j).1) :
    ∃ π : Equiv.Perm (Fin (k + 1)), π 0 = 0 ∧ ∃ Q : Fin (k + 1) → List X,
      IsSeg (fun x y => σ x = y ∧ ∀ j, (M j).1 ≠ x) (fun i => M (π i)) Q ∧
      (List.ofFn Q).flatten.Nodup ∧ ∀ v, v ∈ (List.ofFn Q).flatten := by
  set x0 := (M 0).2 with hx0
  set P := minimalPeriod σ x0 with hP
  set f : ℕ → X := fun a => (⇑σ)^[a] x0 with hf
  have hfs : ∀ a, σ (f a) = f (a + 1) := fun a => (iterate_succ_apply' σ a x0).symm
  have hper : IsPeriodicPt σ (orderOf σ) x0 := by
    unfold IsPeriodicPt IsFixedPt
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
    rfl
  have hP0 : 0 < P := hper.minimalPeriod_pos (orderOf_pos σ)
  have hinjf : ∀ a b, a < P → b < P → f a = f b → a = b :=
    fun a b ha hb h => iterate_injOn_Iio_minimalPeriod ha hb h
  have hfP : f P = x0 := iterate_minimalPeriod
  have hsurj : ∀ x, ∃ a, a < P ∧ f a = x := by
    intro x
    obtain ⟨i, -, hi⟩ := (hσ x0 x).exists_pow_eq'
    refine ⟨i % P, Nat.mod_lt _ hP0, ?_⟩
    show (⇑σ)^[i % P] x0 = x
    rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hi]
  choose pos hpos hfpos using hsurj
  have hpos_eq : ∀ x a, a < P → f a = x → pos x = a :=
    fun x a ha h => hinjf _ _ (hpos x) ha ((hfpos x).trans h.symm)
  -- tail positions
  set tp : Fin (k + 1) → ℕ := fun j => pos (M j).1 with htp
  have hftp : ∀ j, f (tp j) = (M j).1 := fun j => hfpos _
  have htp_inj : Function.Injective tp := by
    intro i j h
    apply hinj
    show (M i).1 = (M j).1
    rw [← hftp i, ← hftp j]
    exact congrArg f h
  have htp0 : tp 0 = P - 1 := by
    apply hpos_eq _ _ (by omega)
    apply σ.injective
    rw [hM 0, hfs, Nat.sub_add_cancel hP0, hfP]
  have htpP : ∀ j, tp j < P := fun j => hpos _
  set T : Finset ℕ := univ.image tp with hT
  have hTc : #T = k + 1 := by rw [card_image_of_injective _ htp_inj, card_univ, Fintype.card_fin]
  set e := T.orderEmbOfFin hTc with he
  have heT : ∀ i, e i ∈ T := fun i => orderEmbOfFin_mem T hTc i
  have hTe : ∀ t ∈ T, ∃ i, e i = t := by
    intro t ht
    have : t ∈ Set.range e := by rw [he, range_orderEmbOfFin]; exact ht
    exact this
  have heP : ∀ i, e i < P := by
    intro i
    obtain ⟨j, -, hj⟩ := mem_image.mp (heT i)
    rw [← hj]; exact htpP j
  have hjof : ∀ i, ∃ j, tp j = e i := by
    intro i
    obtain ⟨j, -, hj⟩ := mem_image.mp (heT i)
    exact ⟨j, hj⟩
  choose jof hjof using hjof
  have hjof_inj : Function.Injective jof := by
    intro a b h
    apply e.injective
    rw [← hjof a, ← hjof b, h]
  have helast : e (Fin.last k) = P - 1 := by
    have hmem : P - 1 ∈ T := mem_image.mpr ⟨0, mem_univ _, htp0⟩
    obtain ⟨i, hi⟩ := hTe _ hmem
    have h1 := heP (Fin.last k)
    have h2 := e.monotone (Fin.le_last i)
    omega
  -- the cutting points
  set e' : ℕ → ℕ := fun a => if h : a < k + 1 then e ⟨a, h⟩ else P - 1 with he'
  set g : ℕ → ℕ := fun a => if a = 0 then 0 else e' (a - 1) + 1 with hg
  have hg0 : g 0 = 0 := by simp [hg]
  have hgS : ∀ a, g (a + 1) = e' a + 1 := by
    intro a
    show (if a + 1 = 0 then 0 else e' (a + 1 - 1) + 1) = e' a + 1
    simp only [show a + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
  have hgs : ∀ i : Fin (k + 1), g ((i : ℕ) + 1) = e i + 1 := by
    intro i
    rw [hgS]
    show (if h : (i : ℕ) < k + 1 then e ⟨i, h⟩ else P - 1) + 1 = e i + 1
    simp only [i.2, ↓reduceDIte]
  have hgk : g (k + 1) = P := by
    have := hgs (Fin.last k)
    rw [Fin.val_last, helast] at this
    omega
  have he'mono : Monotone e' := by
    intro a b hab
    simp only [he']
    by_cases hb : b < k + 1
    · simp only [show a < k + 1 by omega, hb, ↓reduceDIte]
      exact e.monotone (Fin.mk_le_mk.mpr hab)
    · simp only [hb, ↓reduceDIte]
      split_ifs with ha
      · have := heP ⟨a, ha⟩; omega
      · exact le_rfl
  have hgmono : Monotone g := by
    apply monotone_nat_of_le_succ
    intro a
    rcases a with _ | b
    · rw [hg0]; exact Nat.zero_le _
    · rw [hgS, hgS]
      have := he'mono (show b ≤ b + 1 by omega)
      omega
  -- `g i ≤ e i`, and the points of `T` are the `e i`
  have hge : ∀ i : Fin (k + 1), g i ≤ e i := by
    intro i
    obtain ⟨a, ha⟩ : ∃ a, (i : ℕ) = a := ⟨_, rfl⟩
    rcases a with _ | a
    · rw [ha, hg0]; exact Nat.zero_le _
    · have hlt : a < k + 1 := by omega
      have h1 := hgs ⟨a, hlt⟩
      simp only at h1
      rw [ha, h1]
      have : (⟨a, hlt⟩ : Fin (k + 1)) < i := Fin.mk_lt_mk.mpr (by omega)
      exact Nat.succ_le_of_lt (e.strictMono this)
  -- the permutation
  set rot := finRotate (k + 1) with hrot
  have hπinj : Function.Injective fun i => jof (rot.symm i) :=
    hjof_inj.comp rot.symm.injective
  set π : Equiv.Perm (Fin (k + 1)) :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hπinj) with hπ
  have hπapp : ∀ i, π i = jof (rot.symm i) := fun i => rfl
  have hrot0 : rot.symm 0 = Fin.last k := by
    rw [Equiv.symm_apply_eq, hrot, finRotate_last]
  have hπ0 : π 0 = 0 := by
    rw [hπapp, hrot0]
    apply htp_inj
    rw [hjof, helast, htp0]
  refine ⟨π, hπ0, fun i => (List.range' (g i) (g ((i : ℕ) + 1) - g i)).map f, ?_, ?_, ?_⟩
  · intro i
    have hlen : 0 < g ((i : ℕ) + 1) - g i := by have := hge i; rw [hgs i]; omega
    refine ⟨isChain_map_range' f _ _ fun a ha hb => ⟨hfs a, fun j hj => ?_⟩, ?_, ?_⟩
    · -- no fictive tail inside a segment
      have hae : a < e i := by rw [hgs i] at hb; omega
      have hjt : tp j = a := hpos_eq _ _ (by have := heP i; omega) hj.symm
      obtain ⟨i', hi'⟩ := hTe a (mem_image.mpr ⟨j, mem_univ _, hjt⟩)
      have hlt : i' < i := e.lt_iff_lt.mp (by rw [hi']; exact hae)
      obtain ⟨b, hb'⟩ : ∃ b, (i : ℕ) = b := ⟨_, rfl⟩
      rcases b with _ | b
      · exact absurd hlt (by simp [Fin.lt_def, hb'])
      · have hblt : b < k + 1 := by omega
        have h1 := hgs ⟨b, hblt⟩
        simp only at h1
        rw [hb', h1] at ha
        have : (⟨b, hblt⟩ : Fin (k + 1)) < i' := e.lt_iff_lt.mp (by rw [hi']; omega)
        rw [Fin.lt_def] at this hlt
        simp only at this
        omega
    · -- the head
      show ((List.range' (g i) (g ((i : ℕ) + 1) - g i)).map f).head? = some (M (π i)).2
      obtain ⟨n', hn'⟩ : ∃ n', g ((i : ℕ) + 1) - g i = n' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hlen).symm⟩
      rw [hn', List.range'_succ, List.map_cons, List.head?_cons, hπapp]
      congr 1
      obtain ⟨b, hb'⟩ : ∃ b, (i : ℕ) = b := ⟨_, rfl⟩
      rcases b with _ | b
      · have hi0 : i = 0 := Fin.ext hb'
        subst hi0
        rw [← hπapp, hπ0, hb', hg0]
        rfl
      · have hblt : b < k + 1 := by omega
        have hi : i = ⟨b + 1, by omega⟩ := Fin.ext hb'
        have h1 := hgs ⟨b, hblt⟩
        simp only at h1
        rw [hb', h1, hi, finRotate_symm_succ, ← hM, ← hftp, hjof, hfs]
    · -- the last vertex
      show ((List.range' (g i) (g ((i : ℕ) + 1) - g i)).map f).getLast? =
        some (M (π (finRotate (k + 1) i))).1
      rw [List.getLast?_eq_some_getLast (by simp; omega), List.getLast_map,
        List.getLast_range']
      congr 1
      rw [hπapp, Equiv.symm_apply_apply, ← hftp, hjof]
      congr 1
      have h1 := hge i
      have h2 := hgs i
      omega
  · -- the segments concatenate to the orbit
    have hflat : (List.ofFn fun i : Fin (k + 1) =>
        (List.range' (g i) (g ((i : ℕ) + 1) - g i)).map f).flatten =
        (List.range' 0 P).map f := by
      have : (List.ofFn fun i : Fin (k + 1) =>
          (List.range' (g i) (g ((i : ℕ) + 1) - g i)).map f) =
          (List.ofFn fun i : Fin (k + 1) => List.range' (g i) (g ((i : ℕ) + 1) - g i)).map
            (List.map f) := by
        rw [List.map_ofFn]; rfl
      rw [this, ← List.map_flatten, flatten_ofFn_range' g hgmono, hg0, hgk, Nat.sub_zero]
    rw [hflat]
    refine List.Nodup.map_on (fun a ha b hb h => ?_) List.nodup_range'
    simp only [List.mem_range'_1] at ha hb
    exact hinjf a b (by omega) (by omega) h
  · intro v
    have hflat : (List.ofFn fun i : Fin (k + 1) =>
        (List.range' (g i) (g ((i : ℕ) + 1) - g i)).map f).flatten =
        (List.range' 0 P).map f := by
      have : (List.ofFn fun i : Fin (k + 1) =>
          (List.range' (g i) (g ((i : ℕ) + 1) - g i)).map f) =
          (List.ofFn fun i : Fin (k + 1) => List.range' (g i) (g ((i : ℕ) + 1) - g i)).map
            (List.map f) := by
        rw [List.map_ofFn]; rfl
      rw [this, ← List.map_flatten, flatten_ofFn_range' g hgmono, hg0, hgk, Nat.sub_zero]
    rw [hflat, List.mem_map]
    exact ⟨pos v, List.mem_range'_1.mpr ⟨Nat.zero_le _, by have := hpos v; omega⟩, hfpos v⟩

omit [Fintype X] in
theorem IsSeg.cast {R : X → X → Prop} {k k' : ℕ} (h : k = k') {M : Fin k → X × X}
    {Q : Fin k → List X} (hQ : IsSeg R M Q) :
    IsSeg R (fun i => M (Fin.cast h.symm i)) (fun i => Q (Fin.cast h.symm i)) := by
  subst h
  simpa using hQ

/-- `exists_seg_of_single_cycle` for fictive arcs `Fin.append f a` (one arc `f 0` kept first):
the cycle visits the arcs `a` in the order of some permutation `π`. -/
theorem exists_seg_append (σ : Equiv.Perm X) (hσ : ∀ x y, σ.SameCycle x y) {n : ℕ}
    (f : Fin 1 → X × X) (a : Fin n → X × X)
    (hM : ∀ j, σ (Fin.append f a j).1 = (Fin.append f a j).2)
    (hinj : Function.Injective fun j => (Fin.append f a j).1) :
    ∃ π : Equiv.Perm (Fin n), ∃ Q : Fin (1 + n) → List X,
      IsSeg (fun x y => σ x = y ∧ ∀ j, (Fin.append f a j).1 ≠ x) (Fin.append f (a ∘ π)) Q ∧
      (List.ofFn Q).flatten.Nodup ∧ ∀ v, v ∈ (List.ofFn Q).flatten := by
  have h : 1 + n = n + 1 := Nat.add_comm 1 n
  obtain ⟨π, hπ0, Q, hQ, hnd, hmem⟩ := exists_seg_of_single_cycle σ hσ
    (fun i => Fin.append f a (Fin.cast h.symm i)) (fun i => hM _)
    (fun i j hij => Fin.cast_injective _ (hinj hij))
  have hne : ∀ k : Fin n, π k.succ ≠ 0 := fun k hk =>
    Fin.succ_ne_zero k (π.injective (hk.trans hπ0.symm))
  set π' : Fin n → Fin n := fun k => (π k.succ).pred (hne k) with hπ'def
  have hπ' : ∀ k, (π' k).succ = π k.succ := fun k => Fin.succ_pred _ _
  have hπ'inj : Function.Injective π' := by
    intro k l hkl
    have := congrArg Fin.succ hkl
    rw [hπ', hπ'] at this
    exact Fin.succ_injective _ (π.injective this)
  set E := Equiv.ofBijective π' (Finite.injective_iff_bijective.mp hπ'inj) with hE
  have hEapp : ∀ k, E k = π' k := fun k => rfl
  have hflat : (List.ofFn fun i => Q (Fin.cast h i)) = List.ofFn Q :=
    (List.ofFn_congr h.symm Q).symm
  refine ⟨E, fun i => Q (Fin.cast h i), ?_, by rw [hflat]; exact hnd, by rw [hflat]; exact hmem⟩
  have key : Fin.append f (a ∘ E) =
      fun i => Fin.append f a (Fin.cast h.symm (π (Fin.cast h i))) := by
    funext i
    refine Fin.addCases (fun i0 => ?_) (fun k => ?_) i
    · obtain rfl : i0 = 0 := Subsingleton.elim _ _
      have e1 : Fin.cast h (Fin.castAdd n (0 : Fin 1)) = 0 := Fin.ext (by simp)
      have e2 : Fin.cast h.symm (0 : Fin (n + 1)) = Fin.castAdd n (0 : Fin 1) :=
        Fin.ext (by simp)
      rw [e1, hπ0, e2, Fin.append_left, Fin.append_left]
    · have e1 : Fin.cast h (Fin.natAdd 1 k) = k.succ := Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]; omega)
      have e2 : Fin.cast h.symm (π' k).succ = Fin.natAdd 1 (π' k) := Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]; omega)
      rw [e1, ← hπ', e2, Fin.append_right, Fin.append_right, Function.comp_apply, hEapp]
  rw [key]
  refine (hQ.cast h.symm).mono fun x y hxy => ⟨hxy.1, fun j hj => hxy.2 (Fin.cast h j) ?_⟩
  simpa using hj

theorem IsSeg.map_val {V : Type*} {S : Finset V} {R : S → S → Prop} {R' : V → V → Prop}
    (hR : ∀ x y, R x y → R' x y) {k : ℕ} {M : Fin k → S × S} {Q : Fin k → List S}
    (hQ : IsSeg R M Q) :
    IsSeg R' (fun i => ((M i).1.val, (M i).2.val)) (fun i => (Q i).map Subtype.val) := by
  intro j
  obtain ⟨h1, h2, h3⟩ := hQ j
  refine ⟨(List.isChain_map _).mpr (h1.imp fun x y h => hR x y h), ?_, ?_⟩
  · rw [List.head?_map, h2]; rfl
  · rw [List.getLast?_map, h3]; rfl

omit [Fintype X] in
/-- A Hamilton cycle on `S` (a permutation of `S` with a single orbit) containing the fictive arcs
`Fin.append f a` is consistent with `Fin.append f (a ∘ π)` for some permutation `π`. -/
theorem exists_consistent_append {S : Finset X} (σ : Equiv.Perm S)
    (hσ : ∀ x y, σ.SameCycle x y) {n : ℕ} (f : Fin 1 → X × X) (a : Fin n → X × X)
    (hS : ∀ j, (Fin.append f a j).1 ∈ S ∧ (Fin.append f a j).2 ∈ S)
    (hM : ∀ j, (σ ⟨_, (hS j).1⟩ : X) = (Fin.append f a j).2)
    (hinj : Function.Injective fun j => (Fin.append f a j).1) :
    ∃ π : Equiv.Perm (Fin n), ∃ Q : Fin (1 + n) → List X,
      IsConsistentCycle (fun u v => ∃ hu : u ∈ S, (σ ⟨u, hu⟩ : X) = v ∧
        ∀ j, (Fin.append f a j).1 ≠ u) S (Fin.append f (a ∘ π)) Q := by
  classical
  set MS : Fin (1 + n) → S × S := fun j => (⟨_, (hS j).1⟩, ⟨_, (hS j).2⟩) with hMS
  have happ : Fin.append (fun i => MS (Fin.castAdd n i)) (fun k => MS (Fin.natAdd 1 k)) = MS :=
    Fin.append_castAdd_natAdd
  obtain ⟨π, Q, hQ, hnd, hmem⟩ := exists_seg_append σ hσ (fun i => MS (Fin.castAdd n i))
    (fun k => MS (Fin.natAdd 1 k)) (fun j => by rw [happ]; exact Subtype.ext (hM j))
    (fun i j hij => by
      rw [happ] at hij
      exact hinj (congrArg Subtype.val hij))
  refine ⟨π, fun i => (Q i).map Subtype.val, ⟨?_, ?_, ?_⟩⟩
  · have hmap := hQ.map_val (R' := fun u v => ∃ hu : u ∈ S, (σ ⟨u, hu⟩ : X) = v ∧
        ∀ j, (Fin.append f a j).1 ≠ u) (fun x y hxy => ⟨x.2, by rw [← hxy.1], fun j hj => by
          have := hxy.2 j
          rw [happ] at this
          exact this (Subtype.ext hj)⟩)
    convert hmap using 1
    funext i
    refine Fin.addCases (fun i0 => ?_) (fun k => ?_) i
    · simp [MS]
    · simp [MS]
  · have : (List.ofFn fun i => (Q i).map Subtype.val).flatten =
        (List.ofFn Q).flatten.map Subtype.val := by
      rw [List.map_flatten, List.map_ofFn]; rfl
    rw [this]
    exact hnd.map Subtype.val_injective
  · intro v
    have : (List.ofFn fun i => (Q i).map Subtype.val).flatten =
        (List.ofFn Q).flatten.map Subtype.val := by
      rw [List.map_flatten, List.map_ofFn]; rfl
    rw [this, List.mem_map]
    exact ⟨fun ⟨x, _, hx⟩ => hx ▸ x.2, fun hv => ⟨⟨v, hv⟩, hmem _, rfl⟩⟩

end CKLOT
