/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.ExtendHES

@[expose] public section

/-!
# Lemma 2.6.2 for matching exceptional systems

For a matching exceptional system `J` (`ℓ = 0`) the fictive matchings are `J*_A = {AA-paths}`,
`J*_B = {BB-paths}` (`ExcSys.starA_of_zero`). A directed Hamilton cycle on `A` through `J*_A`
becomes a Hamilton cycle on `A ∪ A₀` once every fictive arc is replaced by its `AA`-path, and
similarly on `B ∪ B₀`.

* `exists_side_list`: a single-orbit permutation of `S` containing arcs `M j`, with the arcs
  replaced by paths `ι j`, is a cyclic list (the cycle contraction for any number of arcs, also
  `0`).
* `exists_side_cycle_list`: the same, as a Hamilton cycle on `S ∪ S₀` when the interiors are
  disjoint and cover `S₀`.
* `exists_two_cycles_of_side_cycles` (gluing for `ℓ = 0`, Cor. 2.9.5(ii)(b2)): the variant of
  `exists_ham_of_side_cycles` giving two cycles, on `A ∪ A₀` and on `B ∪ B₀`, with the same
  step relation.
* `exists_extend_mes` (**Lemma 2.6.2(iii)**): edge-disjoint extensions of a family of matching
  exceptional systems, in the format of `exists_extend_hes`.
-/

namespace CKLOT

open Finset
open scoped Classical

universe u

theorem count_of_nodup_mem {X : Type*} [DecidableEq X] {l : List X} {S : Finset X}
    (hnd : l.Nodup) (hmem : ∀ v, v ∈ l ↔ v ∈ S) (a : X) :
    l.count a = if a ∈ S then 1 else 0 := by
  split_ifs with h
  · exact List.count_eq_one_of_mem hnd ((hmem a).mpr h)
  · exact List.count_eq_zero_of_not_mem fun h' => h ((hmem a).mp h')

/-- **Contracting a Hamilton cycle along fictive arcs.** A permutation `σ` of `S` with a single
orbit, containing the arcs `M j` (distinct tails), with every arc `M j` replaced by a path with
interior `ι j`, is a cyclic list whose steps are real arcs of `σ` or path edges, and which
contains every vertex of `S` once plus the interiors. -/
theorem exists_side_list {X : Type*} [DecidableEq X] {S : Finset X} (σ : Equiv.Perm S)
    (hσ : ∀ x y, σ.SameCycle x y) (hne : S.Nonempty) {k : ℕ} (M : Fin k → X × X)
    (hS : ∀ j, (M j).1 ∈ S ∧ (M j).2 ∈ S) (hM : ∀ j, (σ ⟨_, (hS j).1⟩ : X) = (M j).2)
    (hinj : Function.Injective fun j => (M j).1) {Rj : X → X → Prop} (ι : Fin k → List X)
    (hι : ∀ j, Link Rj (M j).1 (ι j) (M j).2) :
    ∃ L : List X, CycChain (fun u v =>
        (∃ hu : u ∈ S, (σ ⟨u, hu⟩ : X) = v ∧ ∀ j, (M j).1 ≠ u) ∨ Rj u v) L ∧
      ∀ a, L.count a = (if a ∈ S then 1 else 0) + ∑ j, (ι j).count a := by
  set Rel : X → X → Prop := fun u v =>
    (∃ hu : u ∈ S, (σ ⟨u, hu⟩ : X) = v ∧ ∀ j, (M j).1 ≠ u) ∨ Rj u v with hRel
  cases k with
  | zero =>
    obtain ⟨x0, hx0⟩ := hne
    obtain ⟨π, -, Q, hQ, hnd, hmem⟩ := exists_seg_of_single_cycle σ hσ (k := 0)
      (fun _ => ((⟨x0, hx0⟩ : S), σ ⟨x0, hx0⟩)) (fun _ => rfl)
      (fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega))
    obtain ⟨hc, hh, hl⟩ := hQ 0
    simp only at hh hl
    simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil] at hnd hmem
    refine ⟨(Q 0).map Subtype.val, ?_, fun a => ?_⟩
    · unfold CycChain
      obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hh
      have htake : ((Q 0).map Subtype.val).take 1 = [((σ ⟨x0, hx0⟩ : S) : X)] := by
        rw [ht]
        simp
      rw [htake]
      have hc' : ((Q 0).map Subtype.val).IsChain Rel :=
        (List.isChain_map _).mpr (hc.imp fun y z hyz =>
          Or.inl ⟨y.2, congrArg Subtype.val hyz.1, fun j => j.elim0⟩)
      have hl' : ((Q 0).map Subtype.val).getLast? = some x0 := by
        rw [List.getLast?_map, hl]
        rfl
      have hlink : Link Rel x0 [] ((σ ⟨x0, hx0⟩ : S) : X) :=
        List.isChain_cons_cons.mpr ⟨Or.inl ⟨hx0, rfl, fun j => j.elim0⟩,
          List.isChain_singleton _⟩
      have := isChain_splice hc' (List.isChain_singleton _) hl' rfl hlink
      simpa using this
    · rw [count_of_nodup_mem (S := S) (hnd.map Subtype.val_injective) (fun v => ⟨fun h => by
          obtain ⟨y, -, rfl⟩ := List.mem_map.mp h
          exact y.2, fun h => List.mem_map.mpr ⟨⟨v, h⟩, hmem _, rfl⟩⟩) a]
      simp
  | succ n =>
    have h1n : 1 + n = n + 1 := Nat.add_comm 1 n
    set f : Fin 1 → X × X := fun _ => M 0 with hf
    set a : Fin n → X × X := fun i => M i.succ with ha
    have hFA : ∀ j, Fin.append f a j = M (Fin.cast h1n j) := by
      intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [Fin.append_left]
        exact congrArg M (Fin.ext (by simp only [Fin.val_zero, Fin.val_cast, Fin.val_castAdd]; have := i.isLt; omega))
      · rw [Fin.append_right]
        exact congrArg M (Fin.ext (by simp only [Fin.val_succ, Fin.val_cast, Fin.val_natAdd]; omega))
    have hS' : ∀ j, (Fin.append f a j).1 ∈ S ∧ (Fin.append f a j).2 ∈ S := fun j => by
      rw [hFA]
      exact hS _
    have hM' : ∀ j, (σ ⟨_, (hS' j).1⟩ : X) = (Fin.append f a j).2 := by
      intro j
      have e : (⟨(Fin.append f a j).1, (hS' j).1⟩ : S) = ⟨(M (Fin.cast h1n j)).1, (hS _).1⟩ :=
        Subtype.ext (congrArg Prod.fst (hFA j))
      rw [e, hM, hFA]
    have hinj' : Function.Injective fun j => (Fin.append f a j).1 := by
      intro j j' hjj
      simp only [hFA] at hjj
      exact Fin.cast_injective h1n (hinj hjj)
    obtain ⟨π, Q, hQ⟩ := exists_consistent_append σ hσ f a hS' hM' hinj'
    have hRS : ∀ u v, (∃ hu : u ∈ S, (σ ⟨u, hu⟩ : X) = v ∧ ∀ j, (Fin.append f a j).1 ≠ u) →
        Rel u v := by
      rintro u v ⟨hu, hv, hne⟩
      refine Or.inl ⟨hu, hv, fun j hj => hne (Fin.cast h1n.symm j) ?_⟩
      rw [hFA]
      simpa using hj
    obtain ⟨Q', hQ', hcount⟩ := IsSeg.contract (R := Rel) Nat.one_pos f n (a ∘ π)
      (fun k => ι (π k).succ) (Fin.append f (a ∘ π)) Q (fun j => Fin.append_left _ _ j)
      (fun k => Fin.append_right _ _ k) (hQ.seg.mono hRS)
      (fun k => (hι (π k).succ).mono fun _ _ h => Or.inr h)
    obtain ⟨hc, hh, hl⟩ := hQ' 0
    refine ⟨Q' 0 ++ ι 0, ?_, fun x => ?_⟩
    · unfold CycChain
      obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hh
      have htake : (Q' 0 ++ ι 0).take 1 = [(M 0).2] := by
        rw [ht]
        simp [hf]
      rw [htake]
      exact isChain_splice hc (List.isChain_singleton _) hl rfl
        ((hι 0).mono fun _ _ h => Or.inr h)
    · have hQ'0 : (List.ofFn Q').flatten = Q' 0 := by simp
      have h1 := hcount x
      rw [hQ'0, count_flatten_ofFn (fun k => ι (π k).succ)] at h1
      have h2 : (List.ofFn Q).flatten.count x = if x ∈ S then 1 else 0 :=
        count_of_nodup_mem hQ.nodup hQ.mem x
      have h3 : ∑ k : Fin n, (ι (π k).succ).count x = ∑ k : Fin n, (ι k.succ).count x :=
        Equiv.sum_comp π (fun k : Fin n => (ι k.succ).count x)
      have h4 : ∑ j, (ι j).count x = (ι 0).count x + ∑ k : Fin n, (ι k.succ).count x :=
        Fin.sum_univ_succ _
      rw [List.count_append, h4]
      omega

/-- **A Hamilton cycle on `S ∪ S₀`** from a single-orbit permutation of `S` through the arcs
`M j`, each replaced by a path whose interior lies in `S₀`; the interiors are disjoint and cover
`S₀`. -/
theorem exists_side_cycle_list {X : Type*} [DecidableEq X] {S S₀ : Finset X}
    (hSS : Disjoint S S₀) (σ : Equiv.Perm S) (hσ : ∀ x y, σ.SameCycle x y) (hne : S.Nonempty)
    {k : ℕ} (M : Fin k → X × X) (hS : ∀ j, (M j).1 ∈ S ∧ (M j).2 ∈ S)
    (hM : ∀ j, (σ ⟨_, (hS j).1⟩ : X) = (M j).2) (hinj : Function.Injective fun j => (M j).1)
    {Rj : X → X → Prop} (ι : Fin k → List X) (hι : ∀ j, Link Rj (M j).1 (ι j) (M j).2)
    (hι0 : ∀ j, ∀ v ∈ ι j, v ∈ S₀) (hcnt : ∀ a, ∑ j, (ι j).count a ≤ 1)
    (hcov : ∀ v ∈ S₀, ∃ j, v ∈ ι j) :
    ∃ L : List X, L.Nodup ∧ (∀ v, v ∈ L ↔ v ∈ S ∪ S₀) ∧ CycChain (fun u v =>
        (∃ hu : u ∈ S, (σ ⟨u, hu⟩ : X) = v ∧ ∀ j, (M j).1 ≠ u) ∨ Rj u v) L := by
  obtain ⟨L, hc, hcount⟩ := exists_side_list σ hσ hne M hS hM hinj ι hι
  refine ⟨L, List.nodup_iff_count_le_one.mpr fun a => ?_, fun v => ?_, hc⟩
  · rw [hcount a]
    by_cases ha : a ∈ S
    · rw [if_pos ha]
      have : ∑ j, (ι j).count a = 0 := Finset.sum_eq_zero fun j _ =>
        List.count_eq_zero_of_not_mem fun h => disjoint_left.mp hSS ha (hι0 j a h)
      omega
    · rw [if_neg ha]
      have := hcnt a
      omega
  · rw [← List.count_pos_iff, hcount v, mem_union]
    constructor
    · intro h
      by_cases hv : v ∈ S
      · exact Or.inl hv
      · rw [if_neg hv, zero_add] at h
        obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          (show ∑ j, (ι j).count v ≠ 0 by omega)
        exact Or.inr (hι0 j v (List.count_pos_iff.mp (Nat.pos_of_ne_zero hj)))
    · rintro (hv | hv)
      · rw [if_pos hv]
        omega
      · obtain ⟨j, hj⟩ := hcov v hv
        have h1 : (ι j).count v ≤ ∑ j, (ι j).count v :=
          Finset.single_le_sum (f := fun j => (ι j).count v) (fun j _ => Nat.zero_le _) (mem_univ j)
        have h2 := List.count_pos_iff.mpr hj
        omega

variable {V : Type*}

/-- For `ℓ = 0` the fictive matching `J*_A` consists of the `AA`-paths. -/
theorem ExcSys.starA_of_zero (J : ExcSys V) (h : J.ℓ = 0) (j : Fin (J.ℓ + J.na)) :
    J.starA j = ((J.aa (Fin.cast (by omega) j)).src, (J.aa (Fin.cast (by omega) j)).tgt) := by
  obtain ⟨ℓ, pa, pb, na, aa, nb, bb⟩ := J
  simp only at h
  subst h
  rw [ExcSys.starA, Fin.append_left_nil _ _ rfl]
  rfl

/-- For `ℓ = 0` the fictive matching `J*_B` consists of the `BB`-paths. -/
theorem ExcSys.starB_of_zero (J : ExcSys V) (h : J.ℓ = 0) (j : Fin (J.ℓ + J.nb)) :
    J.starB j = ((J.bb (Fin.cast (by omega) j)).src, (J.bb (Fin.cast (by omega) j)).tgt) := by
  obtain ⟨ℓ, pa, pb, na, aa, nb, bb⟩ := J
  simp only at h
  subst h
  rw [ExcSys.starB, Fin.append_left_nil _ _ rfl]
  rfl

theorem ExcSys.aa_disjoint (J : ExcSys V) (h : J.verts.Nodup) {k k' : Fin J.na} (hk : k ≠ k') :
    (J.aa k).toList.Disjoint (J.aa k').toList := by
  unfold ExcSys.verts at h
  have hpw := (List.nodup_flatten.mp h).2
  have hsub : (List.ofFn J.aa).Sublist J.paths := by
    unfold ExcSys.paths
    exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  have h2 := hpw.sublist (hsub.map JPath.toList)
  rw [List.pairwise_map, List.pairwise_ofFn] at h2
  rcases lt_or_gt_of_ne hk with h1 | h1
  · exact h2 h1
  · exact (h2 h1).symm

theorem ExcSys.bb_disjoint (J : ExcSys V) (h : J.verts.Nodup) {k k' : Fin J.nb} (hk : k ≠ k') :
    (J.bb k).toList.Disjoint (J.bb k').toList := by
  unfold ExcSys.verts at h
  have hpw := (List.nodup_flatten.mp h).2
  have hsub : (List.ofFn J.bb).Sublist J.paths := by
    unfold ExcSys.paths
    exact List.sublist_append_right _ _
  have h2 := hpw.sublist (hsub.map JPath.toList)
  rw [List.pairwise_map, List.pairwise_ofFn] at h2
  rcases lt_or_gt_of_ne hk with h1 | h1
  · exact h2 h1
  · exact (h2 h1).symm

theorem ExcSys.toList_nodup (J : ExcSys V) (h : J.verts.Nodup) {p : JPath V}
    (hp : p ∈ J.paths) : p.toList.Nodup := by
  unfold ExcSys.verts at h
  exact (List.nodup_flatten.mp h).1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- For `ℓ = 0`, the fictive arcs `J*_A` form a loop-free matching. -/
theorem ExcSys.starA_sep_zero (J : ExcSys V) (h : J.verts.Nodup) (hℓ : J.ℓ = 0) :
    (∀ j j', j ≠ j' → (J.starA j).1 ≠ (J.starA j').1 ∧ (J.starA j).1 ≠ (J.starA j').2 ∧
      (J.starA j).2 ≠ (J.starA j').1 ∧ (J.starA j).2 ≠ (J.starA j').2) ∧
    (∀ j, (J.starA j).1 ≠ (J.starA j).2) := by
  have hc0 : J.ℓ + J.na = J.na := by omega
  have hc := J.starA_of_zero hℓ
  refine ⟨sep_of_slots _ (fun j => (J.aa (Fin.cast hc0 j)).toList)
    (fun j => by rw [hc]; exact ⟨JPath.src_mem _, JPath.tgt_mem _⟩)
    (fun j j' hjj => J.aa_disjoint h (fun e => hjj (Fin.cast_injective _ e))), fun j => ?_⟩
  rw [hc]
  exact JPath.src_ne_tgt (J.toList_nodup h (J.mem_paths_aa _))

/-- For `ℓ = 0`, the fictive arcs `J*_B` form a loop-free matching. -/
theorem ExcSys.starB_sep_zero (J : ExcSys V) (h : J.verts.Nodup) (hℓ : J.ℓ = 0) :
    (∀ j j', j ≠ j' → (J.starB j).1 ≠ (J.starB j').1 ∧ (J.starB j).1 ≠ (J.starB j').2 ∧
      (J.starB j).2 ≠ (J.starB j').1 ∧ (J.starB j).2 ≠ (J.starB j').2) ∧
    (∀ j, (J.starB j).1 ≠ (J.starB j).2) := by
  have hc0 : J.ℓ + J.nb = J.nb := by omega
  have hc := J.starB_of_zero hℓ
  refine ⟨sep_of_slots _ (fun j => (J.bb (Fin.cast hc0 j)).toList)
    (fun j => by rw [hc]; exact ⟨JPath.src_mem _, JPath.tgt_mem _⟩)
    (fun j j' hjj => J.bb_disjoint h (fun e => hjj (Fin.cast_injective _ e))), fun j => ?_⟩
  rw [hc]
  exact JPath.src_ne_tgt (J.toList_nodup h (J.mem_paths_bb _))

/-- Every non-trivial path of a matching exceptional system lies inside `A ∪ A₀` or inside
`B ∪ B₀`. -/
theorem IsMES.toList_side [DecidableEq V] {A A₀ B B₀ : Finset V} {J : ExcSys V}
    (hJ : IsMES A A₀ B B₀ J) {p : JPath V} (hp : p ∈ J.paths) :
    (∀ x ∈ p.toList, x ∈ A ∪ A₀) ∨ (∀ x ∈ p.toList, x ∈ B ∪ B₀) := by
  simp only [ExcSys.paths, List.mem_append, List.mem_ofFn] at hp
  rcases hp with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
  · exact (Fin.cast hJ.no_ab j).elim0
  · exact (Fin.cast hJ.no_ab j).elim0
  · left
    intro x hx
    unfold JPath.toList at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mem_union_left _ (hJ.aa_src k)
    rcases List.mem_append.mp hx with hx | hx
    · exact mem_union_right _ (hJ.aa_inner_mem k x hx)
    · rw [List.mem_singleton] at hx
      subst hx
      exact mem_union_left _ (hJ.aa_tgt k)
  · right
    intro x hx
    unfold JPath.toList at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mem_union_left _ (hJ.bb_src k)
    rcases List.mem_append.mp hx with hx | hx
    · exact mem_union_right _ (hJ.bb_inner_mem k x hx)
    · rw [List.mem_singleton] at hx
      subst hx
      exact mem_union_left _ (hJ.bb_tgt k)

theorem ExcSys.sum_count_aa_le [DecidableEq V] (J : ExcSys V) (h : J.verts.Nodup) (a : V) :
    ∑ k, (J.aa k).inner.count a ≤ 1 := by
  have h1 := J.count_inners a
  have h2 := List.nodup_iff_count_le_one.mp (J.inners_nodup h) a
  rw [count_flatten_ofFn (fun k => (J.aa k).inner)] at h1
  omega

theorem ExcSys.sum_count_bb_le [DecidableEq V] (J : ExcSys V) (h : J.verts.Nodup) (a : V) :
    ∑ k, (J.bb k).inner.count a ≤ 1 := by
  have h1 := J.count_inners a
  have h2 := List.nodup_iff_count_le_one.mp (J.inners_nodup h) a
  rw [count_flatten_ofFn (fun k => (J.bb k).inner)] at h1
  omega

/-- **Gluing for matching exceptional systems** (Proposition 2.3.1 for `ℓ = 0`, used in
Cor. 2.9.5(ii)(b2)): directed Hamilton cycles `σA` on `A` and `σB` on `B` containing the fictive
arcs `J*_A` and `J*_B` give a Hamilton cycle on `A ∪ A₀` and one on `B ∪ B₀`, with the steps of
`exists_ham_of_side_cycles`: real arcs of `σA`, of `σB`, or edges of `J`. -/
theorem exists_two_cycles_of_side_cycles [DecidableEq V] {A A₀ B B₀ : Finset V}
    (hA : Disjoint A (A₀ ∪ B₀)) (hB : Disjoint B (A₀ ∪ B₀)) (h0 : Disjoint A₀ B₀)
    (J : ExcSys V) (hJ : IsMES A A₀ B B₀ J) {Rj : V → V → Prop}
    (hlink : ∀ p ∈ J.paths, Link Rj p.src p.inner p.tgt)
    (σA : Equiv.Perm A) (hσA : ∀ x y, σA.SameCycle x y) (hAne : A.Nonempty)
    (hSA : ∀ j, (J.starA j).1 ∈ A ∧ (J.starA j).2 ∈ A)
    (hMA : ∀ j, (σA ⟨_, (hSA j).1⟩ : V) = (J.starA j).2)
    (hinjA : Function.Injective fun j => (J.starA j).1)
    (σB : Equiv.Perm B) (hσB : ∀ x y, σB.SameCycle x y) (hBne : B.Nonempty)
    (hSB : ∀ j, (J.starB j).1 ∈ B ∧ (J.starB j).2 ∈ B)
    (hMB : ∀ j, (σB ⟨_, (hSB j).1⟩ : V) = (J.starB j).2)
    (hinjB : Function.Injective fun j => (J.starB j).1) :
    ∃ TA TB : List V, TA.Nodup ∧ (∀ v, v ∈ TA ↔ v ∈ A ∪ A₀) ∧
      TB.Nodup ∧ (∀ v, v ∈ TB ↔ v ∈ B ∪ B₀) ∧
      CycChain (fun u v =>
        (∃ hu : u ∈ A, (σA ⟨u, hu⟩ : V) = v ∧ ∀ j, (J.starA j).1 ≠ u) ∨
        (∃ hv : v ∈ A, (σA ⟨v, hv⟩ : V) = u ∧ ∀ j, (J.starA j).1 ≠ v) ∨
        (∃ hu : u ∈ B, (σB ⟨u, hu⟩ : V) = v ∧ ∀ j, (J.starB j).1 ≠ u) ∨
        (∃ hv : v ∈ B, (σB ⟨v, hv⟩ : V) = u ∧ ∀ j, (J.starB j).1 ≠ v) ∨ Rj u v) TA ∧
      CycChain (fun u v =>
        (∃ hu : u ∈ A, (σA ⟨u, hu⟩ : V) = v ∧ ∀ j, (J.starA j).1 ≠ u) ∨
        (∃ hv : v ∈ A, (σA ⟨v, hv⟩ : V) = u ∧ ∀ j, (J.starA j).1 ≠ v) ∨
        (∃ hu : u ∈ B, (σB ⟨u, hu⟩ : V) = v ∧ ∀ j, (J.starB j).1 ≠ u) ∨
        (∃ hv : v ∈ B, (σB ⟨v, hv⟩ : V) = u ∧ ∀ j, (J.starB j).1 ≠ v) ∨ Rj u v) TB := by
  have hℓ := hJ.no_ab
  have hcA : J.ℓ + J.na = J.na := by omega
  have hcB : J.ℓ + J.nb = J.nb := by omega
  have hA0 : Disjoint A A₀ := disjoint_of_subset_right subset_union_left hA
  have hB0 : Disjoint B B₀ := disjoint_of_subset_right subset_union_right hB
  -- the paths through `V₀`: `AA`-paths cover `A₀`, `BB`-paths cover `B₀`
  have hcovA : ∀ v ∈ A₀, ∃ j : Fin (J.ℓ + J.na), v ∈ (J.aa (Fin.cast hcA j)).inner := by
    intro v hv
    obtain ⟨p, hp, hvp⟩ := hJ.cover v (mem_union_left _ hv)
    simp only [ExcSys.paths, List.mem_append, List.mem_ofFn] at hp
    rcases hp with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
    · exact (Fin.cast hℓ j).elim0
    · exact (Fin.cast hℓ j).elim0
    · exact ⟨Fin.cast hcA.symm k, by simpa using hvp⟩
    · exact absurd (hJ.bb_inner_mem k v hvp) (disjoint_left.mp h0 hv)
  have hcovB : ∀ v ∈ B₀, ∃ j : Fin (J.ℓ + J.nb), v ∈ (J.bb (Fin.cast hcB j)).inner := by
    intro v hv
    obtain ⟨p, hp, hvp⟩ := hJ.cover v (mem_union_right _ hv)
    simp only [ExcSys.paths, List.mem_append, List.mem_ofFn] at hp
    rcases hp with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
    · exact (Fin.cast hℓ j).elim0
    · exact (Fin.cast hℓ j).elim0
    · exact absurd (hJ.aa_inner_mem k v hvp) (disjoint_right.mp h0 hv)
    · exact ⟨Fin.cast hcB.symm k, by simpa using hvp⟩
  have hsumA : ∀ a, ∑ j : Fin (J.ℓ + J.na), (J.aa (Fin.cast hcA j)).inner.count a ≤ 1 := by
    intro a
    have : ∑ j : Fin (J.ℓ + J.na), (J.aa (Fin.cast hcA j)).inner.count a =
        ∑ k, (J.aa k).inner.count a :=
      Fintype.sum_equiv (finCongr hcA) _ _ (fun j => rfl)
    rw [this]
    exact J.sum_count_aa_le hJ.nodup a
  have hsumB : ∀ a, ∑ j : Fin (J.ℓ + J.nb), (J.bb (Fin.cast hcB j)).inner.count a ≤ 1 := by
    intro a
    have : ∑ j : Fin (J.ℓ + J.nb), (J.bb (Fin.cast hcB j)).inner.count a =
        ∑ k, (J.bb k).inner.count a :=
      Fintype.sum_equiv (finCongr hcB) _ _ (fun j => rfl)
    rw [this]
    exact J.sum_count_bb_le hJ.nodup a
  obtain ⟨TA, hA1, hA2, hA3⟩ := exists_side_cycle_list (Rj := Rj) hA0 σA hσA hAne J.starA hSA
    hMA hinjA (fun j => (J.aa (Fin.cast hcA j)).inner)
    (fun j => by rw [J.starA_of_zero hℓ j]; exact hlink _ (J.mem_paths_aa _))
    (fun j v hv => hJ.aa_inner_mem _ v hv) hsumA hcovA
  obtain ⟨TB, hB1, hB2, hB3⟩ := exists_side_cycle_list (Rj := Rj) hB0 σB hσB hBne J.starB hSB
    hMB hinjB (fun j => (J.bb (Fin.cast hcB j)).inner)
    (fun j => by rw [J.starB_of_zero hℓ j]; exact hlink _ (J.mem_paths_bb _))
    (fun j v hv => hJ.bb_inner_mem _ v hv) hsumB hcovB
  refine ⟨TA, TB, hA1, hA2, hB1, hB2, ?_, ?_⟩
  · unfold CycChain at hA3 ⊢
    exact hA3.imp fun u v h => h.elim Or.inl (fun h => Or.inr (Or.inr (Or.inr (Or.inr h))))
  · unfold CycChain at hB3 ⊢
    exact hB3.imp fun u v h =>
      h.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr (Or.inr h))))

end CKLOT
