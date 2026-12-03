/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.EllSegments
public import CKLOTTwoCliques.TwoCliques.ApproxDecomp

/-!
# Gluing side cycles for Hamilton exceptional systems with any number of `AB`-paths

`exists_ham_of_side_cycles_ell` (Proposition 2.3.1(i) / 5.3.1(i) for general `ℓ ≥ 1`): let `J` be
a Hamilton exceptional system with `2ℓ` `AB`-paths. Let `σA` be a directed Hamilton cycle on `A`
containing the fictive arcs `J*_{A,dir}`, which visits the tails `x₁, x₃, …, x_{2ℓ-1}` of the
arcs `x_{2j-1} → x_{2j}` in this cyclic order (given by a cyclic enumeration `TA` of `σA` in which
these tails form a sublist), and similarly `σB` on `B` for `J*_{B,dir}` and the tails
`y₂, y₄, …, y_{2ℓ}`. Then the real arcs of `σA`, `σB` and the edges of `J` form a Hamilton cycle
on `A ∪ B ∪ V₀`. The `AA`- and `BB`-arcs may be visited in any order.

Proof: the side cycles are cut at the `AB`-part of the fictive matching only
(`exists_seg_of_cycChain`), and the `AA`- and `BB`-arcs are replaced by their paths inside the
segments (`exists_consistent_expand`). This is Proposition 2.3.1(i) for the exceptional system
`J' = J - (AA-paths) - (BB-paths)` with respect to the partition `A ∪ V(AA-paths)`,
`B ∪ V(BB-paths)`, `V(AB-paths) ∩ V₀`.
-/

@[expose] public section

namespace CKLOT

open Finset

variable {V : Type*}

/-- The arcs `f`, followed by the arcs `src → tgt` of the paths `a`. -/
def appArcs {k na : ℕ} (f : Fin k → V × V) (a : Fin na → JPath V) : Fin (k + na) → V × V :=
  Fin.append f fun i => ((a i).src, (a i).tgt)

theorem appArcs_left {k na : ℕ} (f : Fin k → V × V) (a : Fin na → JPath V) (j : Fin k) :
    appArcs f a (Fin.castAdd na j) = f j := Fin.append_left _ _ _

theorem appArcs_right {k na : ℕ} (f : Fin k → V × V) (a : Fin na → JPath V) (i : Fin na) :
    appArcs f a (Fin.natAdd k i) = ((a i).src, (a i).tgt) := Fin.append_right _ _ _

theorem isChain_flatMap_ext {R S : V → V → Prop} (ext : V → List V) :
    ∀ {l : List V}, l.IsChain S → (∀ x y, S x y → (x :: (ext x ++ [y])).IsChain R) →
      (∀ x ∈ l.getLast?, ext x = []) → (l.flatMap fun u => u :: ext u).IsChain R
  | [], _, _, _ => by simp
  | [x], _, _, hl => by simp [hl x (by simp)]
  | x :: y :: l, h, hS, hl => by
    rw [List.isChain_cons_cons] at h
    have ih := isChain_flatMap_ext ext h.2 hS (fun z hz => hl z (by simpa using hz))
    simp only [List.flatMap_cons] at ih ⊢
    exact isChain_glue (l₁ := x :: ext x) (a := y)
      (l₂ := ext y ++ l.flatMap fun u => u :: ext u) (hS x y h.1) ih

theorem head?_flatMap_ext (ext : V → List V) (l : List V) :
    (l.flatMap fun u => u :: ext u).head? = l.head? := by
  cases l <;> simp

theorem getLast?_flatMap_ext (ext : V → List V) {l : List V} {x : V} (h : l.getLast? = some x)
    (hx : ext x = []) : (l.flatMap fun u => u :: ext u).getLast? = some x := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
  simp [List.flatMap_append, hx]

theorem flatten_map_flatMap (g : V → List V) : ∀ LL : List (List V),
    (LL.map fun l => l.flatMap g).flatten = LL.flatten.flatMap g
  | [] => rfl
  | l :: LL => by simp [flatten_map_flatMap g LL, List.flatMap_append]

/-- **Expanding the contractible fictive arcs of an ordered side cycle.** `σ` is a directed
Hamilton cycle on `S` containing the arcs `f` (visited in their order) and the arcs of the paths
`a` (in any order), whose interiors lie outside `S`. Replacing the arcs of the paths `a` by the
paths gives a Hamilton cycle on `S ∪ V(a)` consistent with `f`. -/
theorem exists_consistent_expand [DecidableEq V] {S : Finset V} (σ : Equiv.Perm S) {k na : ℕ}
    (f : Fin (k + 1) → V × V) (a : Fin na → JPath V) {Rj : V → V → Prop}
    (hlink : ∀ i, Link Rj (a i).src (a i).inner (a i).tgt)
    (hS : ∀ j, (appArcs f a j).1 ∈ S ∧ (appArcs f a j).2 ∈ S)
    (hM : ∀ j, (σ ⟨_, (hS j).1⟩ : V) = (appArcs f a j).2)
    (hinj : Function.Injective fun j => (appArcs f a j).1)
    (hout : ∀ i, ∀ v ∈ (a i).inner, v ∉ S)
    (hnd : (List.ofFn fun i => (a i).inner).flatten.Nodup)
    (T : List V) (hT : T.Nodup) (hTS : ∀ v, v ∈ T ↔ v ∈ S)
    (hTc : CycChain (fun x y => ∃ hx : x ∈ S, (σ ⟨x, hx⟩ : V) = y) T)
    (hord : (List.ofFn fun j => (f j).1).Sublist T) :
    ∃ Q : Fin (k + 1) → List V, IsConsistentCycle
      (fun u v => (∃ hu : u ∈ S, (σ ⟨u, hu⟩ : V) = v ∧ ∀ j, (appArcs f a j).1 ≠ u) ∨ Rj u v)
      (S ∪ univ.biUnion fun i => (a i).inner.toFinset) f Q := by
  classical
  have hσ : ∀ x y (hx : x ∈ S) (hy : y ∈ S), x = y → (σ ⟨x, hx⟩ : V) = σ ⟨y, hy⟩ := by
    rintro x y hx hy rfl; rfl
  have hMf : ∀ j (hx : (f j).1 ∈ S), (σ ⟨_, hx⟩ : V) = (f j).2 := by
    intro j hx
    rw [hσ _ _ hx (hS (Fin.castAdd na j)).1 (by rw [appArcs_left]), hM, appArcs_left]
  have hMa : ∀ i (hx : (a i).src ∈ S), (σ ⟨_, hx⟩ : V) = (a i).tgt := by
    intro i hx
    rw [hσ _ _ hx (hS (Fin.natAdd (k + 1) i)).1 (by rw [appArcs_right]), hM, appArcs_right]
  have haS : ∀ i, (a i).src ∈ S := fun i => by
    have := (hS (Fin.natAdd (k + 1) i)).1
    rwa [appArcs_right] at this
  have hfa : ∀ j i, (f j).1 ≠ (a i).src := by
    intro j i h
    have := @hinj (Fin.castAdd na j) (Fin.natAdd (k + 1) i)
      (show (appArcs f a (Fin.castAdd na j)).1 = (appArcs f a (Fin.natAdd (k + 1) i)).1 by
        rw [appArcs_left, appArcs_right]; exact h)
    rw [Fin.ext_iff] at this
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    have := j.2
    omega
  have hainj : ∀ i i', (a i).src = (a i').src → i = i' := by
    intro i i' h
    have := @hinj (Fin.natAdd (k + 1) i) (Fin.natAdd (k + 1) i')
      (show (appArcs f a (Fin.natAdd (k + 1) i)).1 = (appArcs f a (Fin.natAdd (k + 1) i')).1 by
        rw [appArcs_right, appArcs_right]; exact h)
    rw [Fin.ext_iff] at this
    simp only [Fin.val_natAdd] at this
    exact Fin.ext (by omega)
  have hinnd : ∀ i, (a i).inner.Nodup := fun i =>
    (List.nodup_flatten.mp hnd).1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hindisj : ∀ i i', i ≠ i' → List.Disjoint (a i).inner (a i').inner := by
    intro i i' hii
    have hp := List.pairwise_ofFn.mp (List.nodup_flatten.mp hnd).2
    rcases lt_or_gt_of_ne hii with h | h
    · exact hp h
    · exact (hp h).symm
  -- the expansion of the contractible arcs
  obtain ⟨ext, hext_src, hext_nil⟩ : ∃ ext : V → List V,
      (∀ i, ext (a i).src = (a i).inner) ∧ (∀ u, (∀ i, (a i).src ≠ u) → ext u = []) := by
    refine ⟨fun u => if h : ∃ i, (a i).src = u then (a h.choose).inner else [], fun i => ?_,
      fun u hu => ?_⟩
    · have h : ∃ i', (a i').src = (a i).src := ⟨i, rfl⟩
      show (if h : ∃ i', (a i').src = (a i).src then (a h.choose).inner else []) = _
      rw [dif_pos h, hainj _ _ h.choose_spec]
    · show (if h : ∃ i, (a i).src = u then (a h.choose).inner else []) = _
      rw [dif_neg (fun ⟨i, hi⟩ => hu i hi)]
  have hext_mem : ∀ u v, v ∈ ext u → ∃ i, (a i).src = u ∧ v ∈ (a i).inner := by
    intro u v hv
    by_cases h : ∃ i, (a i).src = u
    · obtain ⟨i, rfl⟩ := h
      rw [hext_src] at hv
      exact ⟨i, rfl, hv⟩
    · rw [hext_nil u (fun i hi => h ⟨i, hi⟩)] at hv
      simp at hv
  -- cutting the cycle at the arcs `f`
  obtain ⟨Q0, hQ0, hperm⟩ := exists_seg_of_cycChain hT hTc f
    (fun j y hxy => by obtain ⟨hx, hy⟩ := hxy; exact hy.symm.trans (hMf j hx)) hord
  set RR : V → V → Prop := fun u v =>
    (∃ hu : u ∈ S, (σ ⟨u, hu⟩ : V) = v ∧ ∀ j, (appArcs f a j).1 ≠ u) ∨ Rj u v with hRR
  have hstep : ∀ x y, ((∃ hx : x ∈ S, (σ ⟨x, hx⟩ : V) = y) ∧ ∀ j, (f j).1 ≠ x) →
      (x :: (ext x ++ [y])).IsChain RR := by
    rintro x y ⟨⟨hx, hxy⟩, hnt⟩
    by_cases h : ∃ i, (a i).src = x
    · obtain ⟨i, rfl⟩ := h
      rw [hext_src]
      have : y = (a i).tgt := hxy.symm.trans (hMa i hx)
      subst this
      exact (hlink i).mono fun u v h => Or.inr h
    · rw [hext_nil x (fun i hi => h ⟨i, hi⟩), List.nil_append]
      refine List.IsChain.cons_cons (Or.inl ⟨hx, hxy, fun j => ?_⟩) (List.IsChain.singleton _)
      induction j using Fin.addCases with
      | left j' => rw [appArcs_left]; exact hnt j'
      | right i => rw [appArcs_right]; exact fun hi => h ⟨i, hi⟩
  have hlastnil : ∀ j, ext (f (finRotate (k + 1) j)).1 = [] := fun j =>
    hext_nil _ (fun i hi => hfa _ i hi.symm)
  set F := (List.ofFn Q0).flatten with hF
  have hFnd : F.Nodup := hperm.nodup_iff.mpr hT
  have hFS : ∀ u, u ∈ F ↔ u ∈ S := fun u => hperm.mem_iff.trans (hTS u)
  have hflat : (List.ofFn fun j => (Q0 j).flatMap fun u => u :: ext u).flatten =
      F.flatMap fun u => u :: ext u := by
    rw [hF, ← flatten_map_flatMap, List.map_ofFn]
    rfl
  refine ⟨fun j => (Q0 j).flatMap fun u => u :: ext u, ⟨fun j => ⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · refine isChain_flatMap_ext ext (hQ0 j).1 hstep (fun x hx => ?_)
    rw [(hQ0 j).2.2, Option.mem_some_iff] at hx
    rw [← hx]
    exact hlastnil j
  · rw [head?_flatMap_ext]
    exact (hQ0 j).2.1
  · exact getLast?_flatMap_ext ext (hQ0 j).2.2 (hlastnil j)
  · rw [hflat, List.nodup_flatMap]
    refine ⟨fun x hx => ?_, hFnd.imp_of_mem fun {x y} hx hy hxy => ?_⟩
    · have hxS := (hFS x).mp hx
      refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
      · obtain ⟨i, -, hi⟩ := hext_mem x x h
        exact hout i x hi hxS
      · by_cases h : ∃ i, (a i).src = x
        · obtain ⟨i, rfl⟩ := h
          rw [hext_src]
          exact hinnd i
        · rw [hext_nil x (fun i hi => h ⟨i, hi⟩)]
          exact List.nodup_nil
    · intro v hv1 hv2
      have hxS := (hFS x).mp hx
      have hyS := (hFS y).mp hy
      rcases List.mem_cons.mp hv1 with h1 | h1 <;> rcases List.mem_cons.mp hv2 with h2 | h2
      · exact hxy (h1.symm.trans h2)
      · obtain ⟨i, -, hi⟩ := hext_mem y v h2
        exact hout i v hi (h1 ▸ hxS)
      · obtain ⟨i, -, hi⟩ := hext_mem x v h1
        exact hout i v hi (h2 ▸ hyS)
      · obtain ⟨i, hi1, hi2⟩ := hext_mem x v h1
        obtain ⟨i', hi1', hi2'⟩ := hext_mem y v h2
        exact hindisj i i' (fun e => hxy (by rw [← hi1, ← hi1', e])) hi2 hi2'
  · intro v
    rw [hflat, List.mem_flatMap]
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      List.mem_toFinset]
    constructor
    · rintro ⟨u, hu, hv⟩
      rcases List.mem_cons.mp hv with h | h
      · exact Or.inl (h ▸ (hFS u).mp hu)
      · obtain ⟨i, -, hi⟩ := hext_mem u v h
        exact Or.inr ⟨i, hi⟩
    · rintro (hv | ⟨i, hi⟩)
      · exact ⟨v, (hFS v).mpr hv, List.mem_cons_self⟩
      · refine ⟨(a i).src, (hFS _).mpr (haS i), ?_⟩
        rw [hext_src]
        exact List.mem_cons_of_mem _ hi

theorem ExcSys.inners_eq (J : ExcSys V) : J.inners =
    (List.ofFn fun j => (J.pa j).inner).flatten ++ (List.ofFn fun j => (J.pb j).inner).flatten ++
      (List.ofFn fun k => (J.aa k).inner).flatten ++
      (List.ofFn fun k => (J.bb k).inner).flatten := by
  simp only [ExcSys.inners, ExcSys.paths, List.map_append, List.map_ofFn, List.flatten_append]
  rfl

theorem mem_flatten_ofFn {n : ℕ} (F : Fin n → List V) (i : Fin n) {v : V} (h : v ∈ F i) :
    v ∈ (List.ofFn F).flatten :=
  List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, h⟩

/-- **Gluing** (Proposition 2.3.1(i) for any `ℓ ≥ 1`): directed Hamilton cycles `σA` on `A` and
`σB` on `B` containing the fictive arcs `J*_A` and `J*_B`, which visit the tails of the
`AB`-parts of `J*_{A,dir}` and `J*_{B,dir}` in their order (the lists `TA`, `TB` are cyclic
enumerations of `σA`, `σB` in which these tails form sublists), give a Hamilton cycle on
`A ∪ B ∪ A₀ ∪ B₀` whose edges are real edges of `σA`, of `σB`, or edges of `J`. -/
theorem exists_ham_of_side_cycles_ell [DecidableEq V] {A A₀ B B₀ : Finset V}
    (hAB : Disjoint A B) (hA : Disjoint A (A₀ ∪ B₀)) (hB : Disjoint B (A₀ ∪ B₀))
    (J : ExcSys V) (hJ : IsExcCover A A₀ B B₀ J) (hℓ : 0 < J.ℓ) {Rj : V → V → Prop}
    (hRj : ∀ a b, Rj a b → Rj b a) (hlink : ∀ p ∈ J.paths, Link Rj p.src p.inner p.tgt)
    (σA : Equiv.Perm A) (hSA : ∀ j, (J.starA j).1 ∈ A ∧ (J.starA j).2 ∈ A)
    (hMA : ∀ j, (σA ⟨_, (hSA j).1⟩ : V) = (J.starA j).2)
    (hinjA : Function.Injective fun j => (J.starA j).1)
    (TA : List V) (hTA : TA.Nodup) (hTAm : ∀ v, v ∈ TA ↔ v ∈ A)
    (hTAc : CycChain (fun x y => ∃ hx : x ∈ A, (σA ⟨x, hx⟩ : V) = y) TA)
    (hTAo : (List.ofFn fun j => (J.pa j).src).Sublist TA)
    (σB : Equiv.Perm B) (hSB : ∀ j, (J.starB j).1 ∈ B ∧ (J.starB j).2 ∈ B)
    (hMB : ∀ j, (σB ⟨_, (hSB j).1⟩ : V) = (J.starB j).2)
    (hinjB : Function.Injective fun j => (J.starB j).1)
    (TB : List V) (hTB : TB.Nodup) (hTBm : ∀ v, v ∈ TB ↔ v ∈ B)
    (hTBc : CycChain (fun x y => ∃ hx : x ∈ B, (σB ⟨x, hx⟩ : V) = y) TB)
    (hTBo : (List.ofFn fun j => (J.pb j).tgt).Sublist TB) :
    ∃ T : List V, T.Nodup ∧ (∀ v, v ∈ T ↔ v ∈ A ∪ B ∪ (A₀ ∪ B₀)) ∧
      CycChain (fun u v =>
        (∃ hu : u ∈ A, (σA ⟨u, hu⟩ : V) = v ∧ ∀ j, (J.starA j).1 ≠ u) ∨
        (∃ hv : v ∈ A, (σA ⟨v, hv⟩ : V) = u ∧ ∀ j, (J.starA j).1 ≠ v) ∨
        (∃ hu : u ∈ B, (σB ⟨u, hu⟩ : V) = v ∧ ∀ j, (J.starB j).1 ≠ u) ∨
        (∃ hv : v ∈ B, (σB ⟨v, hv⟩ : V) = u ∧ ∀ j, (J.starB j).1 ≠ v) ∨ Rj u v) T := by
  obtain ⟨ℓ, pa, pb, na, aa, nb, bb⟩ := J
  simp only at hℓ
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  set J : ExcSys V := ⟨k + 1, pa, pb, na, aa, nb, bb⟩ with hJdef
  -- the interiors of the four kinds of paths
  have hin := J.inners_nodup hJ.nodup
  rw [ExcSys.inners_eq] at hin
  have d4 := List.disjoint_of_nodup_append hin
  have hin3 := hin.of_append_left
  have d3 := List.disjoint_of_nodup_append hin3
  have hnda := hin3.of_append_right
  have hndb := hin.of_append_right
  have hV0 : ∀ p ∈ J.paths, ∀ v ∈ p.inner, v ∈ A₀ ∪ B₀ := hJ.inner_mem
  set aaIn : Finset V := univ.biUnion fun i => (aa i).inner.toFinset with haaIn
  set bbIn : Finset V := univ.biUnion fun i => (bb i).inner.toFinset with hbbIn
  set pIn : Finset V := univ.biUnion fun j => (pa j).inner.toFinset ∪ (pb j).inner.toFinset
    with hpIn
  have maa : ∀ v, v ∈ aaIn ↔ ∃ i, v ∈ (aa i).inner := by simp [haaIn]
  have mbb : ∀ v, v ∈ bbIn ↔ ∃ i, v ∈ (bb i).inner := by simp [hbbIn]
  have mp : ∀ v, v ∈ pIn ↔ ∃ j, v ∈ (pa j).inner ∨ v ∈ (pb j).inner := by simp [hpIn]
  have hinA0 : ∀ v, v ∈ aaIn ∨ v ∈ bbIn ∨ v ∈ pIn → v ∈ A₀ ∪ B₀ := by
    rintro v (h | h | h)
    · obtain ⟨i, hi⟩ := (maa v).mp h
      exact hV0 _ (J.mem_paths_aa i) v hi
    · obtain ⟨i, hi⟩ := (mbb v).mp h
      exact hV0 _ (J.mem_paths_bb i) v hi
    · obtain ⟨j, hj | hj⟩ := (mp v).mp h
      · exact hV0 _ (J.mem_paths_pa j) v hj
      · exact hV0 _ (J.mem_paths_pb j) v hj
  have inP : ∀ v, v ∈ pIn → v ∈ (List.ofFn fun j => (J.pa j).inner).flatten ++
      (List.ofFn fun j => (J.pb j).inner).flatten := by
    intro v h
    obtain ⟨j, hj | hj⟩ := (mp v).mp h
    · exact List.mem_append_left _ (mem_flatten_ofFn (fun j => (J.pa j).inner) j hj)
    · exact List.mem_append_right _ (mem_flatten_ofFn (fun j => (J.pb j).inner) j hj)
  have inA : ∀ v, v ∈ aaIn → v ∈ (List.ofFn fun i => (J.aa i).inner).flatten := by
    intro v h
    obtain ⟨i, hi⟩ := (maa v).mp h
    exact mem_flatten_ofFn (fun i => (J.aa i).inner) i hi
  have inB : ∀ v, v ∈ bbIn → v ∈ (List.ofFn fun i => (J.bb i).inner).flatten := by
    intro v h
    obtain ⟨i, hi⟩ := (mbb v).mp h
    exact mem_flatten_ofFn (fun i => (J.bb i).inner) i hi
  -- the two side cycles, cut at the `AB`-arcs, with the `AA`- and `BB`-paths inserted
  obtain ⟨QA, hQA⟩ := exists_consistent_expand σA (fun j => ((pa j).src, (pb j).src)) aa
    (Rj := Rj) (fun i => hlink _ (J.mem_paths_aa i)) hSA hMA hinjA
    (fun i v hv hvA => disjoint_left.mp hA hvA (hV0 _ (J.mem_paths_aa i) v hv))
    hnda TA hTA hTAm hTAc hTAo
  obtain ⟨QB, hQB⟩ := exists_consistent_expand σB
    (fun j => ((pb j).tgt, (pa (finRotate (k + 1) j)).tgt)) bb
    (Rj := Rj) (fun i => hlink _ (J.mem_paths_bb i)) hSB hMB hinjB
    (fun i v hv hvB => disjoint_left.mp hB hvB (hV0 _ (J.mem_paths_bb i) v hv))
    hndb TB hTB hTBm hTBc hTBo
  -- the exceptional system without its `AA`- and `BB`-paths
  set J' : ExcSys V := ⟨k + 1, pa, pb, 0, Fin.elim0, 0, Fin.elim0⟩ with hJ'
  have hJ'paths : J'.paths = List.ofFn pa ++ List.ofFn pb := by
    show List.ofFn pa ++ List.ofFn pb ++ List.ofFn (Fin.elim0 : Fin 0 → JPath V) ++
      List.ofFn (Fin.elim0 : Fin 0 → JPath V) = _
    simp
  have hpaths : ∀ p ∈ J'.paths, p ∈ J.paths := by
    intro p hp
    rw [hJ'paths] at hp
    simp only [hJdef, ExcSys.paths, List.mem_append] at hp ⊢
    tauto
  have hJ'c : IsExcCover (A ∪ aaIn) pIn (B ∪ bbIn) ∅ J' := by
    refine ⟨?_, ?_, ?_, fun j => mem_union_left _ (hJ.pa_src j),
      fun j => mem_union_left _ (hJ.pa_tgt j), fun j => mem_union_left _ (hJ.pb_src j),
      fun j => mem_union_left _ (hJ.pb_tgt j), fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    · have hsub : J'.paths.Sublist J.paths := by
        rw [hJ'paths]
        simp only [hJdef, ExcSys.paths]
        exact (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
      exact hJ.nodup.sublist ((hsub.map _).flatten)
    · intro p hp v hv
      rw [hJ'paths, List.mem_append, List.mem_ofFn, List.mem_ofFn] at hp
      rw [Finset.union_empty, mp]
      rcases hp with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨j, Or.inl hv⟩
      · exact ⟨j, Or.inr hv⟩
    · intro v hv
      rw [Finset.union_empty, mp] at hv
      obtain ⟨j, hj | hj⟩ := hv
      · exact ⟨pa j, by rw [hJ'paths]; exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩),
          hj⟩
      · exact ⟨pb j, by rw [hJ'paths]; exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩),
          hj⟩
  have hAB' : Disjoint (A ∪ aaIn) (B ∪ bbIn) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases mem_union.mp hv1 with h1 | h1 <;> rcases mem_union.mp hv2 with h2 | h2
    · exact disjoint_left.mp hAB h1 h2
    · exact disjoint_left.mp hA h1 (hinA0 v (Or.inr (Or.inl h2)))
    · exact disjoint_left.mp hB h2 (hinA0 v (Or.inl h1))
    · exact d4 (List.mem_append_right _ (inA v h1)) (inB v h2)
  have hA' : Disjoint (A ∪ aaIn) (pIn ∪ ∅) := by
    rw [Finset.union_empty, Finset.disjoint_left]
    intro v hv1 hv2
    rcases mem_union.mp hv1 with h1 | h1
    · exact disjoint_left.mp hA h1 (hinA0 v (Or.inr (Or.inr hv2)))
    · exact d3 (inP v hv2) (inA v h1)
  have hB' : Disjoint (B ∪ bbIn) (pIn ∪ ∅) := by
    rw [Finset.union_empty, Finset.disjoint_left]
    intro v hv1 hv2
    rcases mem_union.mp hv1 with h1 | h1
    · exact disjoint_left.mp hB h1 (hinA0 v (Or.inr (Or.inr hv2)))
    · exact d4 (List.mem_append_left _ (inP v hv2)) (inB v h1)
  -- the relation of the glued cycle
  set RA : V → V → Prop := fun u v =>
    ∃ hu : u ∈ A, (σA ⟨u, hu⟩ : V) = v ∧ ∀ j, (J.starA j).1 ≠ u with hRA
  set RB : V → V → Prop := fun u v =>
    ∃ hu : u ∈ B, (σB ⟨u, hu⟩ : V) = v ∧ ∀ j, (J.starB j).1 ≠ u with hRB
  set R : V → V → Prop := fun u v => RA u v ∨ RA v u ∨ RB u v ∨ RB v u ∨ Rj u v with hR
  have hRs : ∀ a b, R a b → R b a := by
    intro a b h
    rcases h with h | h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hRj _ _ h))))
  have hstarA : J'.starA = fun j => ((pa j).src, (pb j).src) := by
    funext j
    exact Fin.append_left _ _ (Fin.castAdd 0 j)
  have hstarB : J'.starB = fun j => ((pb j).tgt, (pa (finRotate (k + 1) j)).tgt) := by
    funext j
    exact Fin.append_left _ _ (Fin.castAdd 0 j)
  have hQA' : IsConsistentCycle R (A ∪ aaIn) J'.starA QA := by
    rw [hstarA]
    exact hQA.mono fun u v h => h.elim (fun h => Or.inl h)
      (fun h => Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hQB' : IsConsistentCycle R (B ∪ bbIn) J'.starB QB := by
    rw [hstarB]
    exact hQB.mono fun u v h => h.elim (fun h => Or.inr (Or.inr (Or.inl h)))
      (fun h => Or.inr (Or.inr (Or.inr (Or.inr h))))
  obtain ⟨T, hT1, hT2, hT3⟩ := exists_hamiltonCycle_of_consistent hAB' hA' hB' hJ'c
    (Nat.succ_pos k) hRs hRj (fun p hp => hlink p (hpaths p hp)) hQA' hQB'
  refine ⟨T, hT1, fun v => (hT2 v).trans ?_, ?_⟩
  · simp only [mem_union, Finset.notMem_empty, or_false]
    constructor
    · rintro (((h | h) | (h | h)) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (mem_union.mp (hinA0 v (Or.inl h)))
      · exact Or.inl (Or.inr h)
      · exact Or.inr (mem_union.mp (hinA0 v (Or.inr (Or.inl h))))
      · exact Or.inr (mem_union.mp (hinA0 v (Or.inr (Or.inr h))))
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr (Or.inl h))
      · obtain ⟨p, hp, hvp⟩ := hJ.cover v (mem_union.mpr h)
        simp only [hJdef, ExcSys.paths, List.mem_append, List.mem_ofFn] at hp
        rcases hp with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
        · exact Or.inr ((mp v).mpr ⟨j, Or.inl hvp⟩)
        · exact Or.inr ((mp v).mpr ⟨j, Or.inr hvp⟩)
        · exact Or.inl (Or.inl (Or.inr ((maa v).mpr ⟨i, hvp⟩)))
        · exact Or.inl (Or.inr (Or.inr ((mbb v).mpr ⟨i, hvp⟩)))
  · unfold CycChain at hT3 ⊢
    exact hT3.imp fun u v h => h.elim id fun h => Or.inr (Or.inr (Or.inr (Or.inr h)))

end CKLOT
