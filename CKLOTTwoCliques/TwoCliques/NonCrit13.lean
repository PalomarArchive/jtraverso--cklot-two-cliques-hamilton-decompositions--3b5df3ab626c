/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.NonCrit12

/-!
# Auxiliary facts for the assembly of Lemma 2.7.3 (CKLOT, §3.2.5)

* `isChain_of_pathEdges`: a list follows every relation containing its edges;
* `eq_of_mem_flatten_nodup`: in a family of lists without repeated elements two lists sharing an
  element are equal;
* `IsExcCover.card_nbrs_eq_two`: an exceptional cover uses exactly two edges at every
  `v ∈ V₀`;
* `card_own_add_edgeDeg`: if moreover the edges of `J` at `v` going to the other side are exactly
  the pairs of `E` at `v`, then `v` has `2 - d_E(v)` neighbours on its own side;
* `IsESC.card_clusters_le`: a candidate has at most `4|V₀| + √ε₀ n` cluster vertices;
* `exists_perm_of_parts`: an ordering of `range L` listing three given parts one after the other.
-/

@[expose] public section

namespace CKLOT

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem isChain_of_pathEdges {R : V → V → Prop} :
    ∀ {l : List V}, (∀ a b, s(a, b) ∈ pathEdges l → R a b) → l.IsChain R
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: r, h => by
    rw [List.isChain_cons_cons]
    refine ⟨h a b (by simp [pathEdges]), isChain_of_pathEdges fun x y hxy => h x y ?_⟩
    exact List.mem_cons_of_mem _ hxy

theorem eq_of_mem_flatten_nodup {α : Type*} {L : List (List α)} (hnd : L.flatten.Nodup)
    {l l' : List α} (hl : l ∈ L) (hl' : l' ∈ L) {w : α} (hw : w ∈ l) (hw' : w ∈ l') :
    l = l' := by
  by_contra hne
  rw [List.nodup_flatten] at hnd
  letI : Std.Symm (List.Disjoint (α := α)) := ⟨fun _ _ h => h.symm⟩
  exact hnd.2.forall hl hl' hne hw hw'

theorem IsExcCover.src_tgt {A A₀ B B₀ : Finset V} {J : ExcSys V}
    (hJ : IsExcCover A A₀ B B₀ J) : ∀ q ∈ J.paths, q.src ∈ A ∪ B ∧ q.tgt ∈ A ∪ B := by
  intro q hq
  simp only [ExcSys.paths, List.mem_append, List.mem_ofFn] at hq
  rcases hq with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
  · exact ⟨mem_union_left _ (hJ.pa_src j), mem_union_right _ (hJ.pa_tgt j)⟩
  · exact ⟨mem_union_left _ (hJ.pb_src j), mem_union_right _ (hJ.pb_tgt j)⟩
  · exact ⟨mem_union_left _ (hJ.aa_src k), mem_union_left _ (hJ.aa_tgt k)⟩
  · exact ⟨mem_union_right _ (hJ.bb_src k), mem_union_right _ (hJ.bb_tgt k)⟩

/-- **An exceptional cover uses exactly two edges at every exceptional vertex.** -/
theorem IsExcCover.card_nbrs_eq_two {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀)
    {J : ExcSys V} (hJ : IsExcCover A A₀ B B₀ J) {v : V} (hv : v ∈ A₀ ∪ B₀) :
    #(univ.filter fun w => s(v, w) ∈ J.edges) = 2 := by
  classical
  obtain ⟨q, hq, hvq⟩ := hJ.cover v hv
  have hnd := hJ.nodup
  unfold ExcSys.verts at hnd
  have hql : q.toList ∈ J.paths.map JPath.toList := List.mem_map.mpr ⟨q, hq, rfl⟩
  have hndq : q.toList.Nodup := (List.nodup_flatten.mp hnd).1 _ hql
  have hvql : v ∈ q.toList := by
    simp only [JPath.toList, List.mem_cons, List.mem_append, List.mem_singleton]
    exact Or.inr (Or.inl hvq)
  have key := card_nbrs_add_ends v q.toList hndq hvql
  have hst := hJ.src_tgt q hq
  have hnot : ∀ x ∈ A ∪ B, x ≠ v := fun x hx h => by
    subst h
    rcases mem_union.mp hx with h | h
    · exact (hP.V₀_not_cluster hv).1 h
    · exact (hP.V₀_not_cluster hv).2 h
  have hh : ¬ q.toList.head? = some v := by
    simp only [JPath.toList, List.head?_cons, Option.some.injEq]
    exact hnot _ hst.1
  have hl : ¬ q.toList.getLast? = some v := by
    intro h
    have e : q.toList = (q.src :: q.inner) ++ [q.tgt] := rfl
    rw [e, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
      Option.some.injEq] at h
    exact hnot _ hst.2 h
  rw [if_neg hh, if_neg hl] at key
  have heq : univ.filter (fun w => s(v, w) ∈ J.edges) =
      univ.filter fun w => s(v, w) ∈ pathEdges q.toList := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro he
      obtain ⟨q', hq', he'⟩ := ExcSys.mem_edges.mp he
      have hvq' := mem_of_mem_pathEdges he' v (Sym2.mem_mk_left v w)
      have := eq_of_mem_flatten_nodup hnd (List.mem_map.mpr ⟨q', hq', rfl⟩) hql hvq' hvql
      rwa [← this]
    · intro he
      exact ExcSys.mem_edges.mpr ⟨q, hq, he⟩
  rw [heq]
  omega

/-- **Own neighbours.** Let `v ∈ V₀` lie on the side `X ∪ X₀` (`X` a cluster side) of an
exceptional cover `J` whose edges at `v` go to `X` or to the other side `Y`, those to `Y` being
exactly the pairs of `E` at `v`. Then `v` has `2 - d_E(v)` neighbours in `X`. -/
theorem card_own_add_edgeDeg {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀) {J : ExcSys V}
    (hJ : IsExcCover A A₀ B B₀ J) {E : Finset (V × V)}
    (hE : ∀ p ∈ E, p.1 ∈ A ∪ A₀ ∧ p.2 ∈ B ∪ B₀) {v : V} (hv : v ∈ A₀ ∪ B₀) {X Y : Finset V}
    (hXY : Disjoint X Y)
    (hY : ∀ p ∈ E, (p.1 = v ∨ p.2 = v) → otherEnd' v p ∈ Y)
    (hEJ : ∀ p ∈ E, s(p.1, p.2) ∈ J.edges)
    (hside : ∀ w, s(v, w) ∈ J.edges → w ∈ X ∨ w ∈ Y)
    (hJE : ∀ w ∈ Y, s(v, w) ∈ J.edges → ∃ p ∈ E, s(v, w) = s(p.1, p.2)) :
    #(X.filter fun w => s(v, w) ∈ J.edges) + edgeDeg E v = 2 := by
  classical
  have hST := hP.ST
  have h2 := hJ.card_nbrs_eq_two hP hv
  have hsplit : univ.filter (fun w => s(v, w) ∈ J.edges) =
      X.filter (fun w => s(v, w) ∈ J.edges) ∪ Y.filter (fun w => s(v, w) ∈ J.edges) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro h
      rcases hside w h with h' | h'
      · exact Or.inl ⟨h', h⟩
      · exact Or.inr ⟨h', h⟩
    · rintro (h | h) <;> exact h.2
  have hdisj : Disjoint (X.filter fun w => s(v, w) ∈ J.edges)
      (Y.filter fun w => s(v, w) ∈ J.edges) :=
    disjoint_filter_filter hXY
  rw [hsplit, card_union_of_disjoint hdisj] at h2
  have hdeg : edgeDeg E v = #(Y.filter fun w => s(v, w) ∈ J.edges) := by
    apply le_antisymm
    · refine edgeDeg_le_card_nbrs hST hE (fun v => Y.filter fun w => s(v, w) ∈ J.edges) v ?_
      intro p hp hpv
      refine mem_filter.mpr ⟨hY p hp hpv, ?_⟩
      unfold otherEnd'
      split_ifs with h
      · rw [← h]; exact hEJ p hp
      · rw [← hpv.resolve_left h, Sym2.eq_swap]; exact hEJ p hp
    · unfold edgeDeg
      calc #(Y.filter fun w => s(v, w) ∈ J.edges)
          ≤ #((E.filter fun p => p.1 = v ∨ p.2 = v).image (otherEnd' v)) := by
            refine card_le_card fun w hw => ?_
            obtain ⟨hwY, hwJ⟩ := mem_filter.mp hw
            obtain ⟨p, hp, he⟩ := hJE w hwY hwJ
            refine mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, ?_⟩, ?_⟩
            · rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨h2, -⟩
              · exact Or.inl h1.symm
              · exact Or.inr h2.symm
            · unfold otherEnd'
              rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [if_pos h1.symm, h2]
              · by_cases h : p.1 = v
                · have h12 : p.1 = p.2 := h.trans h1
                  exact absurd (h12 ▸ (hE p hp).1 : p.2 ∈ A ∪ A₀)
                    (disjoint_left.mp hST.symm (hE p hp).2)
                · rw [if_neg h, h2]
        _ ≤ _ := card_image_le
  omega

/-- A candidate has at most `4|V₀| + √ε₀ n` cluster vertices. -/
theorem IsESC.card_clusters_le {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀) {ε₀ : ℝ}
    {n : ℕ} {F : ExcCand V} (hF : IsESC A A₀ B B₀ ε₀ n F) :
    (#(F.verts.toFinset.filter (· ∈ A ∪ B)) : ℝ) ≤ 4 * #(A₀ ∪ B₀) + √ε₀ * n := by
  classical
  set V₀ := A₀ ∪ B₀
  set S := A ∪ A₀
  set T := B ∪ B₀
  have hne := hF.ne_nil
  have hsub : ∀ p ∈ F.paths, ∀ v ∈ p, v ∈ S ∨ v ∈ T := by
    intro p hp v hv
    have := hF.sub p hp v hv
    simp only [S, T, mem_union] at this ⊢
    tauto
  have hcA : (F.verts.toFinset.filter (· ∈ A)).card ≤ 2 * V₀.card + F.eCross S T := by
    refine card_filter_flatten_le F.paths hF.nodup (disjoint_union_right.mpr ⟨hP.hAA₀, hP.hAB₀⟩)
      fun p hp => ⟨hne p hp, hF.inner_mem p hp, hF.single p hp,
        (hF.no_inside p hp).imp fun u v h => h.1, ?_⟩
    intro u _ v hv hu hvA hv0
    left
    refine ⟨mem_union_left _ hu, ?_⟩
    have := hF.sub p hp v hv
    simp only [V₀, T, mem_union] at this hv0 ⊢
    tauto
  have hcB : (F.verts.toFinset.filter (· ∈ B)).card ≤ 2 * V₀.card + F.eCross S T := by
    refine card_filter_flatten_le F.paths hF.nodup
      (disjoint_union_right.mpr ⟨hP.hA₀B.symm, hP.hBB₀⟩)
      fun p hp => ⟨hne p hp, hF.inner_mem p hp, hF.single p hp,
        (hF.no_inside p hp).imp fun u v h => h.2, ?_⟩
    intro u _ v hv hu hvB hv0
    right
    refine ⟨mem_union_left _ hu, ?_⟩
    have := hF.sub p hp v hv
    simp only [V₀, S, mem_union] at this hv0 ⊢
    tauto
  have hun : F.verts.toFinset.filter (· ∈ A ∪ B) ⊆
      F.verts.toFinset.filter (· ∈ A) ∪ F.verts.toFinset.filter (· ∈ B) := by
    intro x hx
    simp only [mem_filter, mem_union] at hx ⊢
    tauto
  have h1 := (card_le_card hun).trans (card_union_le _ _)
  have hcr : (F.eCross S T : ℝ) ≤ √ε₀ * n / 2 := hF.cross
  have : (#(F.verts.toFinset.filter (· ∈ A ∪ B)) : ℝ) ≤ 4 * V₀.card + 2 * F.eCross S T := by
    exact_mod_cast (by omega : #(F.verts.toFinset.filter (· ∈ A ∪ B)) ≤
      4 * V₀.card + 2 * F.eCross S T)
  linarith

/-- An ordering `π` of `range L` listing first the elements of `X₁`, then those of `X₂`, then
those of `X₃`. -/
theorem exists_perm_of_parts {L : ℕ} (X₁ X₂ X₃ : Finset ℕ) (h12 : Disjoint X₁ X₂)
    (h13 : Disjoint X₁ X₃) (h23 : Disjoint X₂ X₃) (hun : X₁ ∪ X₂ ∪ X₃ = range L) :
    ∃ π : ℕ → ℕ, (∀ j < #X₁, π j ∈ X₁) ∧ (∀ j, #X₁ ≤ j → j < #X₁ + #X₂ → π j ∈ X₂) ∧
      (∀ j, #X₁ + #X₂ ≤ j → j < L → π j ∈ X₃) ∧
      (∀ j < L, ∀ j' < L, π j = π j' → j = j') ∧ (∀ s < L, ∃ j < L, π j = s) ∧
      (∀ j < L, π j < L) := by
  set l := X₁.toList ++ X₂.toList ++ X₃.toList with hl
  have hcard : #X₁ + #X₂ + #X₃ = L := by
    rw [← card_union_of_disjoint h12, ← card_union_of_disjoint
      (disjoint_union_left.mpr ⟨h13, h23⟩), hun, card_range]
  have hlen : l.length = L := by
    simp only [hl, List.length_append, length_toList]; omega
  have hnd : l.Nodup := by
    rw [hl, List.nodup_append, List.nodup_append]
    refine ⟨⟨nodup_toList _, nodup_toList _, fun a ha b hb hab => ?_⟩, nodup_toList _,
      fun a ha b hb hab => ?_⟩
    · subst hab
      exact disjoint_left.mp h12 (mem_toList.mp ha) (mem_toList.mp hb)
    · subst hab
      rcases List.mem_append.mp ha with ha | ha
      · exact disjoint_left.mp h13 (mem_toList.mp ha) (mem_toList.mp hb)
      · exact disjoint_left.mp h23 (mem_toList.mp ha) (mem_toList.mp hb)
  have hmem : ∀ s, s ∈ l ↔ s < L := by
    intro s
    rw [← mem_range, ← hun]
    simp [hl, or_assoc]
  refine ⟨fun j => l.getD j 0, fun j hj => ?_, fun j hj1 hj2 => ?_, fun j hj1 hj2 => ?_,
    fun j hj j' hj' h => ?_, fun s hs => ?_, fun j hj => ?_⟩
  · have h1 : j < X₁.toList.length := by rw [length_toList]; exact hj
    simp only [hl, List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1, Option.getD_some]
    exact mem_toList.mp (List.getElem_mem _)
  · have h1 : X₁.toList.length ≤ j := by rw [length_toList]; exact hj1
    have h2 : j - X₁.toList.length < X₂.toList.length := by
      rw [length_toList, length_toList]; omega
    simp only [hl, List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_right h1, List.getElem?_append_left h2,
      List.getElem?_eq_getElem h2, Option.getD_some]
    exact mem_toList.mp (List.getElem_mem _)
  · have h1 : X₁.toList.length + X₂.toList.length ≤ j := by
      rw [length_toList, length_toList]; exact hj1
    have h1' : (X₁.toList ++ X₂.toList).length ≤ j := by rw [List.length_append]; exact h1
    have h2 : j - (X₁.toList ++ X₂.toList).length < X₃.toList.length := by
      rw [List.length_append, length_toList, length_toList, length_toList]; omega
    simp only [hl, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right h1', List.getElem?_eq_getElem h2, Option.getD_some]
    exact mem_toList.mp (List.getElem_mem _)
  · have a : j < l.length := by rw [hlen]; exact hj
    have b : j' < l.length := by rw [hlen]; exact hj'
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a,
      List.getElem?_eq_getElem b, Option.getD_some] at h
    exact (List.Nodup.getElem_inj_iff hnd).mp h
  · obtain ⟨j, hj, hjs⟩ := List.mem_iff_getElem.mp ((hmem s).mpr hs)
    refine ⟨j, hlen ▸ hj, ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact hjs
  · have a : j < l.length := by rw [hlen]; exact hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a, Option.getD_some]
    exact (hmem _).mp (List.getElem_mem _)

end CKLOT
