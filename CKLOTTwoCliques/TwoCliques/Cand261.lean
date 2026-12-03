/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Cand261Paths

/-!
# The candidates of Lemma 2.6.1 (CKLOT, §2.6)

For a matching `m` of `G[A₀] + G[B₀]` (`IsMate`) and `o = none` or two `A'B'`-edges `ab`, `a'b'`
with `a', b' ∉ {a, b, m(a), m(b)}` (`OkPair`), the candidate `cand261 m A₀ B₀ o` (`M + ab + a'b'`,
resp. `M`):

* `cand261_isESC`: is an exceptional system candidate if `4 ≤ √ε₀ n` (`e(A', B') ≤ 2`, and `= 0`
  if `o = none`, `cand261_eCross`);
* `cand261_isChain`: its paths follow edges of `M` and the edges of `o` (`Rf261`);
* `cand261_matching_edge`, `cand261_cross_edge`: every edge of `M` and of `o` is an edge of one of
  its paths.
-/

@[expose] public section

namespace CKLOT

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {A A₀ B B₀ : Finset V} {m : V → V}
  {o : Option ((V × V) × (V × V))}

theorem cand261_paths (m : V → V) (A₀ B₀ : Finset V) (o : Option ((V × V) × (V × V))) :
    (cand261 m A₀ B₀ o).paths =
      (crossPaths m o).map Prod.fst ++ (crossPaths m o).map Prod.snd ++
        (repList m A₀ (specials m o)).map (repPath m) ++
        (repList m B₀ (specials m o)).map (repPath m) := by
  simp only [ExcCand.paths, cand261, List.ofFn_getElem_eq_map]

omit [Fintype V] in
theorem mem_crossPaths {x : List V × List V} (hx : x ∈ crossPaths m o) :
    ∃ a b a' b', o = some ((a, b), (a', b')) ∧ x = (crossPath m a b, crossPath m a' b') := by
  rcases o with _ | ⟨⟨a, b⟩, a', b'⟩
  · simp [crossPaths] at hx
  · simp only [crossPaths, List.mem_singleton] at hx
    exact ⟨a, b, a', b', rfl, hx⟩

/-- A property of all paths of the candidate. -/
theorem cand261_forall_paths {P : List V → Prop}
    (h1 : ∀ a b a' b', o = some ((a, b), (a', b')) → P (crossPath m a b) ∧ P (crossPath m a' b'))
    (h2 : ∀ w ∈ repList m A₀ (specials m o), P (repPath m w))
    (h3 : ∀ w ∈ repList m B₀ (specials m o), P (repPath m w)) :
    ∀ p ∈ (cand261 m A₀ B₀ o).paths, P p := by
  intro p hp
  rw [cand261_paths] at hp
  simp only [List.mem_append, List.mem_map] at hp
  rcases hp with ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
  · obtain ⟨a, b, a', b', ho, rfl⟩ := mem_crossPaths hx
    exact (h1 a b a' b' ho).1
  · obtain ⟨a, b, a', b', ho, rfl⟩ := mem_crossPaths hx
    exact (h1 a b a' b' ho).2
  · exact h2 w hw
  · exact h3 w hw

theorem cand261_pa (j : Fin (cand261 m A₀ B₀ o).ℓ) : ∃ a b a' b', o = some ((a, b), (a', b')) ∧
    (cand261 m A₀ B₀ o).pa j = crossPath m a b ∧ (cand261 m A₀ B₀ o).pb j = crossPath m a' b' := by
  obtain ⟨a, b, a', b', ho, hx⟩ := mem_crossPaths (List.getElem_mem (l := crossPaths m o) j.2)
  exact ⟨a, b, a', b', ho, congrArg Prod.fst hx, congrArg Prod.snd hx⟩

theorem cand261_aa (k : Fin (cand261 m A₀ B₀ o).na) : ∃ w ∈ repList m A₀ (specials m o),
    (cand261 m A₀ B₀ o).aa k = repPath m w :=
  ⟨_, List.getElem_mem (l := repList m A₀ (specials m o)) k.2, rfl⟩

theorem cand261_bb (k : Fin (cand261 m A₀ B₀ o).nb) : ∃ w ∈ repList m B₀ (specials m o),
    (cand261 m A₀ B₀ o).bb k = repPath m w :=
  ⟨_, List.getElem_mem (l := repList m B₀ (specials m o)) k.2, rfl⟩

theorem cand261_verts (m : V → V) (A₀ B₀ : Finset V) (o : Option ((V × V) × (V × V))) :
    (cand261 m A₀ B₀ o).verts = crossVerts m o ++
      ((repList m A₀ (specials m o) ++ repList m B₀ (specials m o)).map (repPath m)).flatten := by
  rw [ExcCand.verts, cand261_paths]
  rcases o with _ | ⟨⟨a, b⟩, a', b'⟩ <;> simp [crossPaths, crossVerts, List.flatten_append]

omit [Fintype V] in
theorem mem_crossVerts {x : V} : x ∈ crossVerts m o ↔ x ∈ specials m o := by
  rcases o with _ | ⟨⟨a, b⟩, a', b'⟩
  · simp [crossVerts, specials]
  · simp [crossVerts, specials, mem_crossPath]

section Props

variable (hP : IsParts A A₀ B B₀) (hm : IsMate A₀ B₀ m) (ho : OkPair A A₀ B B₀ m o)
include hP hm ho

omit [Fintype V] in
theorem crossVerts_nodup : (crossVerts m o).Nodup := by
  rcases o with _ | ⟨⟨a, b⟩, a', b'⟩
  · simp [crossVerts]
  · obtain ⟨ha, hb, ha', hb', ha'U, hb'U⟩ := ho a b a' b' rfl
    refine List.Nodup.append (crossPath_nodup hP hm ha hb) (crossPath_nodup hP hm ha' hb') ?_
    intro x hx1 hx2
    have h1 := mem_crossPath.mp hx1
    rcases mem_quad.mp (mem_crossPath.mp hx2) with rfl | rfl | rfl | rfl
    · exact ha'U h1
    · exact hb'U h1
    · exact ha'U (by simpa [hm.inv] using quad_closed hm.inv h1)
    · exact hb'U (by simpa [hm.inv] using quad_closed hm.inv h1)

theorem cand261_nodup : (cand261 m A₀ B₀ o).verts.Nodup := by
  rw [cand261_verts]
  set LA := repList m A₀ (specials m o)
  set LB := repList m B₀ (specials m o)
  have hL : ∀ w ∈ LA ++ LB, w ∉ specials m o ∧ IsRep m w := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact (mem_repList.mp hw).2
    · exact (mem_repList.mp hw).2
  have hLnd : (LA ++ LB).Nodup := by
    refine List.Nodup.append (nodup_toList _) (nodup_toList _) ?_
    intro x hx1 hx2
    exact Finset.disjoint_left.mp hP.hA₀B₀ (mem_repList.mp hx1).1 (mem_repList.mp hx2).1
  refine List.Nodup.append (crossVerts_nodup hP hm ho) ?_ ?_
  · refine List.nodup_flatten.mpr ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hl
      exact repPath_nodup w
    · rw [List.pairwise_map]
      exact hLnd.pairwise_of_forall_ne fun v hv w hw hvw =>
        repPath_disjoint hm.inv (hL v hv).2 (hL w hw).2 hvw
  · intro x hx1 hx2
    have hx := mem_crossVerts.mp hx1
    obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx2
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hl
    rcases mem_repPath.mp hxl with rfl | rfl
    · exact (hL x hw).1 hx
    · exact (hL w hw).1 (by simpa [hm.inv] using specials_closed hm.inv hx)

omit ho in
theorem cand261_cover : ∀ v ∈ A₀ ∪ B₀, v ∈ (cand261 m A₀ B₀ o).verts := by
  intro v hv
  rw [cand261_verts, List.mem_append]
  by_cases hU : v ∈ specials m o
  · exact Or.inl (mem_crossVerts.mpr hU)
  · right
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨w, hw, hvw, -⟩ := exists_rep hm.inv (fun x hx h => hm.mem_A₀ hP hx h)
        (fun x hx => specials_closed hm.inv hx) hv hU
      exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨w, List.mem_append_left _ hw, rfl⟩, hvw⟩
    · obtain ⟨w, hw, hvw, -⟩ := exists_rep hm.inv (fun x hx h => hm.mem_B₀ hP hx h)
        (fun x hx => specials_closed hm.inv hx) hv hU
      exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨w, List.mem_append_right _ hw, rfl⟩, hvw⟩

theorem cand261_eCross : (cand261 m A₀ B₀ o).eCross (A ∪ A₀) (B ∪ B₀) ≤ 2 ∧
    (o = none → (cand261 m A₀ B₀ o).eCross (A ∪ A₀) (B ∪ B₀) = 0) := by
  have hzA : (((repList m A₀ (specials m o)).map (repPath m)).map
      (crossings (A ∪ A₀) (B ∪ B₀))).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact crossings_eq_zero_of_forall hP.ST (Or.inl Finset.subset_union_right) _
      (repPath_sub (fun x hx h => hm.mem_A₀ hP hx h) (mem_repList.mp hw).1)
  have hzB : (((repList m B₀ (specials m o)).map (repPath m)).map
      (crossings (A ∪ A₀) (B ∪ B₀))).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact crossings_eq_zero_of_forall hP.ST (Or.inr Finset.subset_union_right) _
      (repPath_sub (fun x hx h => hm.mem_B₀ hP hx h) (mem_repList.mp hw).1)
  unfold ExcCand.eCross
  rw [cand261_paths]
  simp only [List.map_append, List.sum_append, hzA, hzB]
  rcases o with _ | ⟨⟨a, b⟩, a', b'⟩
  · simp [crossPaths]
  · obtain ⟨ha, hb, ha', hb', -, -⟩ := ho a b a' b' rfl
    have h1 := crossPath_crossings hP hm ha hb
    have h2 := crossPath_crossings hP hm ha' hb'
    refine ⟨?_, fun h => absurd h (by simp)⟩
    simp only [crossPaths, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- **The candidate of Lemma 2.6.1** is an exceptional system candidate. -/
theorem cand261_isESC {ε₀ : ℝ} {n : ℕ} (hsq : (4 : ℝ) ≤ √ε₀ * n) :
    IsESC A A₀ B B₀ ε₀ n (cand261 m A₀ B₀ o) := by
  have hA₀ : ∀ w ∈ repList m A₀ (specials m o), ∀ x ∈ repPath m w, x ∈ A₀ := fun w hw =>
    repPath_sub (fun x hx h => hm.mem_A₀ hP hx h) (mem_repList.mp hw).1
  have hB₀ : ∀ w ∈ repList m B₀ (specials m o), ∀ x ∈ repPath m w, x ∈ B₀ := fun w hw =>
    repPath_sub (fun x hx h => hm.mem_B₀ hP hx h) (mem_repList.mp hw).1
  have hinner : ∀ w : V, ∀ v ∈ (repPath m w).tail.dropLast, False := by
    intro w v hv
    unfold repPath at hv
    split_ifs at hv <;> simp at hv
  have hA₀n : ∀ x ∈ A₀, x ∉ A ∧ x ∉ B := fun x hx =>
    ⟨fun h => Finset.disjoint_left.mp hP.hAA₀ h hx, fun h => Finset.disjoint_left.mp hP.hA₀B hx h⟩
  have hB₀n : ∀ x ∈ B₀, x ∉ A ∧ x ∉ B := fun x hx =>
    ⟨fun h => Finset.disjoint_left.mp hP.hAB₀ h hx, fun h => Finset.disjoint_left.mp hP.hBB₀ h hx⟩
  refine ⟨cand261_nodup hP hm ho, ?_, ?_, cand261_cover hP hm, ?_, ?_, ?_,
    fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun k => ?_, fun k => ?_, fun k => ?_,
    fun k => ?_, ?_⟩
  · refine cand261_forall_paths (fun a b a' b' h => ?_) (fun w _ => ?_) (fun w _ => ?_)
    · exact ⟨List.ne_nil_of_mem (List.mem_append_right _ List.mem_cons_self),
        List.ne_nil_of_mem (List.mem_append_right _ List.mem_cons_self)⟩
    · exact List.ne_nil_of_mem (mem_repPath.mpr (Or.inl rfl))
    · exact List.ne_nil_of_mem (mem_repPath.mpr (Or.inl rfl))
  · refine cand261_forall_paths (fun a b a' b' h => ?_) (fun w hw => ?_) (fun w hw => ?_)
    · obtain ⟨ha, hb, ha', hb', -, -⟩ := ho a b a' b' h
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · rcases crossPath_sub hP hm ha hb v hv with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ h
      · rcases crossPath_sub hP hm ha' hb' v hv with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ h
    · exact fun v hv => Finset.mem_union_left _ (Finset.mem_union_right _ (hA₀ w hw v hv))
    · exact fun v hv => Finset.mem_union_right _ (Finset.mem_union_right _ (hB₀ w hw v hv))
  · refine cand261_forall_paths (P := fun p => ∀ v ∈ p.tail.dropLast, v ∈ A₀ ∪ B₀)
      (fun a b a' b' h => ?_) (fun w _ v hv => (hinner w v hv).elim)
      (fun w _ v hv => (hinner w v hv).elim)
    obtain ⟨ha, hb, ha', hb', -, -⟩ := ho a b a' b' h
    exact ⟨crossPath_inner hP hm ha hb, crossPath_inner hP hm ha' hb'⟩
  · refine cand261_forall_paths (P := fun p => ∀ v, p = [v] → v ∈ A₀ ∪ B₀)
      (fun a b a' b' h => ⟨fun v hv => absurd hv (crossPath_ne_singleton a b v),
        fun v hv => absurd hv (crossPath_ne_singleton a' b' v)⟩)
      (fun w hw v hv => Finset.mem_union_left _ (hA₀ w hw v (by rw [hv]; simp)))
      (fun w hw v hv => Finset.mem_union_right _ (hB₀ w hw v (by rw [hv]; simp)))
  · refine cand261_forall_paths (fun a b a' b' h => ?_) (fun w hw => ?_) (fun w hw => ?_)
    · obtain ⟨ha, hb, ha', hb', -, -⟩ := ho a b a' b' h
      exact ⟨crossPath_noInside hP hm ha hb, crossPath_noInside hP hm ha' hb'⟩
    · refine repPath_isChain fun h => ?_
      have h1 := hA₀n _ (hA₀ w hw w (mem_repPath.mpr (Or.inl rfl)))
      exact ⟨fun h' => h1.1 h'.1, fun h' => h1.2 h'.1⟩
    · refine repPath_isChain fun h => ?_
      have h1 := hB₀n _ (hB₀ w hw w (mem_repPath.mpr (Or.inl rfl)))
      exact ⟨fun h' => h1.1 h'.1, fun h' => h1.2 h'.1⟩
  · obtain ⟨a, b, a', b', h, hpa, -⟩ := cand261_pa j
    rw [hpa]; exact crossPath_head hP hm (ho a b a' b' h).1
  · obtain ⟨a, b, a', b', h, hpa, -⟩ := cand261_pa j
    rw [hpa]; exact crossPath_last hP hm (ho a b a' b' h).2.1
  · obtain ⟨a, b, a', b', h, -, hpb⟩ := cand261_pa j
    rw [hpb]; exact crossPath_head hP hm (ho a b a' b' h).2.2.1
  · obtain ⟨a, b, a', b', h, -, hpb⟩ := cand261_pa j
    rw [hpb]; exact crossPath_last hP hm (ho a b a' b' h).2.2.2.1
  · obtain ⟨w, hw, hk⟩ := cand261_aa k
    rw [hk]
    exact fun v hv => Finset.mem_union_right _ (hA₀ w hw v (List.mem_of_mem_head? hv))
  · obtain ⟨w, hw, hk⟩ := cand261_aa k
    rw [hk]
    exact fun v hv => Finset.mem_union_right _ (hA₀ w hw v (List.mem_of_mem_getLast? hv))
  · obtain ⟨w, hw, hk⟩ := cand261_bb k
    rw [hk]
    exact fun v hv => Finset.mem_union_right _ (hB₀ w hw v (List.mem_of_mem_head? hv))
  · obtain ⟨w, hw, hk⟩ := cand261_bb k
    rw [hk]
    exact fun v hv => Finset.mem_union_right _ (hB₀ w hw v (List.mem_of_mem_getLast? hv))
  · have h := (cand261_eCross hP hm ho).1
    have h' : ((cand261 m A₀ B₀ o).eCross (A ∪ A₀) (B ∪ B₀) : ℝ) ≤ 2 := by exact_mod_cast h
    linarith

omit hP in
theorem cand261_isChain : ∀ p ∈ (cand261 m A₀ B₀ o).paths, p.IsChain (Rf261 m o) := by
  refine cand261_forall_paths (fun a b a' b' h => ?_) (fun w _ => ?_) (fun w _ => ?_)
  · subst h
    refine ⟨crossPath_isChain (fun h => Or.inl ⟨h, hm.inv a⟩) (Or.inr (by simp [crossPair]))
        (fun h => Or.inl ⟨Ne.symm h, rfl⟩),
      crossPath_isChain (fun h => Or.inl ⟨h, hm.inv a'⟩) (Or.inr (by simp [crossPair]))
        (fun h => Or.inl ⟨Ne.symm h, rfl⟩)⟩
  · exact repPath_isChain fun h => Or.inl ⟨Ne.symm h, rfl⟩
  · exact repPath_isChain fun h => Or.inl ⟨Ne.symm h, rfl⟩

omit hP hm in
theorem cand261_cross_edge : ∀ e ∈ crossPair o, ∃ p ∈ (cand261 m A₀ B₀ o).paths,
    e ∈ pathEdges p := by
  intro e he
  rcases o with _ | ⟨⟨a, b⟩, a', b'⟩
  · simp [crossPair] at he
  · rw [cand261_paths]
    simp only [crossPair, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨crossPath m a b, by simp [crossPaths], crossPath_edge_ab⟩
    · exact ⟨crossPath m a' b', by simp [crossPaths], crossPath_edge_ab⟩

theorem cand261_matching_edge : ∀ v, m v ≠ v → ∃ p ∈ (cand261 m A₀ B₀ o).paths,
    s(v, m v) ∈ pathEdges p := by
  intro v hv
  by_cases hU : v ∈ specials m o
  · rcases o with _ | ⟨⟨a, b⟩, a', b'⟩
    · simp [specials] at hU
    · rw [cand261_paths]
      simp only [specials, Finset.mem_union] at hU
      rcases hU with hU | hU
      · exact ⟨crossPath m a b, by simp [crossPaths], quad_edge hm.inv hU hv⟩
      · exact ⟨crossPath m a' b', by simp [crossPaths], quad_edge hm.inv hU hv⟩
  · rw [cand261_paths]
    rcases hm.side v hv with ⟨hvA, -⟩ | ⟨hvB, -⟩
    · obtain ⟨w, hw, -, he⟩ := exists_rep hm.inv (fun x hx h => hm.mem_A₀ hP hx h)
        (fun x hx => specials_closed hm.inv hx) hvA hU
      exact ⟨repPath m w, List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨w, hw, rfl⟩)), he hv⟩
    · obtain ⟨w, hw, -, he⟩ := exists_rep hm.inv (fun x hx h => hm.mem_B₀ hP hx h)
        (fun x hx => specials_closed hm.inv hx) hvB hU
      exact ⟨repPath m w, List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩), he hv⟩

end Props

omit [Fintype V] in
/-- The edges `f_s, f'_s` join `A'` to `B'`. -/
theorem mem_crossPair (ho : OkPair A A₀ B B₀ m o) {e : Sym2 V} (he : e ∈ crossPair o) :
    ∃ a b, e = s(a, b) ∧ a ∈ A ∪ A₀ ∧ b ∈ B ∪ B₀ := by
  rcases o with _ | ⟨⟨a, b⟩, a', b'⟩
  · simp [crossPair] at he
  · obtain ⟨ha, hb, ha', hb', -, -⟩ := ho a b a' b' rfl
    simp only [crossPair, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨a, b, rfl, ha, hb⟩
    · exact ⟨a', b', rfl, ha', hb'⟩

end CKLOT
