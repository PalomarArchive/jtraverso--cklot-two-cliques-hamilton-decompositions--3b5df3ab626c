/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.FewCross3

/-!
# The exceptional systems of §3.4 (CKLOT, proof of Lemma 2.7.5)

The `s`-th system consists of a matching `{M s false, M s true}` of two `A'B'`-edges if `s ∈ E`
(a Hamilton exceptional system with `ℓ = 1`) or of nothing (a matching exceptional system), and
of the picks `g v s c` (`IsFCAsg`) at the exceptional vertices. It is the extension (`extend`) of
the candidate `fcCand`: the matching edges as two-vertex paths and the exceptional vertices off
the matching as single-vertex paths.

* `extend_verts_nodup'`, `fc_isChain_extList'`: versions of `extend_verts_nodup`, `isChain_extList`
  needing hypotheses only for the picks that are actually used;
* `fcSys_isExcCover`, `fcSys_isHES`, `fcSys_isMES`, `fcSys_link`: the systems are exceptional
  systems in `Gs`;
* `fcSys_edges`, `fcSys_mem_edges_M`, `fcSys_mem_edges_g`: their edges are exactly the matching
  edges and the used pick edges; `fcSys_edges_disjoint`: they are edge-disjoint;
* `fcSys_verts`: their vertices are exceptional vertices, matching vertices or used picks.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

section ListLemmas

variable {α : Type*}

theorem fc_mem_pathEdges_of_infix : ∀ {l : List α} {x y : α}, [x, y] <:+: l → s(x, y) ∈ pathEdges l
  | [], _, _, h => absurd h.length_le (by simp)
  | [_], _, _, h => absurd h.length_le (by simp)
  | a :: b :: t, x, y, h => by
    rcases List.infix_cons_iff.mp h with h | h
    · rw [List.cons_prefix_cons, List.cons_prefix_cons] at h
      obtain ⟨rfl, rfl, -⟩ := h
      simp [pathEdges]
    · simp only [pathEdges]
      exact List.mem_cons_of_mem _ (fc_mem_pathEdges_of_infix h)

variable [DecidableEq α] {V₀ : Finset α} {g : α → Bool → α}

theorem fc_mem_extList' {u : α} {m : List α} (hs : m = [] → u ∈ V₀) {x : α}
    (hx : x ∈ extList V₀ g (u :: m)) :
    x ∈ u :: m ∨ (u ∈ V₀ ∧ x = g u false) ∨
      ((u :: m).getLast (List.cons_ne_nil _ _) ∈ V₀ ∧
        x = g ((u :: m).getLast (List.cons_ne_nil _ _)) true) := by
  simp only [extList] at hx
  rw [extPath_toList hs] at hx
  simp only [List.mem_append, endPre, endPost] at hx
  rcases hx with (hx | hx) | hx
  · split_ifs at hx with hu
    · simp only [List.mem_singleton] at hx
      exact Or.inr (Or.inl ⟨hu, hx⟩)
    · simp at hx
  · exact Or.inl hx
  · split_ifs at hx with hz
    · simp only [List.mem_singleton] at hx
      exact Or.inr (Or.inr ⟨hz, hx⟩)
    · simp at hx

theorem fc_nodup_extList' {u : α} {m : List α} (hs : m = [] → u ∈ V₀) (hnd : (u :: m).Nodup)
    (hout1 : u ∈ V₀ → g u false ∉ u :: m)
    (hout2 : (u :: m).getLast (List.cons_ne_nil _ _) ∈ V₀ →
      g ((u :: m).getLast (List.cons_ne_nil _ _)) true ∉ u :: m)
    (hinj : u ∈ V₀ → (u :: m).getLast (List.cons_ne_nil _ _) ∈ V₀ →
      g u false ≠ g ((u :: m).getLast (List.cons_ne_nil _ _)) true) :
    (extList V₀ g (u :: m)).Nodup := by
  simp only [extList]
  rw [extPath_toList hs]
  have hpre : (endPre V₀ g u).Nodup := by unfold endPre; split_ifs <;> simp
  have hpost : (endPost V₀ g ((u :: m).getLast (List.cons_ne_nil _ _))).Nodup := by
    unfold endPost; split_ifs <;> simp
  refine List.Nodup.append (List.Nodup.append hpre hnd ?_) hpost ?_
  · intro x hx1 hx2
    unfold endPre at hx1
    split_ifs at hx1 with hu
    · simp only [List.mem_singleton] at hx1
      subst hx1
      exact hout1 hu hx2
    · simp at hx1
  · intro x hx1 hx2
    unfold endPost at hx2
    split_ifs at hx2 with hz
    · simp only [List.mem_singleton] at hx2
      subst hx2
      rcases List.mem_append.mp hx1 with hx1 | hx1
      · unfold endPre at hx1
        split_ifs at hx1 with hu
        · simp only [List.mem_singleton] at hx1
          exact hinj hu hz hx1.symm
        · simp at hx1
      · exact hout2 hz hx1
    · simp at hx2

theorem fc_isChain_extList' {R : α → α → Prop} {u : α} {m : List α} (hs : m = [] → u ∈ V₀)
    (hc : (u :: m).IsChain R) (hR1 : u ∈ V₀ → R (g u false) u)
    (hR2 : (u :: m).getLast (List.cons_ne_nil _ _) ∈ V₀ →
      R ((u :: m).getLast (List.cons_ne_nil _ _)) (g ((u :: m).getLast (List.cons_ne_nil _ _)) true)) :
    (extList V₀ g (u :: m)).IsChain R := by
  simp only [extList]
  rw [extPath_toList hs, List.isChain_append, List.isChain_append]
  refine ⟨⟨?_, hc, ?_⟩, ?_, ?_⟩
  · unfold endPre; split_ifs <;> simp
  · intro x hx y hy
    unfold endPre at hx
    split_ifs at hx with hu
    · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx; subst hy
      exact hR1 hu
    · simp at hx
  · unfold endPost; split_ifs <;> simp
  · intro x hx y hy
    unfold endPost at hy
    split_ifs at hy with hz
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      subst hx
      exact hR2 hz
    · simp at hy

/-- `extend_verts_nodup` with hypotheses only on the used picks `U`. -/
theorem extend_verts_nodup' {F : ExcCand α} {hne : ∀ p ∈ F.paths, p ≠ []} (U : α → Bool → Prop)
    (hU : ∀ p ∈ F.paths, ∀ u m, p = u :: m → (u ∈ V₀ → U u false) ∧
      ((u :: m).getLast (List.cons_ne_nil _ _) ∈ V₀ →
        U ((u :: m).getLast (List.cons_ne_nil _ _)) true))
    (hs : ∀ p ∈ F.paths, ∀ u m, p = u :: m → m = [] → u ∈ V₀)
    (hnd : F.verts.Nodup) (hgout : ∀ w ∈ V₀, ∀ b, U w b → ∀ p ∈ F.paths, g w b ∉ p)
    (hginj : ∀ w ∈ V₀, ∀ w' ∈ V₀, ∀ b b', U w b → U w' b' → g w b = g w' b' → w = w' ∧ b = b') :
    (F.extend V₀ g hne).verts.Nodup := by
  have hFnd := hnd
  unfold ExcCand.verts at hFnd
  rw [List.nodup_flatten] at hFnd
  show ((F.extend V₀ g hne).paths.map JPath.toList).flatten.Nodup
  rw [ExcCand.extend_paths_map, List.nodup_flatten]
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
    obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne p hp)
    obtain ⟨hU1, hU2⟩ := hU _ hp u m rfl
    exact fc_nodup_extList' (hs _ hp u m rfl) (hFnd.1 _ hp)
      (fun hu => hgout u hu false (hU1 hu) _ hp)
      (fun hz => hgout _ hz true (hU2 hz) _ hp)
      (fun hu hz h => absurd (hginj u hu _ hz false true (hU1 hu) (hU2 hz) h).2 (by decide))
  · rw [List.pairwise_map]
    refine hFnd.2.imp_of_mem fun {p q} hp hq hpq => ?_
    intro x hx1 hx2
    obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne p hp)
    obtain ⟨u', m', rfl⟩ := List.exists_cons_of_ne_nil (hne q hq)
    obtain ⟨hU1, hU2⟩ := hU _ hp u m rfl
    obtain ⟨hU1', hU2'⟩ := hU _ hq u' m' rfl
    have hcases : ∀ {u m} (hum : u :: m ∈ F.paths), x ∈ extList V₀ g (u :: m) →
        x ∈ u :: m ∨ ∃ w ∈ u :: m, w ∈ V₀ ∧ ∃ b, U w b ∧ x = g w b := by
      intro u m hum hx
      obtain ⟨h1, h2⟩ := hU _ hum u m rfl
      rcases fc_mem_extList' (hs _ hum u m rfl) hx with h | ⟨hu, h⟩ | ⟨hz, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨u, by simp, hu, false, h1 hu, h⟩
      · exact Or.inr ⟨_, List.getLast_mem _, hz, true, h2 hz, h⟩
    rcases hcases hp hx1 with h1 | ⟨w, hw, hw0, b, hub, rfl⟩ <;>
      rcases hcases hq hx2 with h2 | ⟨w', hw', hw0', b', hub', h2⟩
    · exact hpq h1 h2
    · subst h2
      exact hgout w' hw0' b' hub' _ hp h1
    · exact hgout w hw0 b hub _ hq h2
    · obtain ⟨rfl, -⟩ := hginj w hw0 w' hw0' b b' hub hub' h2
      exact hpq hw hw'

end ListLemmas

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The vertices of the matching of the `s`-th system. -/
def fcVerts (M : ι → Bool → V × V) (E : Finset ι) (s : ι) : Finset V :=
  if s ∈ E then {(M s false).1, (M s false).2, (M s true).1, (M s true).2} else ∅

/-- The matchings: for `s ∈ E`, two disjoint `A'B'`-edges of `Gs`, oriented from `A'` to `B'`,
all distinct. -/
structure IsFCMatch (Gs : SimpleGraph V) (A A₀ B B₀ : Finset V) (E : Finset ι)
    (M : ι → Bool → V × V) : Prop where
  mem : ∀ s ∈ E, ∀ c, (M s c).1 ∈ A₀ ∪ A ∧ (M s c).2 ∈ B₀ ∪ B ∧ Gs.Adj (M s c).1 (M s c).2
  ne₁ : ∀ s ∈ E, (M s false).1 ≠ (M s true).1
  ne₂ : ∀ s ∈ E, (M s false).2 ≠ (M s true).2
  inj : ∀ s ∈ E, ∀ t ∈ E, ∀ c c', M s c = M t c' → s = t ∧ c = c'

section Systems

variable (M : ι → Bool → V × V) (E : Finset ι) (A₀ B₀ : Finset V) (g : V → ι → Bool → V)
  (s : ι)

/-- The vertices of `A₀` off the `s`-th matching. -/
noncomputable def fcLA : List V := (A₀ \ fcVerts M E s).toList

/-- The vertices of `B₀` off the `s`-th matching. -/
noncomputable def fcLB : List V := (B₀ \ fcVerts M E s).toList

/-- The candidate of the `s`-th system. -/
noncomputable def fcCand : ExcCand V where
  ℓ := if s ∈ E then 1 else 0
  pa := fun _ => [(M s false).1, (M s false).2]
  pb := fun _ => [(M s true).1, (M s true).2]
  na := (fcLA M E A₀ s).length
  aa := fun k => [(fcLA M E A₀ s)[k]]
  nb := (fcLB M E B₀ s).length
  bb := fun k => [(fcLB M E B₀ s)[k]]

omit [Fintype V] in
theorem mem_fcCand_paths {p : List V} (hp : p ∈ (fcCand M E A₀ B₀ s).paths) :
    (s ∈ E ∧ ∃ c, p = [(M s c).1, (M s c).2]) ∨
      (∃ v ∈ A₀, v ∉ fcVerts M E s ∧ p = [v]) ∨ (∃ v ∈ B₀, v ∉ fcVerts M E s ∧ p = [v]) := by
  simp only [ExcCand.paths, fcCand, List.mem_append, List.mem_ofFn] at hp
  have hE : ∀ j : Fin (if s ∈ E then 1 else 0), s ∈ E := fun j => by
    by_contra h
    have := j.2
    simp [h] at this
  rcases hp with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
  · exact Or.inl ⟨hE j, false, rfl⟩
  · exact Or.inl ⟨hE j, true, rfl⟩
  · have h := Finset.mem_toList.mp (List.getElem_mem (l := fcLA M E A₀ s) k.2)
    rw [mem_sdiff] at h
    exact Or.inr (Or.inl ⟨_, h.1, h.2, rfl⟩)
  · have h := Finset.mem_toList.mp (List.getElem_mem (l := fcLB M E B₀ s) k.2)
    rw [mem_sdiff] at h
    exact Or.inr (Or.inr ⟨_, h.1, h.2, rfl⟩)

omit [Fintype V] in
theorem fcCand_ne_nil : ∀ p ∈ (fcCand M E A₀ B₀ s).paths, p ≠ [] := by
  intro p hp
  rcases mem_fcCand_paths M E A₀ B₀ s hp with ⟨-, c, rfl⟩ | ⟨v, -, -, rfl⟩ | ⟨v, -, -, rfl⟩ <;>
    simp

omit [Fintype V] in
theorem fcCand_mem_paths_M (hs : s ∈ E) (c : Bool) :
    [(M s c).1, (M s c).2] ∈ (fcCand M E A₀ B₀ s).paths := by
  have h0 : 0 < (fcCand M E A₀ B₀ s).ℓ := by simp [fcCand, hs]
  cases c
  · exact (fcCand M E A₀ B₀ s).mem_paths_pa ⟨0, h0⟩
  · exact (fcCand M E A₀ B₀ s).mem_paths_pb ⟨0, h0⟩

omit [Fintype V] in
theorem fcCand_mem_paths_A {v : V} (hv : v ∈ A₀) (hvQ : v ∉ fcVerts M E s) :
    [v] ∈ (fcCand M E A₀ B₀ s).paths := by
  have hmem : v ∈ fcLA M E A₀ s := Finset.mem_toList.mpr (mem_sdiff.mpr ⟨hv, hvQ⟩)
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
  exact (fcCand M E A₀ B₀ s).mem_paths_aa ⟨k, hk⟩

omit [Fintype V] in
theorem fcCand_mem_paths_B {v : V} (hv : v ∈ B₀) (hvQ : v ∉ fcVerts M E s) :
    [v] ∈ (fcCand M E A₀ B₀ s).paths := by
  have hmem : v ∈ fcLB M E B₀ s := Finset.mem_toList.mpr (mem_sdiff.mpr ⟨hv, hvQ⟩)
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
  exact (fcCand M E A₀ B₀ s).mem_paths_bb ⟨k, hk⟩

omit [Fintype V] in
theorem fcCand_verts : (fcCand M E A₀ B₀ s).verts =
    (if s ∈ E then [(M s false).1, (M s false).2, (M s true).1, (M s true).2] else []) ++
      (fcLA M E A₀ s ++ fcLB M E B₀ s) := by
  simp only [ExcCand.verts, ExcCand.paths, fcCand, List.flatten_append, flatten_ofFn_singleton,
    List.ofFn_const]
  by_cases hs : s ∈ E <;> simp [hs]

/-- The `s`-th exceptional system. -/
noncomputable def fcSys : ExcSys V :=
  (fcCand M E A₀ B₀ s).extend (A₀ ∪ B₀) (fun v c => g v s c) (fcCand_ne_nil M E A₀ B₀ s)

end Systems

end CKLOT
