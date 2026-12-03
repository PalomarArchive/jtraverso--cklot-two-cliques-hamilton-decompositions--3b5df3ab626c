/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.NonCrit7

/-!
# Extending candidates at their free ends (CKLOT, proof of Lemma 3.2.5, part 1)

`ExcCand.extend V₀ g` adds the new neighbour `g w false` before every path starting at `w ∈ V₀`
and `g w true` after every path ending at `w ∈ V₀`. Lemma 2.3.2 (`Candidate.lean`) chooses `g` on
all of `V₀ × Bool`; in Lemma 3.2.5 every edge at `w` must be used, so `g` is only meaningful on
the *slots* `(w, b)` actually used (`ExcCand.Slot`). This file proves the conditions for the
extension to be an exceptional cover in terms of the slots only.

* `ExcCand.Slot`, `card_nbrs_add_ends`, `ExcCand.card_nbrs_add_slots`: a vertex `w ∈ V₀` of a
  candidate has `2 - d_F(w)` slots;
* `ExcCand.extend_verts_nodup'`, `isChain_extList'`, `ExcCand.isExcCover_extend'`.
-/

@[expose] public section

namespace CKLOT

open Finset

variable {V : Type*} [DecidableEq V]

/-- `(w, b)` is a slot of `F`: `w ∈ V₀` starts (`b = false`) or ends (`b = true`) a path. -/
def ExcCand.Slot (F : ExcCand V) (V₀ : Finset V) (w : V) (b : Bool) : Prop :=
  w ∈ V₀ ∧ ∃ p ∈ F.paths, (b = false ∧ p.head? = some w) ∨ (b = true ∧ p.getLast? = some w)

section Ext

variable {V₀ : Finset V} {g : V → Bool → V}

theorem mem_extList' {u : V} {m : List V} (hs : m = [] → u ∈ V₀) {x : V}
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

theorem nodup_extList' {u : V} {m : List V} (hs : m = [] → u ∈ V₀) (hnd : (u :: m).Nodup)
    (h1 : u ∈ V₀ → g u false ∉ u :: m)
    (h2 : (u :: m).getLast (List.cons_ne_nil _ _) ∈ V₀ →
      g ((u :: m).getLast (List.cons_ne_nil _ _)) true ∉ u :: m)
    (h3 : u ∈ V₀ → (u :: m).getLast (List.cons_ne_nil _ _) ∈ V₀ →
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
      exact h1 hu hx2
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
          exact h3 hu hz hx1.symm
        · simp at hx1
      · exact h2 hz hx1
    · simp at hx2

theorem isChain_extList' {R : V → V → Prop} {u : V} {m : List V} (hs : m = [] → u ∈ V₀)
    (hc : (u :: m).IsChain R) (h1 : u ∈ V₀ → R (g u false) u)
    (h2 : (u :: m).getLast (List.cons_ne_nil _ _) ∈ V₀ →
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
      exact h1 hu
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
      exact h2 hz
    · simp at hy

end Ext


section ExtendCand

variable {F : ExcCand V} {V₀ : Finset V} {g : V → Bool → V}

theorem ExcCand.slot_head {p : List V} (hp : p ∈ F.paths) {u : V} {m : List V}
    (h : p = u :: m) (hu : u ∈ V₀) : F.Slot V₀ u false :=
  ⟨hu, p, hp, Or.inl ⟨rfl, by rw [h]; rfl⟩⟩

theorem ExcCand.slot_last {p : List V} (hp : p ∈ F.paths) {u : V} {m : List V}
    (h : p = u :: m) (hz : (u :: m).getLast (List.cons_ne_nil _ _) ∈ V₀) :
    F.Slot V₀ ((u :: m).getLast (List.cons_ne_nil _ _)) true :=
  ⟨hz, p, hp, Or.inr ⟨rfl, by rw [h, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]⟩⟩

/-- The extension has no repeated vertices if `F` has none and the new ends at the slots are
distinct and outside `F`. -/
theorem ExcCand.extend_verts_nodup' {hne : ∀ p ∈ F.paths, p ≠ []}
    (hs : ∀ p ∈ F.paths, ∀ u m, p = u :: m → m = [] → u ∈ V₀) (hnd : F.verts.Nodup)
    (hgout : ∀ w b, F.Slot V₀ w b → ∀ p ∈ F.paths, g w b ∉ p)
    (hginj : ∀ w b w' b', F.Slot V₀ w b → F.Slot V₀ w' b' → g w b = g w' b' → w = w' ∧ b = b') :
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
    exact nodup_extList' (hs _ hp u m rfl) (hFnd.1 _ hp)
      (fun hu => hgout u false (ExcCand.slot_head hp rfl hu) _ hp)
      (fun hz => hgout _ true (ExcCand.slot_last hp rfl hz) _ hp)
      (fun hu hz h => absurd (hginj _ _ _ _ (ExcCand.slot_head hp rfl hu)
        (ExcCand.slot_last hp rfl hz) h).2 (by decide))
  · rw [List.pairwise_map]
    refine hFnd.2.imp_of_mem fun {p q} hp hq hpq => ?_
    intro x hx1 hx2
    obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne p hp)
    obtain ⟨u', m', rfl⟩ := List.exists_cons_of_ne_nil (hne q hq)
    have hlast : ∀ (a : V) (r : List V), (a :: r).getLast (List.cons_ne_nil _ _) ∈ a :: r :=
      fun a r => List.getLast_mem _
    rcases mem_extList' (hs _ hp u m rfl) hx1 with h1 | ⟨hu, h1⟩ | ⟨hz, h1⟩ <;>
      rcases mem_extList' (hs _ hq u' m' rfl) hx2 with h2 | ⟨hu', h2⟩ | ⟨hz', h2⟩
    · exact hpq h1 h2
    · subst h2; exact hgout u' false (ExcCand.slot_head hq rfl hu') _ hp h1
    · subst h2; exact hgout _ true (ExcCand.slot_last hq rfl hz') _ hp h1
    · subst h1; exact hgout u false (ExcCand.slot_head hp rfl hu) _ hq h2
    · have := hginj _ _ _ _ (ExcCand.slot_head hp rfl hu) (ExcCand.slot_head hq rfl hu')
        (h1.symm.trans h2)
      exact hpq (List.mem_cons_self) (this.1 ▸ List.mem_cons_self)
    · have := hginj _ _ _ _ (ExcCand.slot_head hp rfl hu) (ExcCand.slot_last hq rfl hz')
        (h1.symm.trans h2)
      exact absurd this.2 (by decide)
    · subst h1; exact hgout _ true (ExcCand.slot_last hp rfl hz) _ hq h2
    · have := hginj _ _ _ _ (ExcCand.slot_last hp rfl hz) (ExcCand.slot_head hq rfl hu')
        (h1.symm.trans h2)
      exact absurd this.2 (by decide)
    · have := hginj _ _ _ _ (ExcCand.slot_last hp rfl hz) (ExcCand.slot_last hq rfl hz')
        (h1.symm.trans h2)
      exact hpq (hlast u m) (this.1 ▸ hlast u' m')

end ExtendCand

/-- **The extension at the slots is an exceptional cover.** If the new ends `g w b` at the slots
of the exceptional system candidate `F` are distinct, outside `F`, in `A` for `w ∈ A₀` and in `B`
for `w ∈ B₀`, then `F.extend V₀ g` is an exceptional cover with the same `ℓ`. -/
theorem ExcCand.isExcCover_extend' {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀) {ε₀ : ℝ}
    {n : ℕ} {F : ExcCand V} (hF : IsESC A A₀ B B₀ ε₀ n F) {g : V → Bool → V}
    (hgout : ∀ w b, F.Slot (A₀ ∪ B₀) w b → ∀ p ∈ F.paths, g w b ∉ p)
    (hginj : ∀ w b w' b', F.Slot (A₀ ∪ B₀) w b → F.Slot (A₀ ∪ B₀) w' b' → g w b = g w' b' →
      w = w' ∧ b = b')
    (hgA : ∀ w ∈ A₀, ∀ b, F.Slot (A₀ ∪ B₀) w b → g w b ∈ A)
    (hgB : ∀ w ∈ B₀, ∀ b, F.Slot (A₀ ∪ B₀) w b → g w b ∈ B) :
    IsExcCover A A₀ B B₀ (F.extend (A₀ ∪ B₀) g hF.ne_nil) := by
  set V₀ := A₀ ∪ B₀ with hV₀def
  have hne := hF.ne_nil
  have hs : ∀ p ∈ F.paths, ∀ u m, p = u :: m → m = [] → u ∈ V₀ := by
    intro p hp u m hpum hm
    subst hpum; subst hm
    exact hF.single _ hp u rfl
  have hint : ∀ p ∈ F.paths, ∀ u m, p = u :: m → ∀ v ∈ m.dropLast, v ∈ V₀ := by
    intro p hp u m hpum v hv
    subst hpum
    exact hF.inner_mem _ hp v hv
  -- the side of a new end
  have hA₀side : ∀ x, x ∈ A ∪ A₀ → x ∈ V₀ → x ∈ A₀ := by
    intro x hx hx0
    rcases mem_union.mp hx0 with h | h
    · exact h
    · rcases mem_union.mp hx with h' | h'
      · exact absurd h (disjoint_left.mp hP.hAB₀ h')
      · exact absurd h (disjoint_left.mp hP.hA₀B₀ h')
  have hB₀side : ∀ x, x ∈ B ∪ B₀ → x ∈ V₀ → x ∈ B₀ := by
    intro x hx hx0
    rcases mem_union.mp hx0 with h | h
    · rcases mem_union.mp hx with h' | h'
      · exact absurd h' (disjoint_left.mp hP.hA₀B h)
      · exact absurd h' (disjoint_left.mp hP.hA₀B₀ h)
    · exact h
  have hnotA : ∀ x, x ∈ A ∪ A₀ → x ∉ V₀ → x ∈ A := by
    intro x hx hx0
    rcases mem_union.mp hx with h | h
    · exact h
    · exact absurd (mem_union_left _ h) hx0
  have hnotB : ∀ x, x ∈ B ∪ B₀ → x ∉ V₀ → x ∈ B := by
    intro x hx hx0
    rcases mem_union.mp hx with h | h
    · exact h
    · exact absurd (mem_union_right _ h) hx0
  have hsrcA : ∀ p (hp : p ∈ F.paths), (∀ v ∈ p.head?, v ∈ A ∪ A₀) →
      (extPath V₀ g (p.head (hne p hp)) p.tail).src ∈ A := by
    intro p hp hh
    obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne p hp)
    show (extPath V₀ g u m).src ∈ A
    rw [extPath_src (hs _ hp u m rfl)]
    have hu := hh u rfl
    split_ifs with hu0
    · exact hgA u (hA₀side u hu hu0) false (ExcCand.slot_head hp rfl hu0)
    · exact hnotA u hu hu0
  have hsrcB : ∀ p (hp : p ∈ F.paths), (∀ v ∈ p.head?, v ∈ B ∪ B₀) →
      (extPath V₀ g (p.head (hne p hp)) p.tail).src ∈ B := by
    intro p hp hh
    obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne p hp)
    show (extPath V₀ g u m).src ∈ B
    rw [extPath_src (hs _ hp u m rfl)]
    have hu := hh u rfl
    split_ifs with hu0
    · exact hgB u (hB₀side u hu hu0) false (ExcCand.slot_head hp rfl hu0)
    · exact hnotB u hu hu0
  have htgtA : ∀ p (hp : p ∈ F.paths), (∀ v ∈ p.getLast?, v ∈ A ∪ A₀) →
      (extPath V₀ g (p.head (hne p hp)) p.tail).tgt ∈ A := by
    intro p hp hl
    obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne p hp)
    show (extPath V₀ g u m).tgt ∈ A
    rw [extPath_tgt (hs _ hp u m rfl)]
    have hz := hl _ (List.getLast?_eq_some_getLast (List.cons_ne_nil u m))
    split_ifs with hz0
    · exact hgA _ (hA₀side _ hz hz0) true (ExcCand.slot_last hp rfl hz0)
    · exact hnotA _ hz hz0
  have htgtB : ∀ p (hp : p ∈ F.paths), (∀ v ∈ p.getLast?, v ∈ B ∪ B₀) →
      (extPath V₀ g (p.head (hne p hp)) p.tail).tgt ∈ B := by
    intro p hp hl
    obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne p hp)
    show (extPath V₀ g u m).tgt ∈ B
    rw [extPath_tgt (hs _ hp u m rfl)]
    have hz := hl _ (List.getLast?_eq_some_getLast (List.cons_ne_nil u m))
    split_ifs with hz0
    · exact hgB _ (hB₀side _ hz hz0) true (ExcCand.slot_last hp rfl hz0)
    · exact hnotB _ hz hz0
  have hinne : ∀ (Y Z : Finset V), (∀ x ∈ Z, x ∉ Y → x ∈ V₀) →
      (∀ p ∈ F.paths, p.IsChain fun u v => ¬ (u ∈ Y ∧ v ∈ Y)) →
      ∀ p (hp : p ∈ F.paths), (∀ v ∈ p.head?, v ∈ Z) → (∀ v ∈ p.getLast?, v ∈ Z) →
        (extPath V₀ g (p.head (hne p hp)) p.tail).inner ≠ [] := by
    intro Y Z hZ hnoY p hp hh hl
    obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne p hp)
    show (extPath V₀ g u m).inner ≠ []
    apply extPath_inner_ne_nil
    intro w hmw
    subst hmw
    have hu : u ∈ Z := hh u rfl
    have hw : w ∈ Z := hl w rfl
    have hc := List.isChain_pair.mp (hnoY _ hp)
    by_cases huY : u ∈ Y
    · exact Or.inr (hZ w hw fun hwY => hc ⟨huY, hwY⟩)
    · exact Or.inl (hZ u hu huY)
  refine ⟨?_, ?_, ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun k => ?_,
    fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · exact ExcCand.extend_verts_nodup' hs hF.nodup hgout hginj
  · exact ExcCand.extend_inner_mem hs hint
  · exact ExcCand.extend_cover hs hF.cover
  · exact hsrcA _ (F.mem_paths_pa j) (hF.pa_head j)
  · exact htgtB _ (F.mem_paths_pa j) (hF.pa_last j)
  · exact hsrcA _ (F.mem_paths_pb j) (hF.pb_head j)
  · exact htgtB _ (F.mem_paths_pb j) (hF.pb_last j)
  · exact hsrcA _ (F.mem_paths_aa k) (hF.aa_head k)
  · exact htgtA _ (F.mem_paths_aa k) (hF.aa_last k)
  · refine hinne A (A ∪ A₀) (fun x hx hxA => ?_)
      (fun p hp => (hF.no_inside p hp).imp fun u v h => h.1)
      _ (F.mem_paths_aa k) (hF.aa_head k) (hF.aa_last k)
    rcases mem_union.mp hx with h | h
    · exact absurd h hxA
    · exact mem_union_left _ h
  · exact hsrcB _ (F.mem_paths_bb k) (hF.bb_head k)
  · exact htgtB _ (F.mem_paths_bb k) (hF.bb_last k)
  · refine hinne B (B ∪ B₀) (fun x hx hxB => ?_)
      (fun p hp => (hF.no_inside p hp).imp fun u v h => h.2)
      _ (F.mem_paths_bb k) (hF.bb_head k) (hF.bb_last k)
    rcases mem_union.mp hx with h | h
    · exact absurd h hxB
    · exact mem_union_right _ h

end CKLOT
