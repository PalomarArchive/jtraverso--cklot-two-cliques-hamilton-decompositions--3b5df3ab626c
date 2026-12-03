/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.NonCrit8

/-!
# Slots and Hall's theorem (CKLOT, proof of Lemma 3.2.5, part 2)

* `card_nbrs_add_ends`, `ExcCand.card_nbrs_add_slots`: a vertex `w ∈ V₀` of a candidate `F` has
  `2 - d_F(w)` slots;
* `exists_perfect_of_mindeg`: Hall's theorem when every vertex misses few vertices of the other
  side.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In a list without repetitions containing `w`, the neighbours of `w` and the indicators of `w`
being the first and the last vertex add up to two. -/
theorem card_nbrs_add_ends (w : V) : ∀ l : List V, l.Nodup → w ∈ l →
    #(univ.filter fun x => s(w, x) ∈ pathEdges l) + (if l.head? = some w then 1 else 0) +
      (if l.getLast? = some w then 1 else 0) = 2
  | [], _, h => by simp at h
  | [a], _, h => by
    simp only [List.mem_singleton] at h
    subst h
    simp [pathEdges]
  | a :: b :: r, hnd, h => by
    have hab : a ∉ b :: r := (List.nodup_cons.mp hnd).1
    have hmem : ∀ x, s(w, x) ∈ pathEdges (a :: b :: r) ↔
        s(w, x) = s(a, b) ∨ s(w, x) ∈ pathEdges (b :: r) := fun x => List.mem_cons
    have hlast : (a :: b :: r).getLast? = (b :: r).getLast? := List.getLast?_cons_cons
    rw [hlast]
    by_cases hwa : w = a
    · subst hwa
      have hn : univ.filter (fun x => s(w, x) ∈ pathEdges (w :: b :: r)) = {b} := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        rw [hmem]
        constructor
        · rintro (h' | h')
          · rcases Sym2.eq_iff.mp h' with ⟨-, h''⟩ | ⟨h'', -⟩
            · exact h''
            · exact absurd (h'' ▸ List.mem_cons_self) hab
          · exact absurd (mem_of_mem_pathEdges h' w (Sym2.mem_mk_left w x)) hab
        · rintro rfl; exact Or.inl rfl
      have hl : ¬ (b :: r).getLast? = some w := fun h' => hab (List.mem_of_getLast? h')
      rw [hn, if_neg hl, card_singleton]
      simp
    · have hw' : w ∈ b :: r := (List.mem_cons.mp h).resolve_left hwa
      have ih := card_nbrs_add_ends w (b :: r) hnd.of_cons hw'
      have hha : ¬ (a :: b :: r).head? = some w := by simp [Ne.symm hwa]
      rw [if_neg hha]
      by_cases hwb : w = b
      · subst hwb
        have hn : univ.filter (fun x => s(w, x) ∈ pathEdges (a :: w :: r)) =
            insert a (univ.filter fun x => s(w, x) ∈ pathEdges (w :: r)) := by
          ext x
          simp only [mem_filter, mem_univ, true_and, mem_insert]
          rw [hmem]
          constructor
          · rintro (h' | h')
            · rcases Sym2.eq_iff.mp h' with ⟨h1, -⟩ | ⟨-, h2⟩
              · exact absurd h1 hwa
              · exact Or.inl h2
            · exact Or.inr h'
          · rintro (rfl | h')
            · exact Or.inl Sym2.eq_swap
            · exact Or.inr h'
        have hnot : a ∉ univ.filter fun x => s(w, x) ∈ pathEdges (w :: r) := by
          simp only [mem_filter, mem_univ, true_and]
          intro h'
          exact hab (mem_of_mem_pathEdges h' a (Sym2.mem_mk_right w a))
        have hh : (w :: r).head? = some w := rfl
        rw [if_pos hh] at ih
        rw [hn, card_insert_of_notMem hnot]
        omega
      · have hn : univ.filter (fun x => s(w, x) ∈ pathEdges (a :: b :: r)) =
            univ.filter fun x => s(w, x) ∈ pathEdges (b :: r) := by
          ext x
          simp only [mem_filter, mem_univ, true_and]
          rw [hmem]
          constructor
          · rintro (h' | h')
            · rcases Sym2.eq_iff.mp h' with ⟨h1, -⟩ | ⟨h1, -⟩
              · exact absurd h1 hwa
              · exact absurd h1 hwb
            · exact h'
          · exact Or.inr
        have hhb : ¬ (b :: r).head? = some w := by simp [Ne.symm hwb]
        rw [if_neg hhb] at ih
        rw [hn]
        omega

/-- Two paths of a candidate without repeated vertices sharing a vertex are equal. -/
theorem ExcCand.eq_of_mem_of_mem {F : ExcCand V} (hnd : F.verts.Nodup) {l l' : List V}
    (hl : l ∈ F.paths) (hl' : l' ∈ F.paths) {w : V} (hw : w ∈ l) (hw' : w ∈ l') : l = l' := by
  by_contra hne
  have hFnd := hnd
  unfold ExcCand.verts at hFnd
  rw [List.nodup_flatten] at hFnd
  letI : Std.Symm (List.Disjoint (α := V)) := ⟨fun _ _ h => h.symm⟩
  exact hFnd.2.forall hl hl' hne hw hw'

/-- **Slots.** A vertex `w ∈ V₀` of a candidate without repeated vertices covering `V₀` has
`2 - d_F(w)` slots. -/
theorem ExcCand.card_nbrs_add_slots {F : ExcCand V} {V₀ : Finset V} (hnd : F.verts.Nodup)
    (hcov : ∀ v ∈ V₀, v ∈ F.verts) {w : V} (hw : w ∈ V₀) :
    #(univ.filter fun x => ∃ l ∈ F.paths, s(w, x) ∈ pathEdges l) +
      #(univ.filter fun b => F.Slot V₀ w b) = 2 := by
  classical
  obtain ⟨l₀, hl₀, hwl₀⟩ := List.mem_flatten.mp (hcov w hw)
  have huniq : ∀ l ∈ F.paths, w ∈ l → l = l₀ := fun l hl hwl =>
    ExcCand.eq_of_mem_of_mem hnd hl hl₀ hwl hwl₀
  have hnd₀ : l₀.Nodup := by
    have hFnd := hnd
    unfold ExcCand.verts at hFnd
    exact (List.nodup_flatten.mp hFnd).1 l₀ hl₀
  have key := card_nbrs_add_ends w l₀ hnd₀ hwl₀
  have h1 : univ.filter (fun x => ∃ l ∈ F.paths, s(w, x) ∈ pathEdges l) =
      univ.filter fun x => s(w, x) ∈ pathEdges l₀ := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨l, hl, he⟩
      rwa [← huniq l hl (mem_of_mem_pathEdges he w (Sym2.mem_mk_left w x))]
    · intro he; exact ⟨l₀, hl₀, he⟩
  have hsl : ∀ b, F.Slot V₀ w b ↔
      (b = false ∧ l₀.head? = some w) ∨ (b = true ∧ l₀.getLast? = some w) := by
    intro b
    constructor
    · rintro ⟨-, l, hl, h | h⟩
      · rw [← huniq l hl (List.mem_of_mem_head? h.2)]; exact Or.inl h
      · rw [← huniq l hl (List.mem_of_getLast? h.2)]; exact Or.inr h
    · rintro (h | h)
      · exact ⟨hw, l₀, hl₀, Or.inl h⟩
      · exact ⟨hw, l₀, hl₀, Or.inr h⟩
  have h2 : #(univ.filter fun b => F.Slot V₀ w b) =
      (if l₀.head? = some w then 1 else 0) + (if l₀.getLast? = some w then 1 else 0) := by
    have : univ.filter (fun b => F.Slot V₀ w b) =
        (if l₀.head? = some w then {false} else ∅) ∪
          (if l₀.getLast? = some w then {true} else ∅) := by
      ext b
      simp only [mem_filter, mem_univ, true_and, hsl, mem_union]
      split_ifs <;> simp_all
    rw [this]
    split_ifs <;> simp
  rw [h1, h2]
  omega

/-- **Hall's theorem with large minimum degrees.** Let `S` (slots) and `T` have the same size
`m`, and let every slot be allowed with all but at most `d₂` elements of `T`, and every element of
`T` with all but at most `d₁` slots, where `d₁ + d₂ < m` or `m = 0`. Then there is a bijection
`ψ : S → T` respecting the allowed pairs. -/
theorem exists_perfect_of_mindeg {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α)
    (T : Finset β) (ok : α → β → Prop) [∀ a b, Decidable (ok a b)] {d₁ d₂ : ℕ}
    (hcard : #S = #T) (hd : d₁ + d₂ < #T)
    (hS : ∀ a ∈ S, #(T.filter fun b => ¬ ok a b) ≤ d₂)
    (hT : ∀ b ∈ T, #(S.filter fun a => ¬ ok a b) ≤ d₁) :
    ∃ ψ : α → β, (∀ a ∈ S, ψ a ∈ T ∧ ok a (ψ a)) ∧ Set.InjOn ψ S ∧
      ∀ b ∈ T, ∃ a ∈ S, ψ a = b := by
  classical
  -- Hall's condition
  let t : S → Finset β := fun a => T.filter fun b => ok a b
  have hall : ∀ s : Finset S, #s ≤ #(s.biUnion t) := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    by_cases hs : #s ≤ #T - d₂
    · have h1 : #T - d₂ ≤ #(t a) := by
        have := card_filter_add_card_filter_not (s := T) (fun b => ok a b)
        have := hS a a.2
        simp only [t]
        omega
      exact hs.trans (h1.trans (card_le_card (subset_biUnion_of_mem t ha)))
    · push Not at hs
      have hall_T : s.biUnion t = T := by
        apply subset_antisymm
        · intro b hb
          obtain ⟨a', -, hb'⟩ := mem_biUnion.mp hb
          exact (mem_filter.mp hb').1
        · intro b hb
          by_contra hnot
          -- every slot of `s` forbids `b`
          have hsub : s.map (Function.Embedding.subtype _) ⊆ S.filter fun a => ¬ ok a b := by
            intro a' ha'
            obtain ⟨a'', ha'', rfl⟩ := mem_map.mp ha'
            refine mem_filter.mpr ⟨a''.2, fun hok => hnot ?_⟩
            exact mem_biUnion.mpr ⟨a'', ha'', mem_filter.mpr ⟨hb, hok⟩⟩
          have := (card_le_card hsub).trans (hT b hb)
          rw [card_map] at this
          omega
      rw [hall_T]
      calc #s ≤ #(univ : Finset S) := card_le_univ s
        _ = #S := by simp
        _ = #T := hcard
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  obtain ⟨b₀, -⟩ := card_pos.mp (by omega : 0 < #T)
  set ψ : α → β := fun a => if h : a ∈ S then f ⟨a, h⟩ else b₀ with hψ
  have h1 : ∀ a ∈ S, ψ a ∈ T ∧ ok a (ψ a) := by
    intro a ha
    have := hft ⟨a, ha⟩
    simp only [t, mem_filter] at this
    simp only [hψ, ha, ↓reduceDIte]
    exact this
  have h2 : Set.InjOn ψ S := by
    intro a ha a' ha' h
    simp only [hψ, mem_coe.mp ha, mem_coe.mp ha', ↓reduceDIte] at h
    exact congrArg Subtype.val (hf h)
  refine ⟨ψ, h1, h2, fun b hb => ?_⟩
  have himg : S.image ψ = T := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      exact (h1 a ha).1
    · rw [card_image_of_injOn h2, hcard]
  rw [← himg] at hb
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
  exact ⟨a, ha, rfl⟩

end CKLOT
