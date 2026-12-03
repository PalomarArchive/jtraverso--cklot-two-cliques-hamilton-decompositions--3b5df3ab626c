/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.FewCross2

/-!
# The new neighbours of the exceptional vertices (CKLOT, §3.4 via Lemmas 3.2.4 and 3.2.5)

The exceptional systems are indexed by a finite type `ι`. The `s`-th system has the vertex set
`Q s` of its matching (empty for a matching exceptional system). Every exceptional vertex `v`
gets, in the `s`-th system, one new neighbour on its own side (`A` for `v ∈ A₀`, `B` for
`v ∈ B₀`) if `v ∈ Q s`, and two otherwise: the picks `g v s c` with `FCUsed B₀ Q v s c`.

* `IsFCAsg`: the picks are neighbours of `v` on its own side (in the cluster of the class of `s`
  if `s` is localized), outside `Q s`, distinct within every system and over all systems at `v`,
  and they exhaust the neighbours of `v` on its own side;
* `exists_fcAsg`: such picks exist (vertex by vertex, `exists_slot_choice`), provided the slots
  at every `v` are as many as its neighbours on its own side, every class has room
  (`(Lemma 3.2.4)`) and there are enough pool slots (`(Lemma 3.2.5)`).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The pick `c` of `v` in the `s`-th system is used. -/
def FCUsed (B₀ : Finset V) (Q : ι → Finset V) (v : V) (s : ι) (c : Bool) : Prop :=
  v ∉ Q s ∨ c = decide (v ∈ B₀)

instance (B₀ : Finset V) (Q : ι → Finset V) (v : V) (s : ι) (c : Bool) :
    Decidable (FCUsed B₀ Q v s c) := inferInstanceAs (Decidable (_ ∨ _))

/-- The picks `g` of the vertices of `W` (see the module docstring). -/
structure IsFCAsg (Gs : SimpleGraph V) (Q : ι → Finset V) (A A₀ B B₀ : Finset V) {K : ℕ}
    (clsA clsB : ι → Option (Fin K)) (CA CB : Fin K → Finset V) (W : Finset V)
    (g : V → ι → Bool → V) : Prop where
  adj : ∀ v ∈ W, ∀ s c, FCUsed B₀ Q v s c → Gs.Adj v (g v s c)
  side : ∀ v ∈ W, ∀ s c, FCUsed B₀ Q v s c → g v s c ∈ (if v ∈ A₀ then A else B)
  loc : ∀ v ∈ W, ∀ s c, FCUsed B₀ Q v s c → ∀ i,
    (if v ∈ A₀ then clsA s else clsB s) = some i → g v s c ∈ (if v ∈ A₀ then CA i else CB i)
  notQ : ∀ v ∈ W, ∀ s c, FCUsed B₀ Q v s c → g v s c ∉ Q s
  inj_s : ∀ s, ∀ v ∈ W, ∀ v' ∈ W, ∀ c c', FCUsed B₀ Q v s c → FCUsed B₀ Q v' s c' →
    g v s c = g v' s c' → v = v' ∧ c = c'
  inj_used : ∀ v ∈ W, ∀ s c t c', FCUsed B₀ Q v s c → FCUsed B₀ Q v t c' →
    g v s c = g v t c' → s = t ∧ c = c'
  onto : ∀ v ∈ W, ∀ x, Gs.Adj v x → x ∈ (if v ∈ A₀ then A else B) →
    ∃ s c, FCUsed B₀ Q v s c ∧ g v s c = x

/-- The slots at `v`. -/
def fcSlots (B₀ : Finset V) (Q : ι → Finset V) (v : V) : Finset (ι × Bool) :=
  univ.filter fun x => FCUsed B₀ Q v x.1 x.2

/-- The neighbours of `v` on its own side. -/
def fcNbrs (Gs : SimpleGraph V) [DecidableRel Gs.Adj] (A A₀ B : Finset V) (v : V) : Finset V :=
  (Gs.neighborFinset v).filter fun x => x ∈ (if v ∈ A₀ then A else B)

/-- **The picks exist.** Here `a = 4 + 2|V₀|` bounds the vertex sets of the systems built so far,
`c₀` bounds the number of matchings through a cluster vertex. -/
theorem exists_fcAsg (Gs : SimpleGraph V) [DecidableRel Gs.Adj] (Q : ι → Finset V)
    {A A₀ B B₀ : Finset V} {K : ℕ} (clsA clsB : ι → Option (Fin K)) (CA CB : Fin K → Finset V)
    (hCA : Pairwise fun i j => Disjoint (CA i) (CA j))
    (hCB : Pairwise fun i j => Disjoint (CB i) (CB j)) (d : V) {c₀ : ℕ}
    (hQ : ∀ s, #(Q s) ≤ 4)
    (hc₀ : ∀ y ∈ A ∪ B, #(univ.filter fun s => y ∈ Q s) ≤ c₀)
    (hcount : ∀ v ∈ A₀ ∪ B₀, #(fcSlots B₀ Q v) = #(fcNbrs Gs A A₀ B v))
    (hloc : ∀ v ∈ A₀ ∪ B₀, ∀ i,
      #((fcSlots B₀ Q v).filter fun x => (if v ∈ A₀ then clsA x.1 else clsB x.1) = some i) +
        (4 + 2 * #(A₀ ∪ B₀)) ≤ #(fcNbrs Gs A A₀ B v ∩ (if v ∈ A₀ then CA i else CB i)))
    (hpool : ∀ v ∈ A₀ ∪ B₀, (4 + 2 * #(A₀ ∪ B₀)) + 2 * (c₀ + #(A₀ ∪ B₀)) ≤
      #((fcSlots B₀ Q v).filter fun x => (if v ∈ A₀ then clsA x.1 else clsB x.1) = none)) :
    ∃ g, IsFCAsg Gs Q A A₀ B B₀ clsA clsB CA CB (A₀ ∪ B₀) g := by
  classical
  suffices h : ∀ W ⊆ A₀ ∪ B₀, ∃ g, IsFCAsg Gs Q A A₀ B B₀ clsA clsB CA CB W g from h _ subset_rfl
  intro W
  induction W using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun v _ _ => v, ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩
  | insert v W hvW ih =>
    intro hsub
    obtain ⟨g, hg⟩ := ih ((subset_insert _ _).trans hsub)
    have hv : v ∈ A₀ ∪ B₀ := hsub (mem_insert_self _ _)
    have hW : #W ≤ #(A₀ ∪ B₀) := card_le_card ((subset_insert _ _).trans hsub)
    -- the vertices of the systems built so far
    set P : ι → Finset V := fun s =>
      ((W ×ˢ (univ : Finset Bool)).filter fun p => FCUsed B₀ Q p.1 s p.2).image
        (fun p => g p.1 s p.2) with hPdef
    have hPc : ∀ s, #(P s) ≤ 2 * #W := by
      intro s
      refine card_image_le.trans ((card_filter_le _ _).trans ?_)
      rw [card_product, card_univ, Fintype.card_bool]; omega
    set X : ι × Bool → Finset V := fun x => Q x.1 ∪ P x.1 with hXdef
    have hXc : ∀ x ∈ fcSlots B₀ Q v, #(X x) ≤ 4 + 2 * #(A₀ ∪ B₀) := by
      intro x _
      calc #(X x) ≤ #(Q x.1) + #(P x.1) := card_union_le _ _
        _ ≤ 4 + 2 * #W := add_le_add (hQ _) (hPc _)
        _ ≤ _ := by omega
    -- every vertex is forbidden for few slots
    have hYc : ∀ y ∈ fcNbrs Gs A A₀ B v,
        #((fcSlots B₀ Q v).filter fun x =>
          (if v ∈ A₀ then clsA x.1 else clsB x.1) = none ∧ y ∈ X x) ≤
          2 * (c₀ + #(A₀ ∪ B₀)) := by
      intro y hy
      have hyAB : y ∈ A ∪ B := by
        simp only [fcNbrs, mem_filter] at hy
        split_ifs at hy
        · exact mem_union_left _ hy.2
        · exact mem_union_right _ hy.2
      set T1 := univ.filter fun s => y ∈ Q s
      set T2 := W.biUnion fun w => univ.filter fun s =>
        ∃ c, FCUsed B₀ Q w s c ∧ g w s c = y
      have hT2 : #T2 ≤ #W := by
        refine card_biUnion_le.trans ?_
        calc ∑ w ∈ W, #(univ.filter fun s => ∃ c, FCUsed B₀ Q w s c ∧ g w s c = y)
            ≤ ∑ _w ∈ W, 1 := sum_le_sum fun w hw => card_le_one.mpr fun s hs t ht => by
              simp only [mem_filter, mem_univ, true_and] at hs ht
              obtain ⟨c, hc, hcy⟩ := hs
              obtain ⟨c', hc', hcy'⟩ := ht
              exact (hg.inj_used w hw s c t c' hc hc' (hcy.trans hcy'.symm)).1
          _ = #W := by simp
      calc #((fcSlots B₀ Q v).filter fun x =>
            (if v ∈ A₀ then clsA x.1 else clsB x.1) = none ∧ y ∈ X x)
          ≤ #((T1 ∪ T2) ×ˢ (univ : Finset Bool)) := card_le_card fun x hx => by
            simp only [mem_filter, hXdef, mem_union, hPdef, mem_image, mem_filter,
              mem_product] at hx
            refine mem_product.mpr ⟨?_, mem_univ _⟩
            rcases hx.2.2 with h | ⟨⟨w, c⟩, ⟨⟨hw, -⟩, hu⟩, hgy⟩
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
            · exact mem_union_right _ (mem_biUnion.mpr ⟨w, hw, mem_filter.mpr
                ⟨mem_univ _, c, hu, hgy⟩⟩)
        _ ≤ 2 * (c₀ + #(A₀ ∪ B₀)) := by
            rw [card_product, card_univ, Fintype.card_bool]
            have := (card_union_le T1 T2).trans (add_le_add (hc₀ y hyAB) hT2)
            omega
    obtain ⟨p, hpmem, hploc, hpinj, hponto⟩ := exists_slot_choice (fcSlots B₀ Q v)
      (fcNbrs Gs A A₀ B v) X (fun x => if v ∈ A₀ then clsA x.1 else clsB x.1)
      (if v ∈ A₀ then CA else CB) (by split_ifs; exacts [hCA, hCB]) d (hcount v hv)
      hXc (fun i => by have := hloc v hv i; split_ifs at this ⊢ <;> simpa using this) hYc
      (hpool v hv)
    have hslot : ∀ s c, FCUsed B₀ Q v s c → (s, c) ∈ fcSlots B₀ Q v := fun s c h =>
      mem_filter.mpr ⟨mem_univ _, h⟩
    have hpR : ∀ s c, FCUsed B₀ Q v s c → p (s, c) ∈ fcNbrs Gs A A₀ B v := fun s c h =>
      (hpmem _ (hslot s c h)).1
    have hpX : ∀ s c, FCUsed B₀ Q v s c → p (s, c) ∉ Q s ∧ p (s, c) ∉ P s := fun s c h => by
      have := (hpmem _ (hslot s c h)).2
      simp only [hXdef, mem_union, not_or] at this
      exact this
    refine ⟨fun w s c => if w = v then p (s, c) else g w s c, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro w hw s c hu
      rcases mem_insert.mp hw with rfl | hw
      · simp only [↓reduceIte]
        have := hpR s c hu
        simp only [fcNbrs, mem_filter, SimpleGraph.mem_neighborFinset] at this
        exact this.1
      · simp only [show w ≠ v from fun h => hvW (h ▸ hw), ↓reduceIte]
        exact hg.adj w hw s c hu
    · intro w hw s c hu
      rcases mem_insert.mp hw with rfl | hw
      · simp only [↓reduceIte]
        have := hpR s c hu
        simp only [fcNbrs, mem_filter] at this
        exact this.2
      · simp only [show w ≠ v from fun h => hvW (h ▸ hw), ↓reduceIte]
        exact hg.side w hw s c hu
    · intro w hw s c hu i hi
      rcases mem_insert.mp hw with rfl | hw
      · simp only [↓reduceIte]
        have := hploc _ (hslot s c hu) i hi
        split_ifs at this ⊢ <;> exact this
      · simp only [show w ≠ v from fun h => hvW (h ▸ hw), ↓reduceIte]
        exact hg.loc w hw s c hu i hi
    · intro w hw s c hu
      rcases mem_insert.mp hw with rfl | hw
      · simp only [↓reduceIte]; exact (hpX s c hu).1
      · simp only [show w ≠ v from fun h => hvW (h ▸ hw), ↓reduceIte]
        exact hg.notQ w hw s c hu
    · intro s w hw w' hw' c c' hu hu' heq
      have hold : ∀ w ∈ W, ∀ c', FCUsed B₀ Q w s c' → ∀ c, FCUsed B₀ Q v s c →
          p (s, c) ≠ g w s c' := by
        intro w hw c' hu' c hu h
        apply (hpX s c hu).2
        rw [h]
        exact mem_image.mpr ⟨(w, c'), mem_filter.mpr ⟨mem_product.mpr ⟨hw, mem_univ _⟩, hu'⟩,
          rfl⟩
      rcases mem_insert.mp hw with rfl | hwW <;> rcases mem_insert.mp hw' with rfl | hwW'
      · simp only [↓reduceIte] at heq
        exact ⟨rfl, (Prod.ext_iff.mp (hpinj (hslot s c hu) (hslot s c' hu') heq)).2⟩
      · simp only [show w' ≠ w from fun h => hvW (h ▸ hwW'), ↓reduceIte] at heq
        exact absurd heq (hold w' hwW' c' hu' c hu)
      · simp only [show w ≠ w' from fun h => hvW (h ▸ hwW), ↓reduceIte] at heq
        exact absurd heq.symm (hold w hwW c hu c' hu')
      · simp only [show w ≠ v from fun h => hvW (h ▸ hwW),
          show w' ≠ v from fun h => hvW (h ▸ hwW'), ↓reduceIte] at heq
        exact hg.inj_s s w hwW w' hwW' c c' hu hu' heq
    · intro w hw s c t c' hu hu' heq
      rcases mem_insert.mp hw with rfl | hw
      · simp only [↓reduceIte] at heq
        have := hpinj (hslot s c hu) (hslot t c' hu') heq
        exact ⟨(Prod.ext_iff.mp this).1, (Prod.ext_iff.mp this).2⟩
      · simp only [show w ≠ v from fun h => hvW (h ▸ hw), ↓reduceIte] at heq
        exact hg.inj_used w hw s c t c' hu hu' heq
    · intro w hw x hx hxO
      rcases mem_insert.mp hw with rfl | hw
      · obtain ⟨⟨s, c⟩, hsc, rfl⟩ := hponto x (by
          simp only [fcNbrs, mem_filter, SimpleGraph.mem_neighborFinset]; exact ⟨hx, hxO⟩)
        exact ⟨s, c, (mem_filter.mp hsc).2, by simp⟩
      · obtain ⟨s, c, hu, hgx⟩ := hg.onto w hw x hx hxO
        exact ⟨s, c, hu, by simp [show w ≠ v from fun h => hvW (h ▸ hw), hgx]⟩

end CKLOT
