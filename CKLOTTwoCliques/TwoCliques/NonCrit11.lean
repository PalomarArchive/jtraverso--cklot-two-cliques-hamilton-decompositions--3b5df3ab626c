/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.NonCrit10

/-!
# The Hall step of Lemma 3.2.5 (CKLOT, §3.2.4)

* `edgeDeg_eq_card_nbrs`: the degree of `w` in the pair set of a candidate equals the number of
  its neighbours along the paths;
* `card_slotSet`: the slots of `w` over all candidates number `2N - Σ_t d_{F_t}(w)`;
* `asg325_insert`: processing one more vertex `w ∈ V₀` by Hall's theorem.
-/

@[expose] public section

namespace CKLOT

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem edgeDeg_eq_card_nbrs {S T : Finset V} (hST : Disjoint S T) {E : Finset (V × V)}
    (hE : ∀ p ∈ E, p.1 ∈ S ∧ p.2 ∈ T) {F : ExcCand V}
    (hFE : ∀ e, (∃ l ∈ F.paths, e ∈ pathEdges l) ↔ ∃ p ∈ E, e = s(p.1, p.2)) (w : V) :
    edgeDeg E w = #(univ.filter fun x => ∃ l ∈ F.paths, s(w, x) ∈ pathEdges l) := by
  apply le_antisymm
  · refine edgeDeg_le_card_nbrs hST hE
      (fun w => univ.filter fun x => ∃ l ∈ F.paths, s(w, x) ∈ pathEdges l) w ?_
    intro p hp hpw
    simp only [mem_filter, mem_univ, true_and]
    refine (hFE _).mpr ⟨p, hp, ?_⟩
    unfold otherEnd'
    split_ifs with h
    · rw [h]
    · rw [hpw.resolve_left h, Sym2.eq_swap]
  · unfold edgeDeg
    calc #(univ.filter fun x => ∃ l ∈ F.paths, s(w, x) ∈ pathEdges l)
        ≤ #((E.filter fun p => p.1 = w ∨ p.2 = w).image (otherEnd' w)) := by
          refine card_le_card fun x hx => ?_
          simp only [mem_filter, mem_univ, true_and] at hx
          obtain ⟨p, hp, he⟩ := (hFE _).mp hx
          refine mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, ?_⟩, ?_⟩
          · rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨h2, -⟩
            · exact Or.inl h1.symm
            · exact Or.inr h2.symm
          · unfold otherEnd'
            rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [if_pos h1.symm, h2]
            · by_cases h : p.1 = w
              · have h12 : p.1 = p.2 := h.trans h1
                exact absurd (h12 ▸ (hE p hp).1 : p.2 ∈ S)
                  (disjoint_left.mp hST.symm (hE p hp).2)
              · rw [if_neg h, h2]
      _ ≤ _ := card_image_le


/-- **The Hall step of Lemma 3.2.5.** One more vertex `w ∈ V₀`: its `R`-edges are matched to its
slots so that the new end avoids the candidate and the new ends of the earlier vertices. -/
theorem asg325_insert {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀) {ε₀ : ℝ} {n : ℕ}
    {N c₁ c₂ : ℕ} {F : ℕ → ExcCand V} {E : ℕ → Finset (V × V)} {R : Finset (V × V)}
    (hF : ∀ t < N, IsESC A A₀ B B₀ ε₀ n (F t))
    (hE : ∀ t < N, ∀ p ∈ E t, p.1 ∈ A ∪ A₀ ∧ p.2 ∈ B ∪ B₀)
    (hFE : ∀ t < N, ∀ e, (∃ l ∈ (F t).paths, e ∈ pathEdges l) ↔ ∃ p ∈ E t, e = s(p.1, p.2))
    (hch : ∀ t < N, ∀ l ∈ (F t).paths, l.IsChain fun u v => (u, v) ∈ E t ∨ (v, u) ∈ E t)
    (hR : ∀ q ∈ R, (q.1 ∈ A₀ ∧ q.2 ∈ A) ∨ (q.1 ∈ B₀ ∧ q.2 ∈ B))
    (hclu : ∀ x ∈ A ∪ B, #(R.filter fun q => q.2 = x) + ∑ t ∈ range N, edgeDeg (E t) x ≤ c₁)
    (hc₂ : ∀ t < N, #((F t).verts.toFinset.filter (· ∈ A ∪ B)) ≤ c₂)
    {S : Finset V} {φ : V → ℕ → Bool → V} (hS : IsAsg325 A₀ B₀ N F R S φ) (hSV : S ⊆ A₀ ∪ B₀)
    {w : V} (hw : w ∈ A₀ ∪ B₀) (hwS : w ∉ S)
    (hdeg0 : #(R.filter fun q => q.1 = w) + ∑ t ∈ range N, edgeDeg (E t) w = 2 * N)
    (hm : 2 * c₁ + (c₂ + 2 * #(A₀ ∪ B₀)) < #(R.filter fun q => q.1 = w)) :
    ∃ φ' : V → ℕ → Bool → V, IsAsg325 A₀ B₀ N F R (insert w S) φ' := by
  classical
  set V₀ := A₀ ∪ B₀ with hV₀
  have hST := hP.ST
  have hRcl : ∀ q ∈ R, q.2 ∈ A ∪ B := fun q hq => by
    rcases hR q hq with h | h
    · exact mem_union_left _ h.2
    · exact mem_union_right _ h.2
  have hclV : ∀ x ∈ A ∪ B, x ∉ V₀ := fun x hx hx0 => by
    rcases mem_union.mp hx with h | h
    · exact (hP.V₀_not_cluster hx0).1 h
    · exact (hP.V₀_not_cluster hx0).2 h
  set Sl := ((range N) ×ˢ (univ : Finset Bool)).filter fun q => (F q.1).Slot V₀ w q.2
    with hSldef
  set T := (R.filter fun q => q.1 = w).image Prod.snd with hTdef
  have hTcard : #T = #(R.filter fun q => q.1 = w) := by
    refine card_image_of_injOn fun q hq q' hq' h => ?_
    have a := (mem_filter.mp hq).2
    have b := (mem_filter.mp hq').2
    exact Prod.ext (a.trans b.symm) h
  have hSlcard : #Sl = #(R.filter fun q => q.1 = w) := by
    rw [hSldef, card_slots N (fun t b => (F t).Slot V₀ w b)]
    have h1 : ∀ t ∈ range N, #(univ.filter fun b => (F t).Slot V₀ w b) + edgeDeg (E t) w = 2 := by
      intro t ht
      have ht' := mem_range.mp ht
      rw [edgeDeg_eq_card_nbrs hST (hE t ht') (hFE t ht'), add_comm]
      exact ExcCand.card_nbrs_add_slots (hF t ht').nodup (hF t ht').cover hw
    have h2 := sum_congr rfl h1
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at h2
    omega
  -- the allowed pairs
  let ok : ℕ × Bool → V → Prop := fun q x => x ∉ (F q.1).verts ∧
    ∀ w' ∈ S, ∀ b', (F q.1).Slot V₀ w' b' → φ w' q.1 b' ≠ x
  have hokS : ∀ q ∈ Sl, #(T.filter fun x => ¬ ok q x) ≤ c₂ + 2 * #V₀ := by
    intro q hq
    have hqN : q.1 < N := mem_range.mp (mem_product.mp (mem_filter.mp hq).1).1
    have hsub : T.filter (fun x => ¬ ok q x) ⊆
        ((F q.1).verts.toFinset.filter (· ∈ A ∪ B)) ∪
          (S ×ˢ (univ : Finset Bool)).image fun p => φ p.1 q.1 p.2 := by
      intro x hx
      obtain ⟨hxT, hnok⟩ := mem_filter.mp hx
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hxT
      have hrcl := hRcl r (mem_filter.mp hr).1
      simp only [ok, not_and_or, not_not, not_forall] at hnok
      rcases hnok with h | ⟨w', hw', b', hsl, h⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨List.mem_toFinset.mpr h, hrcl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨(w', b'), mem_product.mpr ⟨hw', mem_univ _⟩, h⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : #((S ×ˢ (univ : Finset Bool)).image fun p => φ p.1 q.1 p.2) ≤ 2 * #V₀ := by
      refine card_image_le.trans ?_
      rw [card_product, card_univ, Fintype.card_bool]
      have := card_le_card hSV
      omega
    have h3 := hc₂ q.1 hqN
    omega
  have hokT : ∀ x ∈ T, #(Sl.filter fun q => ¬ ok q x) ≤ 2 * c₁ := by
    intro x hxT
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hxT
    have hrcl := hRcl r (mem_filter.mp hr).1
    set x := r.2 with hx
    set T1 := (range N).filter fun t => x ∈ (F t).verts with hT1
    set T2 := (range N).filter fun t => ∃ w' ∈ S, ∃ b', (F t).Slot V₀ w' b' ∧ φ w' t b' = x
      with hT2
    have hsub : Sl.filter (fun q => ¬ ok q x) ⊆ (T1 ∪ T2) ×ˢ (univ : Finset Bool) := by
      intro q hq
      obtain ⟨hqSl, hnok⟩ := mem_filter.mp hq
      have hqN := (mem_product.mp (mem_filter.mp hqSl).1).1
      refine mem_product.mpr ⟨?_, mem_univ _⟩
      simp only [ok, not_and_or, not_not, not_forall] at hnok
      rcases hnok with h | ⟨w', hw', b', hsl, h⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨hqN, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hqN, w', hw', b', hsl, h⟩)
    have hT1c : #T1 ≤ ∑ t ∈ range N, edgeDeg (E t) x := by
      rw [hT1, card_filter]
      refine sum_le_sum fun t ht => ?_
      have ht' := mem_range.mp ht
      split_ifs with h
      · exact edgeDeg_pos_of_mem_verts (hF t ht').single (hF t ht').ne_nil (hch t ht') h
          (hclV x hrcl)
      · exact Nat.zero_le _
    have hT2c : #T2 ≤ #(R.filter fun q => q.2 = x) := by
      refine card_le_card_of_injOn (fun t => if h : ∃ w' ∈ S, ∃ b', (F t).Slot V₀ w' b' ∧
          φ w' t b' = x then (h.choose, x) else (x, x)) (fun t ht => ?_) (fun t ht t' ht' h => ?_)
      · have ht2 := (mem_filter.mp ht).2
        have htN := mem_range.mp (mem_filter.mp ht).1
        simp only [ht2, ↓reduceDIte]
        obtain ⟨hw', b', hsl, hφ⟩ := ht2.choose_spec
        have := hS.mem _ hw' t htN b' hsl
        rw [hφ] at this
        exact mem_filter.mpr ⟨this, rfl⟩
      · have h1 := (mem_filter.mp ht).2
        have h2 := (mem_filter.mp ht').2
        have hN1 := mem_range.mp (mem_filter.mp ht).1
        have hN2 := mem_range.mp (mem_filter.mp ht').1
        simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq, and_true] at h
        obtain ⟨hw1, b1, hsl1, hφ1⟩ := h1.choose_spec
        obtain ⟨hw2, b2, hsl2, hφ2⟩ := h2.choose_spec
        rw [h] at hw1 hsl1 hφ1
        exact (hS.inj _ hw2 t hN1 b1 t' hN2 b2 hsl1 hsl2 (hφ1.trans hφ2.symm)).1
    have h1 := (card_le_card hsub)
    rw [card_product, card_univ, Fintype.card_bool] at h1
    have h2 := card_union_le T1 T2
    have h3 := hclu x hrcl
    omega
  obtain ⟨ψ, hψ, hψinj, hψsurj⟩ := exists_perfect_of_mindeg Sl T ok (d₁ := 2 * c₁)
    (d₂ := c₂ + 2 * #V₀) (by rw [hSlcard, hTcard]) (by rw [hTcard]; omega) hokS hokT
  have hslot : ∀ t < N, ∀ b, (F t).Slot V₀ w b → (t, b) ∈ Sl := fun t ht b hb =>
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ht, mem_univ _⟩, hb⟩
  set φ' : V → ℕ → Bool → V := fun v t b => if v = w then ψ (t, b) else φ v t b with hφ'def
  have hφw : ∀ t b, φ' w t b = ψ (t, b) := fun t b => by
    simp only [hφ'def, eq_self_iff_true, ↓reduceIte]
  have hφS : ∀ v, v ≠ w → ∀ t b, φ' v t b = φ v t b := fun v h t b => by
    simp only [hφ'def, h, ↓reduceIte]
  have hvS : ∀ v ∈ S, v ≠ w := fun v hv h => hwS (h ▸ hv)
  refine ⟨φ', ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro v hv t ht b hb
    rcases mem_insert.mp hv with hvw | hv
    · rw [hvw] at hb ⊢
      rw [hφw]
      obtain ⟨r, hr, hr2⟩ := mem_image.mp (hψ _ (hslot t ht b hb)).1
      have := (mem_filter.mp hr)
      rw [← hr2, ← this.2]
      exact this.1
    · rw [hφS v (hvS v hv)]
      exact hS.mem v hv t ht b hb
  · intro v hv t ht b t' ht' b' hb hb' h
    rcases mem_insert.mp hv with hvw | hv
    · rw [hvw] at hb hb' h
      rw [hφw, hφw] at h
      have := hψinj (hslot t ht b hb) (hslot t' ht' b' hb') h
      exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩
    · rw [hφS v (hvS v hv), hφS v (hvS v hv)] at h
      exact hS.inj v hv t ht b t' ht' b' hb hb' h
  · intro v hv q hq hqv
    rcases mem_insert.mp hv with hvw | hv
    · rw [hvw] at hqv ⊢
      obtain ⟨⟨t, b⟩, htb, hψq⟩ := hψsurj q.2 (mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, hqv⟩, rfl⟩)
      obtain ⟨htb1, htb2⟩ := mem_filter.mp htb
      exact ⟨t, mem_range.mp (mem_product.mp htb1).1, b, htb2, by rw [hφw]; exact hψq⟩
    · obtain ⟨t, ht, b, hb, h⟩ := hS.surj v hv q hq hqv
      exact ⟨t, ht, b, hb, by rw [hφS v (hvS v hv)]; exact h⟩
  · intro v hv t ht b hb
    rcases mem_insert.mp hv with hvw | hv
    · rw [hvw] at hb ⊢
      rw [hφw]
      exact (hψ _ (hslot t ht b hb)).2.1
    · rw [hφS v (hvS v hv)]
      exact hS.out v hv t ht b hb
  · intro v hv v' hv' hvv t ht b b' hb hb'
    rcases mem_insert.mp hv with hvw | hv <;> rcases mem_insert.mp hv' with hvw' | hv'
    · exact absurd (hvw.trans hvw'.symm) hvv
    · rw [hvw] at hb ⊢
      rw [hφw, hφS v' (hvS v' hv')]
      exact fun h => (hψ _ (hslot t ht b hb)).2.2 v' hv' b' hb' h.symm
    · rw [hvw'] at hb' ⊢
      rw [hφw, hφS v (hvS v hv)]
      exact (hψ _ (hslot t ht b' hb')).2.2 v hv b hb
    · rw [hφS v (hvS v hv), hφS v' (hvS v' hv')]
      exact hS.sep v hv v' hv' hvv t ht b b' hb hb'

end CKLOT
