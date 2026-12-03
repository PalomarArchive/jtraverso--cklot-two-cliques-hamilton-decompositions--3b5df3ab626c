/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.FewCross6

/-!
# Assembling the decomposition of Lemma 2.7.5 from a plan

`fc_assembly`: a localized matching plan with room in every class (see `FewCross6`) extends to
a decomposition of `Gs` into `K² N₁` edge-disjoint exceptional systems, each a Hamilton
exceptional system with `ℓ = 1` or a matching exceptional system, the systems `(i, i', s)` with
`s < N₁ - L` being `(i, i')`-localized.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem card_le_four (a b c d : V) : #({a, b, c, d} : Finset V) ≤ 4 := by
  calc #({a, b, c, d} : Finset V) ≤ #({b, c, d} : Finset V) + 1 := card_insert_le _ _
    _ ≤ (#({c, d} : Finset V) + 1) + 1 := by gcongr; exact card_insert_le _ _
    _ ≤ ((#({d} : Finset V) + 1) + 1) + 1 := by gcongr; exact card_insert_le _ _
    _ = 4 := by simp

set_option maxHeartbeats 800000 in
/-- **Assembly.** See the module docstring; `c₀` bounds the cross-degrees of cluster vertices,
`a = 4 + 2|V₀|` the vertex sets of partial systems. -/
theorem fc_assembly (Gs : SimpleGraph V) [DecidableRel Gs.Adj] {K N₁ L : ℕ} {ε₀ : ℝ}
    {A A₀ B B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    (hAA₀ : Disjoint A A₀) (hAB : Disjoint A B) (hAB₀ : Disjoint A B₀) (hA₀B : Disjoint A₀ B)
    (hA₀B₀ : Disjoint A₀ B₀) (hBB₀ : Disjoint B B₀)
    (hAcl : ∀ i, Acl i ⊆ A) (hBcl : ∀ i, Bcl i ⊆ B)
    (hCA : Pairwise fun i j => Disjoint (Acl i) (Acl j))
    (hCB : Pairwise fun i j => Disjoint (Bcl i) (Bcl j))
    (hall : ∀ v, v ∈ A₀ ∪ A ∨ v ∈ B₀ ∪ B)
    (hnoA : ∀ u v, Gs.Adj u v → ¬ (u ∈ A ∧ v ∈ A)) (hnoB : ∀ u v, Gs.Adj u v → ¬ (u ∈ B ∧ v ∈ B))
    (hnoA₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ A₀ ∧ v ∈ A₀))
    (hnoB₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ B₀ ∧ v ∈ B₀))
    (hdeg : ∀ v ∈ A₀ ∪ B₀, Gs.degree v = 2 * (K * K * N₁))
    {E : Finset (Fin K × Fin K × Fin N₁)} {M : Fin K × Fin K × Fin N₁ → Bool → V × V}
    (hM : IsFCMatch Gs A A₀ B B₀ E M)
    (hMcov : ∀ a b, a ∈ A₀ ∪ A → b ∈ B₀ ∪ B → Gs.Adj a b → ∃ s ∈ E, ∃ c, M s c = (a, b))
    (hMloc : ∀ s ∈ E, (s.2.2 : ℕ) < N₁ - L → ∀ c,
      (M s c).1 ∈ A₀ ∪ Acl s.1 ∧ (M s c).2 ∈ B₀ ∪ Bcl s.2.1)
    {c₀ : ℕ} (hc₀ : ∀ y ∈ A ∪ B, #((Gs.neighborFinset y).filter fun x =>
      x ∈ (if y ∈ A₀ ∪ A then B₀ ∪ B else A₀ ∪ A)) ≤ c₀)
    (hbalA : ∀ v ∈ A₀, ∀ i, 2 * (K * (N₁ - L)) + (4 + 2 * #(A₀ ∪ B₀)) ≤
      neighboursIn Gs (Acl i) v + #(univ.filter fun s : Fin K × Fin K × Fin N₁ =>
        (s.1 = i ∧ (s.2.2 : ℕ) < N₁ - L) ∧ v ∈ fcVerts M E s))
    (hbalB : ∀ v ∈ B₀, ∀ i', 2 * (K * (N₁ - L)) + (4 + 2 * #(A₀ ∪ B₀)) ≤
      neighboursIn Gs (Bcl i') v + #(univ.filter fun s : Fin K × Fin K × Fin N₁ =>
        (s.2.1 = i' ∧ (s.2.2 : ℕ) < N₁ - L) ∧ v ∈ fcVerts M E s))
    (hpool : (4 + 2 * #(A₀ ∪ B₀)) + 2 * (c₀ + #(A₀ ∪ B₀)) ≤ K * K * L) (hLN : L ≤ N₁)
    (hsq : (2 : ℝ) ≤ √ε₀ * Fintype.card V) (d : V) :
    ∃ J : Fin K → Fin K → Fin N₁ → ExcSys V,
      (∀ i i' s, (IsHES A A₀ B B₀ ε₀ (Fintype.card V) (J i i' s) ∧ (J i i' s).ℓ = 1 ∧
          (J i i' s).HasTwoCross (A₀ ∪ A) (B₀ ∪ B)) ∨
        (IsMES A A₀ B B₀ (J i i' s) ∧ (J i i' s).HasNoCross (A₀ ∪ A) (B₀ ∪ B))) ∧
      (∀ i i' (s : Fin N₁), (s : ℕ) < N₁ - L → (J i i' s).IsLocalized A₀ B₀ (Acl i) (Bcl i')) ∧
      (∀ i i' s, ∀ q ∈ (J i i' s).paths, Link Gs.Adj q.src q.inner q.tgt) ∧
      (∀ i i' s j j' t, ∀ e ∈ (J i i' s).edges, e ∈ (J j j' t).edges →
        i = j ∧ i' = j' ∧ s = t) ∧
      (∀ u v, Gs.Adj u v → ∃ i i' s, s(u, v) ∈ (J i i' s).edges) := by
  classical
  set Q := fcVerts M E with hQ
  set clsA : (Fin K × Fin K × Fin N₁) → Option (Fin K) := fun s => if (s.2.2 : ℕ) < N₁ - L then some s.1 else none
    with hclsA
  set clsB : (Fin K × Fin K × Fin N₁) → Option (Fin K) := fun s => if (s.2.2 : ℕ) < N₁ - L then some s.2.1 else none
    with hclsB
  have hST : Disjoint (A₀ ∪ A) (B₀ ∪ B) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hA₀B₀, hA₀B⟩,
      disjoint_union_right.mpr ⟨hAB₀, hAB⟩⟩
  have hQ4 : ∀ s, #(Q s) ≤ 4 := by
    intro s
    simp only [hQ, fcVerts]
    split_ifs
    · exact card_le_four _ _ _ _
    · simp
  have hc₀' : ∀ y ∈ A ∪ B, #(univ.filter fun s => y ∈ Q s) ≤ c₀ := by
    intro y hy
    rw [hQ, card_cross_nbrs hST hM hMcov (hall y)]
    exact hc₀ y hy
  have hcardι : #(univ : Finset (Fin K × Fin K × Fin N₁)) = K * K * N₁ := by
    simp [Fintype.card_prod, Fintype.card_fin, mul_assoc]
  -- the neighbours of an exceptional vertex: own side and across
  have hnb : ∀ v ∈ A₀ ∪ B₀, #(fcNbrs Gs A A₀ B v) + #(univ.filter fun s => v ∈ Q s) =
      2 * (K * K * N₁) := by
    intro v hv
    have hvx : v ∈ A₀ ∪ A ∨ v ∈ B₀ ∪ B := by
      rcases mem_union.mp hv with h | h
      · exact Or.inl (mem_union_left _ h)
      · exact Or.inr (mem_union_left _ h)
    rw [hQ, card_cross_nbrs hST hM hMcov hvx, ← hdeg v hv, ← SimpleGraph.card_neighborFinset_eq_degree]
    unfold fcNbrs
    rw [← card_filter_add_card_filter_not (s := Gs.neighborFinset v)
      (fun x => x ∈ (if v ∈ A₀ then A else B))]
    congr 1
    refine congrArg card (filter_congr fun x hx => ?_)
    rw [SimpleGraph.mem_neighborFinset] at hx
    by_cases hvA : v ∈ A₀
    · have hvA' : v ∈ A₀ ∪ A := mem_union_left _ hvA
      have hxA₀ : x ∉ A₀ := fun h => hnoA₀ v x hx ⟨hvA, h⟩
      simp only [hvA, hvA', ↓reduceIte]
      constructor
      · intro hxB hxA
        exact disjoint_left.mp hST (mem_union_right _ hxA) hxB
      · intro hxA
        rcases hall x with h | h
        · exact absurd ((mem_union.mp h).resolve_left hxA₀) hxA
        · exact h
    · have hvB : v ∈ B₀ := (mem_union.mp hv).resolve_left hvA
      have hvA' : v ∉ A₀ ∪ A := fun h => disjoint_left.mp hST h (mem_union_left _ hvB)
      have hxB₀ : x ∉ B₀ := fun h => hnoB₀ v x hx ⟨hvB, h⟩
      simp only [hvA, hvA', ↓reduceIte]
      constructor
      · intro hxA hxB
        exact disjoint_left.mp hST hxA (mem_union_right _ hxB)
      · intro hxB
        rcases hall x with h | h
        · exact h
        · exact absurd ((mem_union.mp h).resolve_left hxB₀) hxB
  have hcount : ∀ v ∈ A₀ ∪ B₀, #(fcSlots B₀ Q v) = #(fcNbrs Gs A A₀ B v) := by
    intro v hv
    have h1 := card_slots_filter B₀ Q v (fun _ => True)
    have h3 : (fcSlots B₀ Q v).filter (fun _ => True) = fcSlots B₀ Q v := filter_true_of_mem
      fun _ _ => trivial
    have h4 : (univ : Finset (Fin K × Fin K × Fin N₁)).filter (fun _ => True) = univ :=
      filter_true_of_mem fun _ _ => trivial
    have h5 : (univ.filter fun s : Fin K × Fin K × Fin N₁ => True ∧ v ∈ Q s) =
        univ.filter fun s => v ∈ Q s := by simp only [true_and]
    rw [h3, h4, h5] at h1
    have h2 := hnb v hv
    omega
  have hclsA_iff : ∀ s i, clsA s = some i ↔ s.1 = i ∧ (s.2.2 : ℕ) < N₁ - L := by
    intro s i
    simp only [hclsA]
    split_ifs with h <;> simp [h]
  have hclsB_iff : ∀ s i, clsB s = some i ↔ s.2.1 = i ∧ (s.2.2 : ℕ) < N₁ - L := by
    intro s i
    simp only [hclsB]
    split_ifs with h <;> simp [h]
  have hnone : ∀ v s, (if v ∈ A₀ then clsA s else clsB s) = none ↔ ¬ (s.2.2 : ℕ) < N₁ - L := by
    intro v s
    split_ifs <;> simp only [hclsA, hclsB] <;> split_ifs with h <;> simp [h]
  have hloc : ∀ v ∈ A₀ ∪ B₀, ∀ i,
      #((fcSlots B₀ Q v).filter fun x => (if v ∈ A₀ then clsA x.1 else clsB x.1) = some i) +
        (4 + 2 * #(A₀ ∪ B₀)) ≤
        #(fcNbrs Gs A A₀ B v ∩ (if v ∈ A₀ then Acl i else Bcl i)) := by
    intro v hv i
    by_cases hvA : v ∈ A₀
    · simp only [hvA, ↓reduceIte]
      have hset : (fcSlots B₀ Q v).filter (fun x => clsA x.1 = some i) =
          (fcSlots B₀ Q v).filter fun x => x.1.1 = i ∧ (x.1.2.2 : ℕ) < N₁ - L :=
        filter_congr fun x _ => hclsA_iff x.1 i
      have h1 := card_slots_filter B₀ Q v (fun s : (Fin K × Fin K × Fin N₁) => s.1 = i ∧ (s.2.2 : ℕ) < N₁ - L)
      rw [card_fst_lt i (Nat.sub_le N₁ L)] at h1
      have h2 := hbalA v hvA i
      have h3 : fcNbrs Gs A A₀ B v ∩ Acl i = (Gs.neighborFinset v).filter (· ∈ Acl i) := by
        ext x
        simp only [fcNbrs, hvA, ↓reduceIte, mem_inter, mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hAcl i h.2⟩, h.2⟩⟩
      rw [hset, h3]
      unfold neighboursIn at h2
      omega
    · simp only [hvA, ↓reduceIte]
      have hvB : v ∈ B₀ := (mem_union.mp hv).resolve_left hvA
      have hset : (fcSlots B₀ Q v).filter (fun x => clsB x.1 = some i) =
          (fcSlots B₀ Q v).filter fun x => x.1.2.1 = i ∧ (x.1.2.2 : ℕ) < N₁ - L :=
        filter_congr fun x _ => hclsB_iff x.1 i
      have h1 := card_slots_filter B₀ Q v (fun s : (Fin K × Fin K × Fin N₁) => s.2.1 = i ∧ (s.2.2 : ℕ) < N₁ - L)
      rw [card_snd_lt i (Nat.sub_le N₁ L)] at h1
      have h2 := hbalB v hvB i
      have h3 : fcNbrs Gs A A₀ B v ∩ Bcl i = (Gs.neighborFinset v).filter (· ∈ Bcl i) := by
        ext x
        simp only [fcNbrs, hvA, ↓reduceIte, mem_inter, mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hBcl i h.2⟩, h.2⟩⟩
      rw [hset, h3]
      unfold neighboursIn at h2
      omega
  have hpool' : ∀ v ∈ A₀ ∪ B₀, (4 + 2 * #(A₀ ∪ B₀)) + 2 * (c₀ + #(A₀ ∪ B₀)) ≤
      #((fcSlots B₀ Q v).filter fun x => (if v ∈ A₀ then clsA x.1 else clsB x.1) = none) := by
    intro v _
    have hset : (fcSlots B₀ Q v).filter
        (fun x => (if v ∈ A₀ then clsA x.1 else clsB x.1) = none) =
        (fcSlots B₀ Q v).filter fun x => ¬ (x.1.2.2 : ℕ) < N₁ - L :=
      filter_congr fun x _ => hnone v x.1
    have h1 := card_slots_filter B₀ Q v (fun s : (Fin K × Fin K × Fin N₁) => ¬ (s.2.2 : ℕ) < N₁ - L)
    rw [card_ge (Nat.sub_le N₁ L)] at h1
    have h2 : #(univ.filter fun s : (Fin K × Fin K × Fin N₁) => ¬ (s.2.2 : ℕ) < N₁ - L ∧ v ∈ Q s) ≤
        #(univ.filter fun s : (Fin K × Fin K × Fin N₁) => ¬ (s.2.2 : ℕ) < N₁ - L) :=
      card_le_card fun x hx => by
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact hx.1
    rw [card_ge (Nat.sub_le N₁ L)] at h2
    rw [hset]
    have : N₁ - (N₁ - L) = L := by omega
    rw [this] at h1 h2
    omega
  obtain ⟨g, hg⟩ := exists_fcAsg Gs Q clsA clsB Acl Bcl hCA hCB d hQ4 hc₀' hcount hloc hpool'
  obtain ⟨hHES, hMES, hlink, hdisj, hMe, hge, hverts⟩ :=
    fcSys_spec Gs hAA₀ hAB hAB₀ hA₀B hA₀B₀ hBB₀ hM hg hsq
  refine ⟨fun i i' s => fcSys M E A₀ B₀ g (i, i', s), fun i i' s => ?_, fun i i' s hs => ?_,
    fun i i' s => hlink _, fun i i' s j j' t e he he' => ?_, fun u v huv => ?_⟩
  · -- a pick edge is not an `A'B'`-edge
    have hnopick : ∀ t : Fin K × Fin K × Fin N₁, ∀ a ∈ A₀ ∪ A, ∀ b ∈ B₀ ∪ B, ∀ w ∈ A₀ ∪ B₀,
        ∀ c, FCUsed B₀ Q w t c → s(a, b) ≠ s(w, g w t c) := by
      intro t a ha b hb w hw c hu h
      have hgs := hg.side w hw t c hu
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> by_cases hwA : w ∈ A₀
      · simp only [hwA, ↓reduceIte] at hgs
        exact disjoint_left.mp hST (mem_union_right _ hgs) (h2 ▸ hb)
      · have hwB : w ∈ B₀ := (mem_union.mp hw).resolve_left hwA
        exact disjoint_left.mp hST (h1 ▸ ha) (mem_union_left _ hwB)
      · exact disjoint_left.mp hST (mem_union_left _ hwA) (h2 ▸ hb)
      · simp only [hwA, ↓reduceIte] at hgs
        exact disjoint_left.mp hST (h1 ▸ ha) (mem_union_right _ hgs)
    have hMm : ∀ s ∈ E, ∀ c, (M s c).1 ∈ A₀ ∪ A ∧ (M s c).2 ∈ B₀ ∪ B := fun s hs c =>
      ⟨(hM.mem s hs c).1, (hM.mem s hs c).2.1⟩
    have hed := fcSys_edges hST hMm g (i, i', s)
    by_cases hsE : (i, i', s) ∈ E
    · refine Or.inl ⟨(hHES _ hsE).1, (hHES _ hsE).2, M (i, i', s) false, M (i, i', s) true,
        fun h => hM.ne₁ _ hsE (by rw [h]), (hMm _ hsE false).1, (hMm _ hsE false).2,
        (hMm _ hsE true).1, (hMm _ hsE true).2, hMe _ hsE false, hMe _ hsE true,
        fun a ha b hb hab => ?_⟩
      rcases hed _ hab with ⟨-, c, h⟩ | ⟨w, hw, c, hu, h⟩
      · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · cases c
          · exact Or.inl (Prod.ext h1 h2)
          · exact Or.inr (Prod.ext h1 h2)
        · exact absurd (h1 ▸ (hMm _ hsE c).2) (disjoint_left.mp hST ha)
      · exact absurd h (hnopick _ a ha b hb w hw c hu)
    · refine Or.inr ⟨hMES _ hsE, fun a ha b hb hab => ?_⟩
      rcases hed _ hab with ⟨h, -⟩ | ⟨w, hw, c, hu, h⟩
      · exact hsE h
      · exact hnopick _ a ha b hb w hw c hu h
  · intro x hx
    rcases hverts _ x hx with h | h | ⟨w, hw, c, hu, rfl⟩
    · rcases mem_union.mp h with h | h
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
    · have hQs : x ∈ fcVerts M E (i, i', s) := h
      have hA' : ∀ y, y ∈ A₀ ∪ Acl i → y ∈ A₀ ∪ B₀ ∪ Acl i ∪ Bcl i' := fun y hy => by
        rcases mem_union.mp hy with h | h
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
        · exact mem_union_left _ (mem_union_right _ h)
      have hB' : ∀ y, y ∈ B₀ ∪ Bcl i' → y ∈ A₀ ∪ B₀ ∪ Acl i ∪ Bcl i' := fun y hy => by
        rcases mem_union.mp hy with h | h
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
        · exact mem_union_right _ h
      unfold fcVerts at hQs
      split_ifs at hQs with hsE
      · have h1 := hMloc _ hsE hs false
        have h2 := hMloc _ hsE hs true
        simp only [mem_insert, mem_singleton] at hQs
        rcases hQs with rfl | rfl | rfl | rfl
        exacts [hA' _ h1.1, hB' _ h1.2, hA' _ h2.1, hB' _ h2.2]
      · exact absurd hQs (notMem_empty x)
    · have hl := hg.loc w hw _ c hu
      by_cases hwA : w ∈ A₀
      · have := hl i (by rw [if_pos hwA, hclsA_iff]; exact ⟨rfl, hs⟩)
        rw [if_pos hwA] at this
        exact mem_union_left _ (mem_union_right _ this)
      · have := hl i' (by rw [if_neg hwA, hclsB_iff]; exact ⟨rfl, hs⟩)
        rw [if_neg hwA] at this
        exact mem_union_right _ this
  · have := hdisj _ _ e he he'
    simp only [Prod.mk.injEq] at this
    exact this
  · -- coverage
    have hpick : ∀ w x, Gs.Adj w x → w ∈ A₀ ∪ B₀ → x ∈ (if w ∈ A₀ then A else B) →
        ∃ i i' s, s(w, x) ∈ (fcSys M E A₀ B₀ g (i, i', s)).edges := by
      intro w x hwx hw hx
      obtain ⟨s, c, hu, rfl⟩ := hg.onto w hw x hwx hx
      exact ⟨s.1, s.2.1, s.2.2, hge w hw s c hu⟩
    rcases hall u with hu | hu <;> rcases hall v with hv | hv
    · -- both in `A'`: one of them in `A₀`, the other in `A`
      rcases mem_union.mp hu with hu' | hu' <;> rcases mem_union.mp hv with hv' | hv'
      · exact absurd ⟨hu', hv'⟩ (hnoA₀ u v huv)
      · exact hpick u v huv (mem_union_left _ hu') (by simp [hu', hv'])
      · obtain ⟨i, i', s, h⟩ := hpick v u huv.symm (mem_union_left _ hv') (by simp [hv', hu'])
        exact ⟨i, i', s, Sym2.eq_swap ▸ h⟩
      · exact absurd ⟨hu', hv'⟩ (hnoA u v huv)
    · obtain ⟨s, hsE, c, hc⟩ := hMcov u v hu hv huv
      exact ⟨s.1, s.2.1, s.2.2, by simpa [hc] using hMe s hsE c⟩
    · obtain ⟨s, hsE, c, hc⟩ := hMcov v u hv hu huv.symm
      refine ⟨s.1, s.2.1, s.2.2, ?_⟩
      have := hMe s hsE c
      rw [hc, Sym2.eq_swap] at this
      simpa using this
    · rcases mem_union.mp hu with hu' | hu' <;> rcases mem_union.mp hv with hv' | hv'
      · exact absurd ⟨hu', hv'⟩ (hnoB₀ u v huv)
      · have huA : u ∉ A₀ := fun h => disjoint_left.mp hA₀B₀ h hu'
        exact hpick u v huv (mem_union_right _ hu') (by simp [huA, hv'])
      · have hvA : v ∉ A₀ := fun h => disjoint_left.mp hA₀B₀ h hv'
        obtain ⟨i, i', s, h⟩ := hpick v u huv.symm (mem_union_right _ hv') (by simp [hvA, hu'])
        exact ⟨i, i', s, Sym2.eq_swap ▸ h⟩
      · exact absurd ⟨hu', hv'⟩ (hnoB u v huv)

end CKLOT
