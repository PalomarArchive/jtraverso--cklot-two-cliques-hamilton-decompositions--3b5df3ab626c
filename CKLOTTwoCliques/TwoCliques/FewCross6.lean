/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.FewCross5
public import CKLOTTwoCliques.TwoCliques.Slices

/-!
# From a localized matching plan to the decomposition of Lemma 2.7.5

The systems are indexed by `(i, i', s) ∈ [K] × [K] × [N₁]`; the system `(i, i', s)` is
*localized* if `s < N₁ - L` (then it has to be an `(i, i')`-system) and belongs to the *pool*
otherwise. A *plan* consists of matchings `M` of size two (`IsFCMatch`) for the systems in `E`
which cover all `A'B'`-edges of `Gs`, localized matchings for localized systems, and enough room
in every class (`hbalA`, `hbalB`). Then `fc_assembly` extends the plan (picks `exists_fcAsg`,
systems `fcSys_spec`) to a decomposition of `Gs` into exceptional systems as in Lemma 2.7.5.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem card_used_bool (B₀ : Finset V) (Q : ι → Finset V) (v : V) (s : ι) :
    #(univ.filter fun c : Bool => FCUsed B₀ Q v s c) = if v ∈ Q s then 1 else 2 := by
  by_cases h : v ∈ Q s
  · simp only [FCUsed, h, not_true_eq_false, false_or, ↓reduceIte]
    rw [filter_eq' univ (decide (v ∈ B₀))]
    simp only [mem_univ, ↓reduceIte, card_singleton]
  · simp [FCUsed, h]

/-- Counting the slots at `v` of the systems with property `P`. -/
theorem card_slots_filter (B₀ : Finset V) (Q : ι → Finset V) (v : V) (P : ι → Prop)
    [DecidablePred P] :
    #((fcSlots B₀ Q v).filter fun x => P x.1) + #(univ.filter fun s => P s ∧ v ∈ Q s) =
      2 * #(univ.filter P) := by
  have hset : (fcSlots B₀ Q v).filter (fun x => P x.1) =
      ((univ.filter P) ×ˢ (univ : Finset Bool)).filter fun x => FCUsed B₀ Q v x.1 x.2 := by
    ext x
    simp only [fcSlots, mem_filter, mem_univ, true_and, mem_product, and_true]
    tauto
  have h1 : #((fcSlots B₀ Q v).filter fun x => P x.1) =
      ∑ s ∈ univ.filter P, (if v ∈ Q s then 1 else 2) := by
    rw [hset, card_filter, sum_product]
    refine sum_congr rfl fun s _ => ?_
    rw [← card_used_bool B₀ Q v s, card_filter]
  have h2 : #(univ.filter fun s => P s ∧ v ∈ Q s) =
      ∑ s ∈ univ.filter P, (if v ∈ Q s then 1 else 0) := by
    rw [← filter_filter, card_filter]
  rw [h1, h2, ← sum_add_distrib]
  rw [show (2 * #(univ.filter P)) = ∑ _s ∈ univ.filter P, 2 by simp [mul_comm]]
  refine sum_congr rfl fun s _ => ?_
  split_ifs <;> rfl

/-- The number of systems `(i, i', s)` with first index `i` and `s < r`. -/
theorem card_fst_lt {K N : ℕ} (i : Fin K) {r : ℕ} (hr : r ≤ N) :
    #(univ.filter fun s : Fin K × Fin K × Fin N => s.1 = i ∧ (s.2.2 : ℕ) < r) = K * r := by
  have : (univ.filter fun s : Fin K × Fin K × Fin N => s.1 = i ∧ (s.2.2 : ℕ) < r) =
      {i} ×ˢ ((univ : Finset (Fin K)) ×ˢ (univ.filter fun t : Fin N => (t : ℕ) < r)) := by
    ext ⟨a, b, t⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton]
  rw [this, card_product, card_product, card_singleton, card_univ, Fintype.card_fin,
    card_filter_val_lt hr]
  ring

theorem card_snd_lt {K N : ℕ} (i' : Fin K) {r : ℕ} (hr : r ≤ N) :
    #(univ.filter fun s : Fin K × Fin K × Fin N => s.2.1 = i' ∧ (s.2.2 : ℕ) < r) = K * r := by
  have : (univ.filter fun s : Fin K × Fin K × Fin N => s.2.1 = i' ∧ (s.2.2 : ℕ) < r) =
      (univ : Finset (Fin K)) ×ˢ ({i'} ×ˢ (univ.filter fun t : Fin N => (t : ℕ) < r)) := by
    ext ⟨a, b, t⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton]
  rw [this, card_product, card_product, card_singleton, card_univ, Fintype.card_fin,
    card_filter_val_lt hr]
  ring

theorem card_ge {K N : ℕ} {r : ℕ} (hr : r ≤ N) :
    #(univ.filter fun s : Fin K × Fin K × Fin N => ¬ (s.2.2 : ℕ) < r) = K * K * (N - r) := by
  have : (univ.filter fun s : Fin K × Fin K × Fin N => ¬ (s.2.2 : ℕ) < r) =
      (univ : Finset (Fin K)) ×ˢ ((univ : Finset (Fin K)) ×ˢ
        (univ.filter fun t : Fin N => ¬ (t : ℕ) < r)) := by
    ext ⟨a, b, t⟩
    simp
  have h2 : #(univ.filter fun t : Fin N => ¬ (t : ℕ) < r) = N - r := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
      (fun t : Fin N => (t : ℕ) < r)
    rw [card_filter_val_lt hr, card_univ, Fintype.card_fin] at this
    omega
  rw [this, card_product, card_product, card_univ, Fintype.card_fin, h2]
  ring

/-- The cross-degree of an exceptional vertex is the number of matchings through it. -/
theorem card_cross_nbrs {Gs : SimpleGraph V} [DecidableRel Gs.Adj] {A A₀ B B₀ : Finset V}
    (hST : Disjoint (A₀ ∪ A) (B₀ ∪ B)) {E : Finset ι} {M : ι → Bool → V × V}
    (hM : IsFCMatch Gs A A₀ B B₀ E M)
    (hMcov : ∀ a b, a ∈ A₀ ∪ A → b ∈ B₀ ∪ B → Gs.Adj a b → ∃ s ∈ E, ∃ c, M s c = (a, b))
    {v : V} (hv : v ∈ A₀ ∪ A ∨ v ∈ B₀ ∪ B) :
    #(univ.filter fun s => v ∈ fcVerts M E s) =
      #((Gs.neighborFinset v).filter fun x => x ∈ (if v ∈ A₀ ∪ A then B₀ ∪ B else A₀ ∪ A)) := by
  classical
  have hQE : ∀ s, v ∈ fcVerts M E s → s ∈ E ∧ ∃ c, v = (M s c).1 ∨ v = (M s c).2 := by
    intro s hs
    simp only [fcVerts] at hs
    split_ifs at hs with hsE
    · simp only [mem_insert, mem_singleton] at hs
      refine ⟨hsE, ?_⟩
      rcases hs with h | h | h | h
      exacts [⟨false, Or.inl h⟩, ⟨false, Or.inr h⟩, ⟨true, Or.inl h⟩, ⟨true, Or.inr h⟩]
    · simp at hs
  set other : ι → V := fun s =>
    if (M s false).1 = v then (M s false).2 else if (M s false).2 = v then (M s false).1
    else if (M s true).1 = v then (M s true).2 else (M s true).1 with hother
  -- the edge of `s` at `v`
  have hedge : ∀ s, v ∈ fcVerts M E s → ∃ c, ((M s c).1 = v ∧ other s = (M s c).2) ∨
      ((M s c).2 = v ∧ other s = (M s c).1) := by
    intro s hs
    obtain ⟨hsE, c, h | h⟩ := hQE s hs
    · cases c
      · exact ⟨false, Or.inl ⟨h.symm, by simp only [hother, if_pos h.symm]⟩⟩
      · refine ⟨true, Or.inl ⟨h.symm, ?_⟩⟩
        have h1 : (M s false).1 ≠ v := fun h' => hM.ne₁ s hsE (h'.trans h)
        have h2 : (M s false).2 ≠ v := fun h' => disjoint_left.mp hST
          (h ▸ (hM.mem s hsE true).1) (h' ▸ (hM.mem s hsE false).2.1)
        simp only [hother, if_neg h1, if_neg h2, if_pos h.symm]
    · cases c
      · refine ⟨false, Or.inr ⟨h.symm, ?_⟩⟩
        have h1 : (M s false).1 ≠ v := fun h' => disjoint_left.mp hST
          (h' ▸ (hM.mem s hsE false).1) (h ▸ (hM.mem s hsE false).2.1)
        simp only [hother, if_neg h1, if_pos h.symm]
      · refine ⟨true, Or.inr ⟨h.symm, ?_⟩⟩
        have h1 : (M s false).1 ≠ v := fun h' => disjoint_left.mp hST
          (h' ▸ (hM.mem s hsE false).1) (h ▸ (hM.mem s hsE true).2.1)
        have h2 : (M s false).2 ≠ v := fun h' => hM.ne₂ s hsE (h'.trans h)
        have h3 : (M s true).1 ≠ v := fun h' => disjoint_left.mp hST
          (h' ▸ (hM.mem s hsE true).1) (h ▸ (hM.mem s hsE true).2.1)
        simp only [hother, if_neg h1, if_neg h2, if_neg h3]
  refine card_bij (fun s _ => other s) ?_ ?_ ?_
  · intro s hs
    rw [mem_filter] at hs
    obtain ⟨hsE, -⟩ := hQE s hs.2
    obtain ⟨c, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hedge s hs.2
    · have hm := hM.mem s hsE c
      rw [mem_filter, SimpleGraph.mem_neighborFinset, h2, ← h1]
      refine ⟨hm.2.2, ?_⟩
      simp [hm.1, hm.2.1]
    · have hm := hM.mem s hsE c
      rw [mem_filter, SimpleGraph.mem_neighborFinset, h2, ← h1]
      refine ⟨hm.2.2.symm, ?_⟩
      have : (M s c).2 ∉ A₀ ∪ A := fun h => disjoint_left.mp hST h hm.2.1
      simp [this, hm.1]
  · intro s hs t ht hst
    rw [mem_filter] at hs ht
    obtain ⟨hsE, -⟩ := hQE s hs.2
    obtain ⟨htE, -⟩ := hQE t ht.2
    obtain ⟨c, hc⟩ := hedge s hs.2
    obtain ⟨c', hc'⟩ := hedge t ht.2
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hc' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact (hM.inj s hsE t htE c c' (Prod.ext (h1.trans h1'.symm)
        (h2.symm.trans (hst.trans h2')))).1
    · exact absurd (h1.trans h1'.symm ▸ (hM.mem s hsE c).1)
        (disjoint_left.mp hST.symm (hM.mem t htE c').2.1)
    · exact absurd (h1'.trans h1.symm ▸ (hM.mem t htE c').1)
        (disjoint_left.mp hST.symm (hM.mem s hsE c).2.1)
    · exact (hM.inj s hsE t htE c c' (Prod.ext (h2.symm.trans (hst.trans h2'))
        (h1.trans h1'.symm))).1
  · intro x hx
    rw [mem_filter, SimpleGraph.mem_neighborFinset] at hx
    by_cases hvA : v ∈ A₀ ∪ A
    · simp only [hvA, ↓reduceIte] at hx
      obtain ⟨s, hsE, c, hc⟩ := hMcov v x hvA hx.2 hx.1
      have hvs : v ∈ fcVerts M E s := by
        have h1 : (M s c).1 = v := by rw [hc]
        simp only [fcVerts, hsE, ↓reduceIte]
        cases c <;> simp [← h1]
      refine ⟨s, mem_filter.mpr ⟨mem_univ _, hvs⟩, ?_⟩
      obtain ⟨c', hc'⟩ := hedge s hvs
      rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : c' = c := by
          by_contra hne
          have := hM.ne₁ s hsE
          cases c <;> cases c' <;> simp_all
        subst this
        rw [h2, hc]
      · exact absurd (h1 ▸ (hM.mem s hsE c').2.1) (disjoint_left.mp hST hvA)
    · simp only [hvA, ↓reduceIte] at hx
      have hvB : v ∈ B₀ ∪ B := hv.resolve_left hvA
      obtain ⟨s, hsE, c, hc⟩ := hMcov x v hx.2 hvB hx.1.symm
      have hvs : v ∈ fcVerts M E s := by
        have h1 : (M s c).2 = v := by rw [hc]
        simp only [fcVerts, hsE, ↓reduceIte]
        cases c <;> simp [← h1]
      refine ⟨s, mem_filter.mpr ⟨mem_univ _, hvs⟩, ?_⟩
      obtain ⟨c', hc'⟩ := hedge s hvs
      rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (h1 ▸ (hM.mem s hsE c').1) hvA
      · have : c' = c := by
          by_contra hne
          have := hM.ne₂ s hsE
          cases c <;> cases c' <;> simp_all
        subst this
        rw [h2, hc]

/-- `J` has exactly two `ST`-edges (`e_J(S, T) = 2`): `p` and `q`, oriented from `S` to `T`. -/
def ExcSys.HasTwoCross (J : ExcSys V) (S T : Finset V) : Prop :=
  ∃ p q : V × V, p ≠ q ∧ p.1 ∈ S ∧ p.2 ∈ T ∧ q.1 ∈ S ∧ q.2 ∈ T ∧ s(p.1, p.2) ∈ J.edges ∧
    s(q.1, q.2) ∈ J.edges ∧ ∀ a ∈ S, ∀ b ∈ T, s(a, b) ∈ J.edges → (a, b) = p ∨ (a, b) = q

/-- `J` has no `ST`-edge (`e_J(S, T) = 0`). -/
def ExcSys.HasNoCross (J : ExcSys V) (S T : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ T, s(a, b) ∉ J.edges

/-- The edges of the systems of §3.4: matching edges and used pick edges. -/
theorem fcSys_edges {A A₀ B B₀ : Finset V} (hST : Disjoint (A₀ ∪ A) (B₀ ∪ B)) {E : Finset ι}
    {M : ι → Bool → V × V} (hMm : ∀ s ∈ E, ∀ c, (M s c).1 ∈ A₀ ∪ A ∧ (M s c).2 ∈ B₀ ∪ B)
    (g : V → ι → Bool → V) (s : ι) :
    ∀ e ∈ (fcSys M E A₀ B₀ g s).edges, (s ∈ E ∧ ∃ c, e = s((M s c).1, (M s c).2)) ∨
      ∃ w ∈ A₀ ∪ B₀, ∃ c, FCUsed B₀ (fcVerts M E) w s c ∧ e = s(w, g w s c) := by
  intro e he
  have hne := fcCand_ne_nil M E A₀ B₀ s
  obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp he
  obtain ⟨p, hp, rfl⟩ := (fcCand M E A₀ B₀ s).mem_extend_paths (A₀ ∪ B₀) (fun v c => g v s c)
    hne hq
  rcases mem_fcCand_paths M E A₀ B₀ s hp with ⟨hsE, c, rfl⟩ | ⟨v, hv, hvQ, rfl⟩ |
      ⟨v, hv, hvQ, rfl⟩
  · have he' : e ∈ pathEdges (extList (A₀ ∪ B₀) (fun v c => g v s c)
        [(M s c).1, (M s c).2]) := he
    rcases mem_pathEdges_extList (fun h => absurd h (List.cons_ne_nil _ _)) he' with
      h | ⟨h0, rfl⟩ | ⟨h0, rfl⟩
    · simp only [pathEdges, List.mem_cons, List.not_mem_nil, or_false] at h
      exact Or.inl ⟨hsE, c, h⟩
    · have hB : (M s c).1 ∉ B₀ := fun h =>
        disjoint_left.mp hST (hMm s hsE c).1 (mem_union_left _ h)
      exact Or.inr ⟨_, h0, false, Or.inr (by simp [hB]), Sym2.eq_swap⟩
    · simp only [List.getLast_cons_cons, List.getLast_singleton] at h0 ⊢
      have hA : (M s c).2 ∉ A₀ := fun h =>
        disjoint_left.mp hST (mem_union_left _ h) (hMm s hsE c).2
      have hB : (M s c).2 ∈ B₀ := (mem_union.mp h0).resolve_left hA
      exact Or.inr ⟨_, h0, true, Or.inr (by simp [hB]), rfl⟩
  · have he' : e ∈ pathEdges (extList (A₀ ∪ B₀) (fun v c => g v s c) [v]) := he
    rcases mem_pathEdges_extList (fun _ => mem_union_left _ hv) he' with
      h | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp [pathEdges] at h
    · exact Or.inr ⟨v, mem_union_left _ hv, false, Or.inl hvQ, Sym2.eq_swap⟩
    · exact Or.inr ⟨v, mem_union_left _ hv, true, Or.inl hvQ, rfl⟩
  · have he' : e ∈ pathEdges (extList (A₀ ∪ B₀) (fun v c => g v s c) [v]) := he
    rcases mem_pathEdges_extList (fun _ => mem_union_right _ hv) he' with
      h | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp [pathEdges] at h
    · exact Or.inr ⟨v, mem_union_right _ hv, false, Or.inl hvQ, Sym2.eq_swap⟩
    · exact Or.inr ⟨v, mem_union_right _ hv, true, Or.inl hvQ, rfl⟩

end CKLOT
