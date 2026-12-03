/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.NonCrit9

/-!
# The remaining exceptional systems (CKLOT, Lemma 3.2.5)

Candidates `F t` (`t < N`) with edge sets `E t` and a set `R` of own-side pairs `(w, x)`
(`w ∈ A₀, x ∈ A` or `w ∈ B₀, x ∈ B`) such that every `w ∈ V₀` has `2N` edges in `R + Σ_t E t`
are turned into a decomposition of `R + Σ_t E t` into exceptional systems `J t` faithfully
extending `F t`: the vertices `w ∈ V₀` are processed one after the other, and the edges of `R` at
`w` are matched to the slots of `w` by Hall's theorem (`exists_perfect_of_mindeg`).

* `slot_edge_mem`: the new edge at a slot is an edge of the extension;
* `edgeDeg_pos_of_mem_verts`: cluster vertices of a candidate lie on one of its edges;
* `two_mul_ell_le_eCross`;
* `lemma_3_2_5` (**Lemma 3.2.5**).
-/

@[expose] public section

namespace CKLOT

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem slot_edge_mem {V₀ : Finset V} {g : V → Bool → V} {F : ExcCand V}
    (hne : ∀ p ∈ F.paths, p ≠ []) (hs : ∀ p ∈ F.paths, ∀ u m, p = u :: m → m = [] → u ∈ V₀)
    {w : V} {b : Bool} (hw : F.Slot V₀ w b) :
    s(w, g w b) ∈ (F.extend V₀ g hne).edges := by
  obtain ⟨hw0, p, hp, h⟩ := hw
  obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne p hp)
  refine ExcSys.mem_edges.mpr ⟨_, F.extend_mem_paths V₀ g hne hp, ?_⟩
  rw [extPath_head_tail_toList]
  simp only [extList]
  rw [extPath_toList (hs _ hp u m rfl)]
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp only [endPre, hw0, ↓reduceIte, List.singleton_append, List.cons_append, pathEdges]
    exact List.mem_cons.mpr (Or.inl Sym2.eq_swap)
  · rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at h
    subst h
    simp only [endPost, hw0, ↓reduceIte]
    obtain ⟨dl, z, hd, hz⟩ : ∃ dl z, u :: m = dl ++ [z] ∧
        (u :: m).getLast (List.cons_ne_nil _ _) = z :=
      ⟨_, _, (List.dropLast_append_getLast _).symm, rfl⟩
    rw [hz]
    rw [hd]
    simp only [List.append_assoc, List.singleton_append]
    refine mem_pathEdges_append_right _ (mem_pathEdges_append_right _ ?_)
    simp [pathEdges]

/-- A vertex of a candidate outside `V₀` lies on one of its pairs. -/
theorem edgeDeg_pos_of_mem_verts {V₀ : Finset V} {E : Finset (V × V)} {F : ExcCand V}
    (hsingle : ∀ p ∈ F.paths, ∀ v, p = [v] → v ∈ V₀) (hne : ∀ p ∈ F.paths, p ≠ [])
    (hch : ∀ l ∈ F.paths, l.IsChain fun u v => (u, v) ∈ E ∨ (v, u) ∈ E)
    {x : V} (hx : x ∈ F.verts) (hx0 : x ∉ V₀) : 0 < edgeDeg E x := by
  obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
  obtain ⟨a, r, rfl⟩ := List.exists_cons_of_ne_nil (hne l hl)
  cases r with
  | nil =>
    simp only [List.mem_singleton] at hxl
    subst hxl
    exact absurd (hsingle _ hl x rfl) hx0
  | cons b r =>
    obtain ⟨y, hy⟩ := exists_adj_of_mem_chain (hch _ hl) x hxl
    unfold edgeDeg
    refine card_pos.mpr ?_
    rcases hy with (h | h) | (h | h)
    · exact ⟨_, mem_filter.mpr ⟨h, Or.inl rfl⟩⟩
    · exact ⟨_, mem_filter.mpr ⟨h, Or.inr rfl⟩⟩
    · exact ⟨_, mem_filter.mpr ⟨h, Or.inr rfl⟩⟩
    · exact ⟨_, mem_filter.mpr ⟨h, Or.inl rfl⟩⟩

/-- `2ℓ ≤ e_F(A', B')` for an exceptional system candidate. -/
theorem two_mul_ell_le_eCross {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀) {ε₀ : ℝ} {n : ℕ}
    {F : ExcCand V} (hF : IsESC A A₀ B B₀ ε₀ n F) :
    2 * F.ℓ ≤ F.eCross (A ∪ A₀) (B ∪ B₀) := by
  have hST := hP.ST
  have hne := hF.ne_nil
  have hsub : ∀ p ∈ F.paths, ∀ v ∈ p, v ∈ A ∪ A₀ ∨ v ∈ B ∪ B₀ := by
    intro p hp v hv
    have := hF.sub p hp v hv
    simp only [mem_union] at this ⊢
    tauto
  have h1 : ∀ p ∈ F.paths, (∀ v ∈ p.head?, v ∈ A ∪ A₀) → (∀ v ∈ p.getLast?, v ∈ B ∪ B₀) →
      1 ≤ crossings (A ∪ A₀) (B ∪ B₀) p := by
    intro p hp hh hl
    obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne p hp)
    exact one_le_crossings hST m u (hh u rfl)
      (fun v hv => hsub _ hp v (List.mem_cons_of_mem _ hv)) hl
  simp only [ExcCand.eCross, ExcCand.paths, List.map_append, List.sum_append, List.map_ofFn,
    List.sum_ofFn, Function.comp_apply]
  have ha : ∑ _j : Fin F.ℓ, 1 ≤ ∑ j, crossings (A ∪ A₀) (B ∪ B₀) (F.pa j) :=
    Finset.sum_le_sum fun j _ => h1 _ (F.mem_paths_pa j) (hF.pa_head j) (hF.pa_last j)
  have hb : ∑ _j : Fin F.ℓ, 1 ≤ ∑ j, crossings (A ∪ A₀) (B ∪ B₀) (F.pb j) :=
    Finset.sum_le_sum fun j _ => h1 _ (F.mem_paths_pb j) (hF.pb_head j) (hF.pb_last j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at ha hb
  omega


/-- The invariant of the sequential construction in Lemma 3.2.5: the new ends `φ w t b` at the
slots of the processed vertices `w ∈ S`. -/
structure IsAsg325 (A₀ B₀ : Finset V) (N : ℕ) (F : ℕ → ExcCand V) (R : Finset (V × V))
    (S : Finset V) (φ : V → ℕ → Bool → V) : Prop where
  mem : ∀ w ∈ S, ∀ t < N, ∀ b, (F t).Slot (A₀ ∪ B₀) w b → (w, φ w t b) ∈ R
  inj : ∀ w ∈ S, ∀ t < N, ∀ b, ∀ t' < N, ∀ b', (F t).Slot (A₀ ∪ B₀) w b →
    (F t').Slot (A₀ ∪ B₀) w b' → φ w t b = φ w t' b' → t = t' ∧ b = b'
  surj : ∀ w ∈ S, ∀ q ∈ R, q.1 = w → ∃ t < N, ∃ b, (F t).Slot (A₀ ∪ B₀) w b ∧ φ w t b = q.2
  out : ∀ w ∈ S, ∀ t < N, ∀ b, (F t).Slot (A₀ ∪ B₀) w b → φ w t b ∉ (F t).verts
  sep : ∀ w ∈ S, ∀ w' ∈ S, w ≠ w' → ∀ t < N, ∀ b b', (F t).Slot (A₀ ∪ B₀) w b →
    (F t).Slot (A₀ ∪ B₀) w' b' → φ w t b ≠ φ w' t b'

/-- `#{(t, b) : t < N, slot}` as a sum over `t`. -/
theorem card_slots (N : ℕ) (P : ℕ → Bool → Prop) [∀ t b, Decidable (P t b)] :
    #(((range N) ×ˢ (univ : Finset Bool)).filter fun q => P q.1 q.2) =
      ∑ t ∈ range N, #(univ.filter fun b => P t b) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := range N) (fun q hq => by
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at hq
    exact mem_coe.mpr hq.1.1)]
  refine sum_congr rfl fun t ht => ?_
  refine card_bij (fun q _ => q.2) (fun q hq => ?_) (fun q hq q' hq' h => ?_) (fun b hb => ?_)
  · simp only [mem_filter, mem_product, mem_univ, and_true, true_and] at hq ⊢
    obtain ⟨⟨_, hp⟩, rfl⟩ := hq
    exact hp
  · simp only [mem_filter] at hq hq'
    exact Prod.ext (hq.2.trans hq'.2.symm) h
  · refine ⟨(t, b), ?_, rfl⟩
    simp only [mem_filter, mem_product, mem_univ, and_true, true_and] at hb ⊢
    first
    | exact ⟨ht, hb⟩
    | exact ⟨⟨ht, hb⟩, rfl⟩

end CKLOT
