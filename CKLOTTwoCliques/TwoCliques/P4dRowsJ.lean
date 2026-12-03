/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dFictive
public import CKLOTTwoCliques.RobustDecomp.P4dRows
public import CKLOTTwoCliques.TwoCliques.EllSep

@[expose] public section

/-!
# Theorem 1.3.3, Step 4: the rows of side `A` from the exceptional systems

`exists_rowsA`: for edge-disjoint exceptional covers `Jsys c` whose paths follow a graph `Rg` of
maximum degree `≤ R` on `A`, the fictive pairs `J*_A` (lifted to the subtype `↥A`) and padding
edges of a graph `Gs` on `↥A` inside regions `Reg c` give rows in the form required by
`corollary_2_9_5_mixed_exact` (`hfA`, `hpA`, `hpuA`) and `robustSideHyp_of_orientation` (slot
conditions, eligibility via `Reg c`), together with the set `Pad` of padding pairs, each vertex in
at most `λ` of them. `exists_rowsB` is the same statement for side `B` (`J*_B`).

`ExcSys.na_le_card`: an exceptional cover has at most `|A₀ ∪ B₀|` paths inside `A`.
-/

namespace CKLOT

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem ExcSys.na_le_length_inners (J : ExcSys V) (h : ∀ k, (J.aa k).inner ≠ []) :
    J.na ≤ J.inners.length := by
  unfold ExcSys.inners ExcSys.paths
  simp only [List.map_append, List.flatten_append, List.length_append, List.length_flatten,
    List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  have : ∑ _k : Fin J.na, 1 ≤ ∑ k, ((J.aa k).inner).length :=
    sum_le_sum fun k _ => List.length_pos_iff.mpr (h k)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
  omega

omit [Fintype V] in
theorem ExcSys.nb_le_length_inners (J : ExcSys V) (h : ∀ k, (J.bb k).inner ≠ []) :
    J.nb ≤ J.inners.length := by
  unfold ExcSys.inners ExcSys.paths
  simp only [List.map_append, List.flatten_append, List.length_append, List.length_flatten,
    List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  have : ∑ _k : Fin J.nb, 1 ≤ ∑ k, ((J.bb k).inner).length :=
    sum_le_sum fun k _ => List.length_pos_iff.mpr (h k)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
  omega

omit [Fintype V] in
theorem IsExcCover.length_inners_le {A A₀ B B₀ : Finset V} {J : ExcSys V}
    (hJ : IsExcCover A A₀ B B₀ J) : J.inners.length ≤ #(A₀ ∪ B₀) := by
  have hnd := J.inners_nodup hJ.nodup
  rw [← List.toFinset_card_of_nodup hnd]
  apply card_le_card
  intro v hv
  rw [List.mem_toFinset] at hv
  unfold ExcSys.inners at hv
  obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
  exact hJ.inner_mem p hp v hvl

omit [Fintype V] in
theorem IsExcCover.na_le {A A₀ B B₀ : Finset V} {J : ExcSys V}
    (hJ : IsExcCover A A₀ B B₀ J) : J.na ≤ #(A₀ ∪ B₀) :=
  (J.na_le_length_inners hJ.aa_inner).trans hJ.length_inners_le

omit [Fintype V] in
theorem IsExcCover.nb_le {A A₀ B B₀ : Finset V} {J : ExcSys V}
    (hJ : IsExcCover A A₀ B B₀ J) : J.nb ≤ #(A₀ ∪ B₀) :=
  (J.nb_le_length_inners hJ.bb_inner).trans hJ.length_inners_le

/-- Fictive pairs `star j` of a side `S` as pairs of the subtype `↥S`. -/
noncomputable def fictS {k : ℕ} (star : Fin k → V × V) (S : Finset V) : Finset (S × S) :=
  univ.filter fun x => ∃ i, ((x.1 : V), (x.2 : V)) = star i

theorem card_fictS_le {k : ℕ} (star : Fin k → V × V) (S : Finset V) : #(fictS star S) ≤ k := by
  have h : #(fictS star S) ≤ #((univ : Finset (Fin k)).image star) := by
    refine card_le_card_of_injOn (fun x => ((x.1 : V), (x.2 : V))) (fun x hx => ?_)
      (fun x _ y _ hxy => ?_)
    · simp only [fictS, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
      obtain ⟨i, hi⟩ := hx
      simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨i, hi.symm⟩
    · simp only [Prod.mk.injEq] at hxy
      exact Prod.ext (Subtype.ext hxy.1) (Subtype.ext hxy.2)
  refine h.trans (card_image_le.trans ?_)
  simp

/-- **The rows of one side** from fictive pairs `star c` (a loop-free matching in `S`, whose ends
are path endpoints of edge-disjoint systems following `Rg`). -/
theorem exists_rows_star {ι : Type*} [Fintype ι] (Jsys : ι → ExcSys V) (S : Finset V)
    (k : ι → ℕ) (star : (c : ι) → Fin (k c) → V × V) (Rg : SimpleGraph V) [DecidableRel Rg.Adj]
    (hsep : ∀ c, (∀ j j', j ≠ j' → (star c j).1 ≠ (star c j').1 ∧ (star c j).1 ≠ (star c j').2 ∧
      (star c j).2 ≠ (star c j').1 ∧ (star c j).2 ≠ (star c j').2) ∧
      (∀ j, (star c j).1 ≠ (star c j).2))
    (hmem : ∀ c j, (star c j).1 ∈ S ∧ (star c j).2 ∈ S)
    (hend : ∀ c j, (∃ p ∈ (Jsys c).paths, p.src = (star c j).1 ∨ p.tgt = (star c j).1) ∧
      ∃ p ∈ (Jsys c).paths, p.src = (star c j).2 ∨ p.tgt = (star c j).2)
    (hlink : ∀ c, ∀ p ∈ (Jsys c).paths, Link Rg.Adj p.src p.inner p.tgt)
    (hdisj : ∀ c c', ∀ x ∈ (Jsys c).edges, x ∈ (Jsys c').edges → c = c')
    (Reg : ι → Finset S) (Gs : SimpleGraph S) [DecidableRel Gs.Adj] {T R H₀ lam e M : ℕ}
    (hRdeg : ∀ a ∈ S, Rg.degree a ≤ R)
    (hT : ∀ c, k c + 2 * R ≤ T) (hT0 : 0 < T)
    (hlam : 0 < lam) (hH : 2 * (Fintype.card ι * T) ≤ lam * H₀)
    (hdeg : ∀ c, ∀ v ∈ Reg c, #(Reg c) ≤ #((Reg c).filter (Gs.Adj v)) + e)
    (hroom : ∀ c, 4 * T + 4 * Fintype.card ι + H₀ + e + M ≤ #(Reg c))
    (hM : 2 * (Fintype.card ι * T) < M * M)
    (hReg : ∀ c i, ∀ x : S, ((x : V) = (star c i).1 ∨ (x : V) = (star c i).2) → x ∈ Reg c) :
    ∃ (row : ι → Fin T → S × S) (Pad : Finset (S × S)),
      (∀ c i, ∃ k, ((row c k).1 : V) = (star c i).1 ∧ ((row c k).2 : V) = (star c i).2) ∧
      (∀ c k, (¬ ∃ i, (star c i).1 = (row c k).1) → row c k ∈ Pad) ∧
      (∀ x ∈ Pad, Gs.Adj x.1 x.2) ∧
      (∀ a, #(Pad.filter fun x => a ∈ pairEnds x) ≤ lam) ∧
      (∀ c k, (row c k).1 ∈ Reg c ∧ (row c k).2 ∈ Reg c) ∧
      (∀ c k, (row c k).1 ≠ (row c k).2) ∧
      (∀ c k l, k ≠ l → Disjoint (pairEnds (row c k)) (pairEnds (row c l))) ∧
      (∀ k c c', c ≠ c' → (row c k).1 ≠ (row c' k).1 ∧ (row c k).2 ≠ (row c' k).2) ∧
      (∀ c k c' k', (¬ ∃ i, (star c i).1 = (row c k).1) →
        (¬ ∃ i, (star c' i).1 = (row c' k').1) →
        s((row c k).1, (row c k).2) = s((row c' k').1, (row c' k').2) → c = c' ∧ k = k') := by
  let F : ι → Finset (S × S) := fun c => fictS (star c) S
  have hFm : ∀ c, ∀ x ∈ F c, ∀ y ∈ F c, x ≠ y → Disjoint (pairEnds x) (pairEnds y) := by
    intro c x hx y hy hxy
    simp only [F, fictS, mem_filter, mem_univ, true_and] at hx hy
    obtain ⟨i, hi⟩ := hx
    obtain ⟨i', hi'⟩ := hy
    have hii : i ≠ i' := by
      rintro rfl
      apply hxy
      rw [← hi'] at hi
      simp only [Prod.mk.injEq] at hi
      exact Prod.ext (Subtype.ext hi.1) (Subtype.ext hi.2)
    obtain ⟨d1, d2, d3, d4⟩ := (hsep c).1 i i' hii
    simp only [Prod.ext_iff] at hi hi'
    rw [disjoint_left]
    intro a ha ha'
    rw [mem_pairEnds] at ha ha'
    rcases ha with rfl | rfl <;> rcases ha' with h | h
    · exact d1 (by rw [← hi.1, ← hi'.1, h])
    · exact d2 (by rw [← hi.1, ← hi'.2, h])
    · exact d3 (by rw [← hi.2, ← hi'.1, h])
    · exact d4 (by rw [← hi.2, ← hi'.2, h])
  have hFl : ∀ c, ∀ x ∈ F c, x.1 ≠ x.2 := by
    intro c x hx h
    simp only [F, fictS, mem_filter, mem_univ, true_and] at hx
    obtain ⟨i, hi⟩ := hx
    simp only [Prod.ext_iff] at hi
    exact (hsep c).2 i (by rw [← hi.1, ← hi.2, h])
  have hR : ∀ a, #(univ.filter fun q => a ∈ fictVerts (F q)) ≤ R := by
    intro a
    refine le_trans ?_ ((card_labels_endpoint_le Jsys Rg hlink hdisj (a : V)).trans
      (hRdeg a a.2))
    apply card_le_card
    intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    unfold fictVerts at hc
    obtain ⟨x, hx, hax⟩ := mem_biUnion.mp hc
    simp only [F, fictS, mem_filter, mem_univ, true_and] at hx
    obtain ⟨i, hi⟩ := hx
    simp only [Prod.ext_iff] at hi
    obtain ⟨h1, h2⟩ := hend c i
    rcases mem_pairEnds.mp hax with rfl | rfl
    · rw [← hi.1] at h1; exact h1
    · rw [← hi.2] at h2; exact h2
  have hTF : ∀ c, #(F c) + 2 * R ≤ T := by
    intro c
    have h1 := card_fictS_le (star c) S
    have h3 := hT c
    simp only [F]
    omega
  obtain ⟨row, hpad, hcov, hdiff, hends, hslot, -, huniq, hload⟩ :=
    exists_side_rows F Reg Gs hFm hFl hR hTF hT0 hlam hH hdeg hroom hM
  have hfict : ∀ c k, (¬ ∃ i, (star c i).1 = (row c k).1) → row c k ∉ F c := by
    intro c k hk hF
    simp only [F, fictS, mem_filter, mem_univ, true_and] at hF
    obtain ⟨i, hi⟩ := hF
    exact hk ⟨i, by rw [← hi]⟩
  refine ⟨row, padSet F row, fun c i => ?_, fun c k hk => mem_padSet (hfict c k hk),
    fun x hx => ?_, padSet_load hload, fun c k => ?_, hdiff, hends, hslot,
    fun c k c' k' hk hk' hs => huniq c k c' k' (hfict c k hk) (hfict c' k' hk') hs⟩
  · obtain ⟨h1, h2⟩ := hmem c i
    have hx : (⟨⟨_, h1⟩, ⟨_, h2⟩⟩ : S × S) ∈ F c := by
      simp only [F, fictS, mem_filter, mem_univ, true_and]
      exact ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := hcov c _ hx
    exact ⟨k, by rw [hk], by rw [hk]⟩
  · obtain ⟨c, k, hk, rfl⟩ := mem_padSet_iff.mp hx
    exact (hpad c k hk).2.2
  · by_cases hk : row c k ∈ F c
    · simp only [F, fictS, mem_filter, mem_univ, true_and] at hk
      obtain ⟨i, hi⟩ := hk
      simp only [Prod.ext_iff] at hi
      exact ⟨hReg c i _ (Or.inl hi.1), hReg c i _ (Or.inr hi.2)⟩
    · exact ⟨(hpad c k hk).1, (hpad c k hk).2.1⟩

/-- **The rows of side `A`** (fictive pairs `J*_A`). -/
theorem exists_rowsA {ι : Type*} [Fintype ι] (Jsys : ι → ExcSys V) {A A₀ B B₀ : Finset V}
    (hJ : ∀ c, IsExcCover A A₀ B B₀ (Jsys c)) (Rg : SimpleGraph V) [DecidableRel Rg.Adj]
    (hlink : ∀ c, ∀ p ∈ (Jsys c).paths, Link Rg.Adj p.src p.inner p.tgt)
    (hdisj : ∀ c c', ∀ x ∈ (Jsys c).edges, x ∈ (Jsys c').edges → c = c')
    (Reg : ι → Finset A) (Gs : SimpleGraph A) [DecidableRel Gs.Adj] {T R H₀ lam e M : ℕ}
    (hRdeg : ∀ a ∈ A, Rg.degree a ≤ R)
    (hT : ∀ c, (Jsys c).ℓ + #(A₀ ∪ B₀) + 2 * R ≤ T) (hT0 : 0 < T)
    (hlam : 0 < lam) (hH : 2 * (Fintype.card ι * T) ≤ lam * H₀)
    (hdeg : ∀ c, ∀ v ∈ Reg c, #(Reg c) ≤ #((Reg c).filter (Gs.Adj v)) + e)
    (hroom : ∀ c, 4 * T + 4 * Fintype.card ι + H₀ + e + M ≤ #(Reg c))
    (hM : 2 * (Fintype.card ι * T) < M * M)
    (hReg : ∀ c i, ∀ x : A, ((x : V) = ((Jsys c).starA i).1 ∨ (x : V) = ((Jsys c).starA i).2) →
      x ∈ Reg c) :
    ∃ (row : ι → Fin T → A × A) (Pad : Finset (A × A)),
      (∀ c i, ∃ k, ((row c k).1 : V) = ((Jsys c).starA i).1 ∧
        ((row c k).2 : V) = ((Jsys c).starA i).2) ∧
      (∀ c k, (¬ ∃ i, ((Jsys c).starA i).1 = (row c k).1) → row c k ∈ Pad) ∧
      (∀ x ∈ Pad, Gs.Adj x.1 x.2) ∧
      (∀ a, #(Pad.filter fun x => a ∈ pairEnds x) ≤ lam) ∧
      (∀ c k, (row c k).1 ∈ Reg c ∧ (row c k).2 ∈ Reg c) ∧
      (∀ c k, (row c k).1 ≠ (row c k).2) ∧
      (∀ c k l, k ≠ l → Disjoint (pairEnds (row c k)) (pairEnds (row c l))) ∧
      (∀ k c c', c ≠ c' → (row c k).1 ≠ (row c' k).1 ∧ (row c k).2 ≠ (row c' k).2) ∧
      (∀ c k c' k', (¬ ∃ i, ((Jsys c).starA i).1 = (row c k).1) →
        (¬ ∃ i, ((Jsys c').starA i).1 = (row c' k').1) →
        s((row c k).1, (row c k).2) = s((row c' k').1, (row c' k').2) → c = c' ∧ k = k') :=
  exists_rows_star Jsys A (fun c => (Jsys c).ℓ + (Jsys c).na) (fun c => (Jsys c).starA) Rg
    (fun c => ExcSys.starA_sep_ell (Jsys c) (hJ c).nodup)
    (fun c j => (ExcSys.starA_mem (hJ c) j).1) (fun c j => starA_endpoint (Jsys c) j) hlink hdisj
    Reg Gs hRdeg (fun c => by have := (hJ c).na_le; have := hT c; omega) hT0 hlam hH hdeg hroom
    hM hReg

/-- **The rows of side `B`** (fictive pairs `J*_B`). -/
theorem exists_rowsB {ι : Type*} [Fintype ι] (Jsys : ι → ExcSys V) {A A₀ B B₀ : Finset V}
    (hJ : ∀ c, IsExcCover A A₀ B B₀ (Jsys c)) (Rg : SimpleGraph V) [DecidableRel Rg.Adj]
    (hlink : ∀ c, ∀ p ∈ (Jsys c).paths, Link Rg.Adj p.src p.inner p.tgt)
    (hdisj : ∀ c c', ∀ x ∈ (Jsys c).edges, x ∈ (Jsys c').edges → c = c')
    (Reg : ι → Finset B) (Gs : SimpleGraph B) [DecidableRel Gs.Adj] {T R H₀ lam e M : ℕ}
    (hRdeg : ∀ a ∈ B, Rg.degree a ≤ R)
    (hT : ∀ c, (Jsys c).ℓ + #(A₀ ∪ B₀) + 2 * R ≤ T) (hT0 : 0 < T)
    (hlam : 0 < lam) (hH : 2 * (Fintype.card ι * T) ≤ lam * H₀)
    (hdeg : ∀ c, ∀ v ∈ Reg c, #(Reg c) ≤ #((Reg c).filter (Gs.Adj v)) + e)
    (hroom : ∀ c, 4 * T + 4 * Fintype.card ι + H₀ + e + M ≤ #(Reg c))
    (hM : 2 * (Fintype.card ι * T) < M * M)
    (hReg : ∀ c i, ∀ x : B, ((x : V) = ((Jsys c).starB i).1 ∨ (x : V) = ((Jsys c).starB i).2) →
      x ∈ Reg c) :
    ∃ (row : ι → Fin T → B × B) (Pad : Finset (B × B)),
      (∀ c i, ∃ k, ((row c k).1 : V) = ((Jsys c).starB i).1 ∧
        ((row c k).2 : V) = ((Jsys c).starB i).2) ∧
      (∀ c k, (¬ ∃ i, ((Jsys c).starB i).1 = (row c k).1) → row c k ∈ Pad) ∧
      (∀ x ∈ Pad, Gs.Adj x.1 x.2) ∧
      (∀ a, #(Pad.filter fun x => a ∈ pairEnds x) ≤ lam) ∧
      (∀ c k, (row c k).1 ∈ Reg c ∧ (row c k).2 ∈ Reg c) ∧
      (∀ c k, (row c k).1 ≠ (row c k).2) ∧
      (∀ c k l, k ≠ l → Disjoint (pairEnds (row c k)) (pairEnds (row c l))) ∧
      (∀ k c c', c ≠ c' → (row c k).1 ≠ (row c' k).1 ∧ (row c k).2 ≠ (row c' k).2) ∧
      (∀ c k c' k', (¬ ∃ i, ((Jsys c).starB i).1 = (row c k).1) →
        (¬ ∃ i, ((Jsys c').starB i).1 = (row c' k').1) →
        s((row c k).1, (row c k).2) = s((row c' k').1, (row c' k').2) → c = c' ∧ k = k') :=
  exists_rows_star Jsys B (fun c => (Jsys c).ℓ + (Jsys c).nb) (fun c => (Jsys c).starB) Rg
    (fun c => ExcSys.starB_sep_ell (Jsys c) (hJ c).nodup)
    (fun c j => (ExcSys.starB_mem (hJ c) j).1) (fun c j => starB_endpoint (Jsys c) j) hlink hdisj
    Reg Gs hRdeg (fun c => by have := (hJ c).nb_le; have := hT c; omega) hT0 hlam hH hdeg hroom
    hM hReg

end CKLOT
