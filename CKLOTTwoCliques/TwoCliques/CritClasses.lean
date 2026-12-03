/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CritCore

/-!
# The classes of Lemma 3.3.3 (CKLOT), core part

* `assemble_classes`: from a column pattern `x` and row assignments `G` (bijections from the
  copies of the columns onto the neighbourhoods `nb i`, avoiding the matching of the column and
  the other rows), the classes `Ms j = col j + single edges at the w i` and
  `Cs j = cherries at the w i` decompose `E' ∪ E_W`.
* `exists_crit_classes`: the core of Lemma 3.3.3 (patterns by `exists_column_patterns`, rows by
  `exists_row_assignment` three times).
-/

@[expose] public section

namespace CKLOT

namespace Crit

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem rowPair_inj {S Acl : Finset V} {w w' y y' : V} (hw : w ∉ Acl) (hw' : w' ∉ Acl)
    (hy : y ∈ Acl) (hy' : y' ∈ Acl) (h : rowPair S w y = rowPair S w' y') : w = w' ∧ y = y' := by
  unfold rowPair at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h
  · exact h
  · exact (hw (h.1 ▸ hy')).elim
  · exact (hw (h.2 ▸ hy')).elim
  · exact ⟨h.2, h.1⟩

theorem rowPair_mem {S T : Finset V} {w y : V} (h : (w ∈ S ∧ y ∈ T) ∨ (w ∈ T ∧ y ∈ S))
    (hST : Disjoint S T) : (rowPair S w y).1 ∈ S ∧ (rowPair S w y).2 ∈ T := by
  unfold rowPair
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  · have : w ∉ S := fun h => disjoint_left.mp hST h h1
    simp [this, h1, h2]

theorem rowPair_ends {S : Finset V} {w y z : V} (h : z = (rowPair S w y).1 ∨ z = (rowPair S w y).2) :
    z = w ∨ z = y := by
  unfold rowPair at h
  split_ifs at h <;> simp at h <;> tauto

/-- The single edges of column `j`. -/
def singles {r : ℕ} (S : Finset V) (w : Fin 3 → V) (x : Fin 3 → Fin r → ℕ)
    (G : Fin 3 → Fin r → Fin 2 → V) (j : Fin r) : Finset (V × V) :=
  (univ.filter fun i => x i j = 1).image fun i => rowPair S (w i) (G i j 0)

/-- The cherries of column `j`. -/
def cherries {r : ℕ} (w : Fin 3 → V) (x : Fin 3 → Fin r → ℕ)
    (G : Fin 3 → Fin r → Fin 2 → V) (j : Fin r) : Finset (V × V × V) :=
  (univ.filter fun i => x i j = 2).image fun i => (w i, G i j 0, G i j 1)

/-- The edges at the high-degree vertices. -/
def edgesW (S : Finset V) (w : Fin 3 → V) (nb : Fin 3 → Finset V) : Finset (V × V) :=
  univ.biUnion fun i => (nb i).image (rowPair S (w i))

/-- The matching part of the class of column `j`. -/
def Ms {r : ℕ} (S : Finset V) (col : Fin r → Finset (V × V)) (w : Fin 3 → V)
    (x : Fin 3 → Fin r → ℕ) (G : Fin 3 → Fin r → Fin 2 → V) (j : Fin r) : Finset (V × V) :=
  col j ∪ singles S w x G j

theorem mem_Ms {r : ℕ} {S : Finset V} {col : Fin r → Finset (V × V)} {w : Fin 3 → V}
    {x : Fin 3 → Fin r → ℕ} {G : Fin 3 → Fin r → Fin 2 → V} {j : Fin r} {p : V × V} :
    p ∈ Ms S col w x G j ↔ p ∈ col j ∨ p ∈ singles S w x G j :=
  mem_union

/-- The edges of the class of column `j`. -/
def classEdges {r : ℕ} (S : Finset V) (col : Fin r → Finset (V × V)) (w : Fin 3 → V)
    (x : Fin 3 → Fin r → ℕ) (G : Fin 3 → Fin r → Fin 2 → V) (j : Fin r) : Finset (V × V) :=
  Ms S col w x G j ∪ chPairs S (cherries w x G j)

section Assemble

variable {r : ℕ} {S T Acl : Finset V} {E' : Finset (V × V)} {col : Fin r → Finset (V × V)}
  {w : Fin 3 → V} {nb : Fin 3 → Finset V} {x : Fin 3 → Fin r → ℕ}
  {G : Fin 3 → Fin r → Fin 2 → V}

/-- The hypotheses of the assembly. -/
structure AsmHyp (S T Acl : Finset V) (E' : Finset (V × V)) (col : Fin r → Finset (V × V))
    (w : Fin 3 → V) (nb : Fin 3 → Finset V) (x : Fin 3 → Fin r → ℕ)
    (G : Fin 3 → Fin r → Fin 2 → V) : Prop where
  hST : Disjoint S T
  hE' : ∀ p ∈ E', p.1 ∈ S ∧ p.2 ∈ T
  colsub : ∀ j, col j ⊆ E'
  coldisj : ∀ j j', j ≠ j' → Disjoint (col j) (col j')
  colcov : ∀ p ∈ E', ∃ j, p ∈ col j
  colm : ∀ j, ∀ p ∈ col j, ∀ p' ∈ col j, p ≠ p' → p.1 ≠ p'.1 ∧ p.2 ≠ p'.2
  side : ∀ i, (w i ∈ S ∧ nb i ⊆ T) ∨ (w i ∈ T ∧ nb i ⊆ S)
  nbcl : ∀ i, nb i ⊆ Acl
  wcl : ∀ i, w i ∉ Acl
  winj : ∀ i i', (nb i).Nonempty → (nb i').Nonempty → w i = w i' → i = i'
  E'w : ∀ p ∈ E', ∀ i, (nb i).Nonempty → p.1 ≠ w i ∧ p.2 ≠ w i
  x2 : ∀ i j, x i j ≤ 2
  xone : ∀ j, #(univ.filter fun i => x i j = 1) + #(col j) = 2
  xtwo : ∀ j, #(univ.filter fun i => x i j = 2) ≤ 1
  Gmem : ∀ i j k, k.val < x i j → G i j k ∈ nb i
  Ginj : ∀ i j k j' k', k.val < x i j → k'.val < x i j' → G i j k = G i j' k' → j = j' ∧ k = k'
  Gsurj : ∀ i, ∀ v ∈ nb i, ∃ j k, k.val < x i j ∧ G i j k = v
  Gcol : ∀ i j k, k.val < x i j → G i j k ∉ pv (col j)
  Grows : ∀ i i' j k k', i ≠ i' → k.val < x i j → k'.val < x i' j → G i j k ≠ G i' j k'

namespace AsmHyp

variable (h : AsmHyp S T Acl E' col w nb x G)
include h

theorem nb_ne {i : Fin 3} {j : Fin r} (hx : 0 < x i j) : (nb i).Nonempty :=
  ⟨_, h.Gmem i j 0 hx⟩

theorem G_cl {i : Fin 3} {j : Fin r} {k : Fin 2} (hk : k.val < x i j) : G i j k ∈ Acl :=
  h.nbcl i (h.Gmem i j k hk)

theorem G_ne_w {i i' : Fin 3} {j : Fin r} {k : Fin 2} (hk : k.val < x i j) : G i j k ≠ w i' :=
  fun he => h.wcl i' (he ▸ h.G_cl hk)

theorem G_side {i : Fin 3} {j : Fin r} {k : Fin 2} (hk : k.val < x i j) :
    (w i ∈ S ∧ G i j k ∈ T) ∨ (w i ∈ T ∧ G i j k ∈ S) := by
  rcases h.side i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2 (h.Gmem i j k hk)⟩
  · exact Or.inr ⟨h1, h2 (h.Gmem i j k hk)⟩

theorem w_notMem_pv {i : Fin 3} {j : Fin r} (hx : 0 < x i j) : w i ∉ pv (col j) := by
  intro hm
  obtain ⟨p, hp, hpe⟩ := mem_pv.mp hm
  have := h.E'w p (h.colsub j hp) i (h.nb_ne hx)
  rcases hpe with hpe | hpe
  · exact this.1 hpe.symm
  · exact this.2 hpe.symm

theorem w_inj {i i' : Fin 3} {j j' : Fin r} (hx : 0 < x i j) (hx' : 0 < x i' j')
    (he : w i = w i') : i = i' :=
  h.winj i i' (h.nb_ne hx) (h.nb_ne hx') he

theorem zero_lt {i : Fin 3} {j : Fin r} (h1 : x i j = 1 ∨ x i j = 2) : (0 : Fin 2).val < x i j := by
  simp only [Fin.val_zero]; omega

theorem one_lt {i : Fin 3} {j : Fin r} (h2 : x i j = 2) : (1 : Fin 2).val < x i j := by
  simp only [Fin.val_one]; omega

/-- The vertices of the single edges and of the cherries. -/
theorem mem_singles {j : Fin r} {p : V × V} :
    p ∈ singles S w x G j ↔ ∃ i, x i j = 1 ∧ p = rowPair S (w i) (G i j 0) := by
  simp [singles, eq_comm]

theorem mem_cherries {j : Fin r} {ch : V × V × V} :
    ch ∈ cherries w x G j ↔ ∃ i, x i j = 2 ∧ ch = (w i, G i j 0, G i j 1) := by
  simp [cherries, eq_comm]

theorem card_singles (j : Fin r) : #(singles S w x G j) = #(univ.filter fun i => x i j = 1) := by
  refine card_image_of_injOn fun i hi i' hi' he => ?_
  simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hi hi'
  have h0 := h.zero_lt (Or.inl hi)
  have h0' := h.zero_lt (Or.inl hi')
  obtain ⟨hw, -⟩ := rowPair_inj (h.wcl i) (h.wcl i') (h.G_cl h0) (h.G_cl h0') he
  exact h.w_inj (j := j) (j' := j) (by omega) (by omega) hw

theorem disjoint_col_singles (j : Fin r) : Disjoint (col j) (singles S w x G j) := by
  rw [disjoint_left]
  intro p hp hp'
  obtain ⟨i, hi, rfl⟩ := h.mem_singles.mp hp'
  have hx : 0 < x i j := by omega
  apply h.w_notMem_pv hx
  refine mem_pv.mpr ⟨_, hp, ?_⟩
  unfold rowPair; split_ifs <;> simp

theorem card_Ms (j : Fin r) : #(Ms S col w x G j) = 2 := by
  rw [Ms, card_union_of_disjoint (h.disjoint_col_singles j), h.card_singles j]
  have := h.xone j
  omega

theorem Ms_sides (j : Fin r) :
    ∀ p ∈ Ms S col w x G j, p.1 ∈ S ∧ p.2 ∈ T := by
  intro p hp
  rcases mem_Ms.mp hp with hp | hp
  · exact h.hE' p (h.colsub j hp)
  · obtain ⟨i, hi, rfl⟩ := h.mem_singles.mp hp
    exact rowPair_mem (h.G_side (h.zero_lt (Or.inl hi))) h.hST

/-- The vertices of `Ms j`: those of the matching and the single edges. -/
theorem mem_pv_Ms {j : Fin r} {z : V}
    (hz : z ∈ pv (Ms S col w x G j)) :
    z ∈ pv (col j) ∨ ∃ i, x i j = 1 ∧ (z = w i ∨ z = G i j 0) := by
  obtain ⟨p, hp, hpz⟩ := mem_pv.mp hz
  rcases mem_Ms.mp hp with hp | hp
  · exact Or.inl (mem_pv.mpr ⟨p, hp, hpz⟩)
  · obtain ⟨i, hi, rfl⟩ := h.mem_singles.mp hp
    exact Or.inr ⟨i, hi, rowPair_ends hpz⟩

theorem Ms_match (j : Fin r) :
    ∀ p ∈ Ms S col w x G j, ∀ p' ∈ Ms S col w x G j,
      p ≠ p' → p.1 ≠ p'.1 ∧ p.2 ≠ p'.2 := by
  -- all four endpoints of two distinct pairs are distinct
  have key : ∀ p ∈ Ms S col w x G j,
      ∀ p' ∈ Ms S col w x G j, p ≠ p' →
      ∀ z, (z = p.1 ∨ z = p.2) → (z = p'.1 ∨ z = p'.2) → False := by
    intro p hp p' hp' hne z hz hz'
    rcases mem_Ms.mp hp with hp | hp <;> rcases mem_Ms.mp hp' with hp' | hp'
    · -- two matching pairs
      have := h.colm j p hp p' hp' hne
      have hs := h.hE' p (h.colsub j hp)
      have hs' := h.hE' p' (h.colsub j hp')
      rcases hz with rfl | rfl <;> rcases hz' with hz' | hz'
      · exact this.1 hz'
      · exact disjoint_left.mp h.hST hs.1 (hz' ▸ hs'.2)
      · exact disjoint_left.mp h.hST (hz' ▸ hs'.1) hs.2
      · exact this.2 hz'
    · obtain ⟨i, hi, rfl⟩ := h.mem_singles.mp hp'
      have h0 := h.zero_lt (Or.inl hi)
      have hzp : z ∈ pv (col j) := mem_pv.mpr ⟨p, hp, hz⟩
      rcases rowPair_ends hz' with rfl | rfl
      · exact h.w_notMem_pv (by omega) hzp
      · exact h.Gcol i j 0 h0 hzp
    · obtain ⟨i, hi, rfl⟩ := h.mem_singles.mp hp
      have h0 := h.zero_lt (Or.inl hi)
      have hzp : z ∈ pv (col j) := mem_pv.mpr ⟨p', hp', hz'⟩
      rcases rowPair_ends hz with rfl | rfl
      · exact h.w_notMem_pv (by omega) hzp
      · exact h.Gcol i j 0 h0 hzp
    · obtain ⟨i, hi, rfl⟩ := h.mem_singles.mp hp
      obtain ⟨i', hi', rfl⟩ := h.mem_singles.mp hp'
      have h0 := h.zero_lt (Or.inl hi)
      have h0' := h.zero_lt (Or.inl hi')
      have hii : i ≠ i' := fun he => hne (by rw [he])
      rcases rowPair_ends hz with rfl | rfl <;> rcases rowPair_ends hz' with he | he
      · exact hii (h.w_inj (j := j) (j' := j) (by omega) (by omega) he)
      · exact h.G_ne_w h0' he.symm
      · exact h.G_ne_w h0 he
      · exact h.Grows i i' j 0 0 hii h0 h0' he
  intro p hp p' hp' hne
  exact ⟨fun he => key p hp p' hp' hne p.1 (Or.inl rfl) (Or.inl he),
    fun he => key p hp p' hp' hne p.2 (Or.inr rfl) (Or.inr he)⟩

theorem card_cherries (j : Fin r) : #(cherries w x G j) ≤ 1 :=
  card_image_le.trans (h.xtwo j)

theorem cherry_props (j : Fin r) : ∀ ch ∈ cherries w x G j,
    ((ch.1 ∈ S ∧ ch.2.1 ∈ T ∧ ch.2.2 ∈ T) ∨ (ch.1 ∈ T ∧ ch.2.1 ∈ S ∧ ch.2.2 ∈ S)) ∧
      ch.2.1 ∈ Acl ∧ ch.2.2 ∈ Acl ∧ ch.2.1 ≠ ch.2.2 ∧ (∃ i, ch.1 = w i) ∧
      ∀ p ∈ Ms S col w x G j,
        ∀ y ∈ ({ch.1, ch.2.1, ch.2.2} : Finset V), y ≠ p.1 ∧ y ≠ p.2 := by
  intro ch hch
  obtain ⟨i, hi, rfl⟩ := h.mem_cherries.mp hch
  have h0 := h.zero_lt (Or.inr hi)
  have h1 := h.one_lt hi
  refine ⟨?_, h.G_cl h0, h.G_cl h1, fun he => ?_, ⟨i, rfl⟩, ?_⟩
  · rcases h.side i with ⟨hs, hn⟩ | ⟨hs, hn⟩
    · exact Or.inl ⟨hs, hn (h.Gmem i j 0 h0), hn (h.Gmem i j 1 h1)⟩
    · exact Or.inr ⟨hs, hn (h.Gmem i j 0 h0), hn (h.Gmem i j 1 h1)⟩
  · exact absurd (h.Ginj i j 0 j 1 h0 h1 he).2 (by decide)
  · intro p hp y hy
    have hyp : ∀ z, (z = p.1 ∨ z = p.2) → y ≠ z := by
      intro z hz hyz
      subst hyz
      have hzpv : y ∈ pv (Ms S col w x G j) :=
        mem_pv.mpr ⟨p, hp, hz⟩
      simp only [mem_insert, mem_singleton] at hy
      rcases h.mem_pv_Ms hzpv with hc | ⟨i', hi', hz'⟩
      · rcases hy with rfl | rfl | rfl
        · exact h.w_notMem_pv (by omega) hc
        · exact h.Gcol i j 0 h0 hc
        · exact h.Gcol i j 1 h1 hc
      · have h0' := h.zero_lt (Or.inl hi')
        have hii : i ≠ i' := fun he => by subst he; omega
        rcases hy with rfl | rfl | rfl <;> rcases hz' with he | he
        · exact hii (h.w_inj (j := j) (j' := j) (by omega) (by omega) he)
        · exact h.G_ne_w h0' he.symm
        · exact h.G_ne_w h0 he
        · exact h.Grows i i' j 0 0 hii h0 h0' he
        · exact h.G_ne_w h1 he
        · exact h.Grows i i' j 1 0 hii h1 h0' he
    exact ⟨hyp p.1 (Or.inl rfl), hyp p.2 (Or.inr rfl)⟩

theorem mem_classEdges_iff {j : Fin r} {p : V × V} :
    p ∈ classEdges S col w x G j ↔
      p ∈ col j ∨ ∃ i k, k.val < x i j ∧ p = rowPair S (w i) (G i j k) := by
  simp only [classEdges, mem_union, mem_Ms, chPairs, mem_biUnion, mem_insert, mem_singleton]
  constructor
  · rintro ((hp | hp) | ⟨ch, hch, hp⟩)
    · exact Or.inl hp
    · obtain ⟨i, hi, rfl⟩ := h.mem_singles.mp hp
      exact Or.inr ⟨i, 0, h.zero_lt (Or.inl hi), rfl⟩
    · obtain ⟨i, hi, rfl⟩ := h.mem_cherries.mp hch
      rcases hp with rfl | rfl
      · exact Or.inr ⟨i, 0, h.zero_lt (Or.inr hi), rfl⟩
      · exact Or.inr ⟨i, 1, h.one_lt hi, rfl⟩
  · rintro (hp | ⟨i, k, hk, rfl⟩)
    · exact Or.inl (Or.inl hp)
    · rcases (show x i j = 1 ∨ x i j = 2 by have := h.x2 i j; omega) with hx | hx
      · have hk0 : k = 0 := Fin.ext (by omega)
        subst hk0
        exact Or.inl (Or.inr (h.mem_singles.mpr ⟨i, hx, rfl⟩))
      · refine Or.inr ⟨_, h.mem_cherries.mpr ⟨i, hx, rfl⟩, ?_⟩
        rcases (show k = 0 ∨ k = 1 by
          rcases k with ⟨k, hk'⟩
          rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl

theorem cls_sub (j : Fin r) :
    classEdges S col w x G j ⊆ E' ∪ edgesW S w nb := by
  intro p hp
  rcases h.mem_classEdges_iff.mp hp with hp | ⟨i, k, hk, rfl⟩
  · exact mem_union_left _ (h.colsub j hp)
  · refine mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr
      ⟨_, h.Gmem i j k hk, rfl⟩⟩)

theorem cls_cover : ∀ p ∈ E' ∪ edgesW S w nb,
    ∃ j, p ∈ classEdges S col w x G j := by
  intro p hp
  rcases mem_union.mp hp with hp | hp
  · obtain ⟨j, hj⟩ := h.colcov p hp
    exact ⟨j, h.mem_classEdges_iff.mpr (Or.inl hj)⟩
  · obtain ⟨i, -, hp⟩ := mem_biUnion.mp hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    obtain ⟨j, k, hk, rfl⟩ := h.Gsurj i v hv
    exact ⟨j, h.mem_classEdges_iff.mpr (Or.inr ⟨i, k, hk, rfl⟩)⟩

theorem cls_disj : ∀ j j' p, p ∈ classEdges S col w x G j →
    p ∈ classEdges S col w x G j' → j = j' := by
  intro j j' p hp hp'
  rcases h.mem_classEdges_iff.mp hp with hp | ⟨i, k, hk, rfl⟩ <;>
    rcases h.mem_classEdges_iff.mp hp' with hp' | ⟨i', k', hk', he⟩
  · by_contra hne
    exact disjoint_left.mp (h.coldisj j j' hne) hp hp'
  · have := h.E'w _ (h.colsub j hp) i' (h.nb_ne (by omega : 0 < x i' j'))
    rw [he] at this
    unfold rowPair at this; split_ifs at this <;> simp at this
  · have := h.E'w _ (h.colsub j' hp') i (h.nb_ne (by omega : 0 < x i j))
    unfold rowPair at this; split_ifs at this <;> simp at this
  · obtain ⟨hw, hG⟩ := rowPair_inj (h.wcl i) (h.wcl i') (h.G_cl hk) (h.G_cl hk') he
    have hii := h.w_inj (by omega : 0 < x i j) (by omega : 0 < x i' j') hw
    subst hii
    exact (h.Ginj i j k j' k' hk hk' hG).1

end AsmHyp

end Assemble

/-! ### The core of Lemma 3.3.3 -/

theorem sum_fin3_eq {f : Fin 3 → ℕ} (hf : ∀ i, f i ≤ 2) :
    ∑ i, f i = #(univ.filter fun i => f i = 1) + 2 * #(univ.filter fun i => f i = 2) := by
  have : ∀ i, f i = (if f i = 1 then 1 else 0) + 2 * (if f i = 2 then 1 else 0) := by
    intro i; have := hf i; split_ifs <;> omega
  rw [sum_congr rfl fun i _ => this i, sum_add_distrib, ← mul_sum, sum_boole, sum_boole]
  simp

/-- **The core of Lemma 3.3.3.** The edges `E'` avoiding the high-degree vertices are decomposed
into `r` matchings `col j` of near-equal sizes `≤ 2`; the vertex `w i` has the cluster neighbours
`nb i`. If `Σ |nb i| + |E'| = 2r + 2Tt` with `Tt ≤ r`, at most `2r - |E'|` of the `|nb i|` are
odd, `Σ (|nb i| - r)⁺ ≤ Tt`, and every neighbour `v` of `w i` satisfies
`2 d_{E'}(v) + 8 ≤ |nb i|`, then there are a pattern `x` and row assignments `G` satisfying the
assembly hypotheses (so the classes `cls j` decompose `E' ∪ E_W`), with exactly `Tt` columns
containing a cherry. -/
theorem exists_crit_classes {S T : Finset V} (hST : Disjoint S T) (Acl : Finset V) {r Tt : ℕ}
    (E' : Finset (V × V)) (hE' : ∀ p ∈ E', p.1 ∈ S ∧ p.2 ∈ T) (col : Fin r → Finset (V × V))
    (hcolsub : ∀ j, col j ⊆ E') (hcoldisj : ∀ j j', j ≠ j' → Disjoint (col j) (col j'))
    (hcolcov : ∀ p ∈ E', ∃ j, p ∈ col j)
    (hcolm : ∀ j, ∀ p ∈ col j, ∀ p' ∈ col j, p ≠ p' → p.1 ≠ p'.1 ∧ p.2 ≠ p'.2)
    (hcol2 : ∀ j, #(col j) ≤ 2) (hcoleq : ∀ j j', #(col j) ≤ #(col j') + 1)
    (w : Fin 3 → V) (nb : Fin 3 → Finset V)
    (hside : ∀ i, (w i ∈ S ∧ nb i ⊆ T) ∨ (w i ∈ T ∧ nb i ⊆ S))
    (hnbcl : ∀ i, nb i ⊆ Acl) (hwcl : ∀ i, w i ∉ Acl)
    (hwinj : ∀ i i', (nb i).Nonempty → (nb i').Nonempty → w i = w i' → i = i')
    (hE'w : ∀ p ∈ E', ∀ i, (nb i).Nonempty → p.1 ≠ w i ∧ p.2 ≠ w i)
    (hload : ∀ i, ∀ v ∈ nb i, 2 * edgeDeg E' v + 8 ≤ #(nb i))
    (hnum1 : ∑ i, #(nb i) + #E' = 2 * r + 2 * Tt) (hTt : Tt ≤ r)
    (hnum2 : ∑ i, #(nb i) % 2 + #E' ≤ 2 * r) (hnum3 : ∑ i, (#(nb i) - r) ≤ Tt) :
    ∃ (x : Fin 3 → Fin r → ℕ) (G : Fin 3 → Fin r → Fin 2 → V),
      AsmHyp S T Acl E' col w nb x G ∧ #(univ.filter fun j => ∃ i, x i j = 2) = Tt := by
  classical
  -- the sizes of the matchings
  have hsumcol : ∑ j, #(col j) = #E' := by
    have hU : univ.biUnion col = E' := by
      ext p
      simp only [mem_biUnion, mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ => hcolsub j hj, hcolcov p⟩
    rw [← hU, card_biUnion fun j _ j' _ h => hcoldisj j j' h]
  set d : Fin r → ℕ := fun j => 2 - #(col j) with hd
  have hsumd : ∑ j, d j + #E' = 2 * r := by
    rw [← hsumcol, ← sum_add_distrib]
    rw [sum_congr rfl fun j _ => (show d j + #(col j) = 2 by
      have := hcol2 j; simp only [hd]; omega)]
    simp [mul_comm]
  obtain ⟨x, hx2, hxrow, hxone, hxtwo⟩ := exists_column_patterns d
    (fun j => by simp only [hd]; omega)
    (fun j j' => by have := hcoleq j' j; have := hcol2 j; simp only [hd]; omega)
    (fun i => #(nb i)) (T := Tt) (by first | omega | (simp only; omega)) hTt
    (by first | omega | (simp only; omega)) hnum3
  have hcolsum : ∀ j, #(col j) + (x 0 j + x 1 j + x 2 j) ≤ 4 := by
    intro j
    have h := sum_fin3_eq (f := fun i => x i j) (fun i => hx2 i j)
    rw [Fin.sum_univ_three] at h
    have h1 := hxone j
    have h2 := hxtwo j
    have := hcol2 j
    simp only [hd] at h1
    omega
  have hside' : ∀ i, nb i ⊆ S ∨ nb i ⊆ T := fun i =>
    (hside i).elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  have hpv : ∀ j i, #(pv (col j) ∩ nb i) ≤ #(col j) := fun j i =>
    card_pv_inter_le hST (col j) (fun p hp => hE' p (hcolsub j hp)) (nb i) (hside' i)
  have hpvdeg : ∀ v, #(univ.filter fun j => v ∈ pv (col j)) ≤ edgeDeg E' v :=
    card_filter_mem_pv_le col hcolsub hcoldisj
  -- row 0
  obtain ⟨g0, hg0m, hg0i, hg0s⟩ := exists_row_assignment (x 0) (hx2 0) (fun j => pv (col j))
    (nb 0) (hxrow 0) (fun j => by have := hpv j 0; have := hcolsum j; omega)
    (fun v hv => by have := hpvdeg v; have := hload 0 v hv; omega) (w 0)
  -- row 1
  obtain ⟨g1, hg1m, hg1i, hg1s⟩ := exists_row_assignment (x 1) (hx2 1)
    (fun j => pv (col j) ∪ rowSet (x 0) g0 j) (nb 1) (hxrow 1)
    (fun j => by
      have h1 : #((pv (col j) ∪ rowSet (x 0) g0 j) ∩ nb 1) ≤
          #(pv (col j) ∩ nb 1) + #(rowSet (x 0) g0 j) := by
        rw [union_inter_distrib_right]
        exact (card_union_le _ _).trans (Nat.add_le_add_left (card_le_card inter_subset_left) _)
      have := hpv j 1; have := card_rowSet_le (x 0) (hx2 0) g0 j; have := hcolsum j
      omega)
    (fun v hv => by
      have h1 : #(univ.filter fun j => v ∈ pv (col j) ∪ rowSet (x 0) g0 j) ≤
          #(univ.filter fun j => v ∈ pv (col j)) +
            #(univ.filter fun j => v ∈ rowSet (x 0) g0 j) := by
        simp only [mem_union]; rw [filter_or]; exact card_union_le _ _
      have := hpvdeg v; have := card_filter_mem_rowSet_le (x 0) g0 hg0i v
      have := hload 1 v hv; omega) (w 1)
  -- row 2
  obtain ⟨g2, hg2m, hg2i, hg2s⟩ := exists_row_assignment (x 2) (hx2 2)
    (fun j => pv (col j) ∪ rowSet (x 0) g0 j ∪ rowSet (x 1) g1 j) (nb 2) (hxrow 2)
    (fun j => by
      have h1 : #((pv (col j) ∪ rowSet (x 0) g0 j ∪ rowSet (x 1) g1 j) ∩ nb 2) ≤
          #(pv (col j) ∩ nb 2) + #(rowSet (x 0) g0 j) + #(rowSet (x 1) g1 j) := by
        rw [union_inter_distrib_right, union_inter_distrib_right]
        refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
          (Nat.add_le_add_left (card_le_card inter_subset_left) _))
          (card_le_card inter_subset_left))
      have := hpv j 2; have := card_rowSet_le (x 0) (hx2 0) g0 j
      have := card_rowSet_le (x 1) (hx2 1) g1 j; have := hcolsum j
      omega)
    (fun v hv => by
      have h1 : #(univ.filter fun j =>
          v ∈ pv (col j) ∪ rowSet (x 0) g0 j ∪ rowSet (x 1) g1 j) ≤
          #(univ.filter fun j => v ∈ pv (col j)) +
            #(univ.filter fun j => v ∈ rowSet (x 0) g0 j) +
            #(univ.filter fun j => v ∈ rowSet (x 1) g1 j) := by
        simp only [mem_union]; rw [filter_or, filter_or]
        exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      have := hpvdeg v; have := card_filter_mem_rowSet_le (x 0) g0 hg0i v
      have := card_filter_mem_rowSet_le (x 1) g1 hg1i v
      have := hload 2 v hv; omega) (w 2)
  set G : Fin 3 → Fin r → Fin 2 → V := fun i => if i = 0 then g0 else if i = 1 then g1 else g2
    with hG
  have hG0 : G 0 = g0 := by simp [hG]
  have hG1 : G 1 = g1 := by simp [hG]
  have hG2 : G 2 = g2 := by simp [hG]
  have hrow : ∀ i, (∀ j k, k.val < x i j → G i j k ∈ nb i ∧ G i j k ∉ pv (col j)) ∧
      (∀ j k j' k', k.val < x i j → k'.val < x i j' → G i j k = G i j' k' → j = j' ∧ k = k') ∧
      (∀ v ∈ nb i, ∃ j k, k.val < x i j ∧ G i j k = v) := by
    intro i
    rcases fin3_cases i with rfl | rfl | rfl
    · rw [hG0]; exact ⟨fun j k hk => hg0m j k hk, hg0i, hg0s⟩
    · rw [hG1]
      exact ⟨fun j k hk => ⟨(hg1m j k hk).1, fun h => (hg1m j k hk).2 (mem_union_left _ h)⟩,
        hg1i, hg1s⟩
    · rw [hG2]
      exact ⟨fun j k hk => ⟨(hg2m j k hk).1,
        fun h => (hg2m j k hk).2 (mem_union_left _ (mem_union_left _ h))⟩, hg2i, hg2s⟩
  -- later rows avoid earlier rows
  have hlt : ∀ i i' j k k', i.val < i'.val → k.val < x i j → k'.val < x i' j →
      G i j k ≠ G i' j k' := by
    intro i i' j k k' hii hk hk' he
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases i' with rfl | rfl | rfl
    all_goals simp at hii
    · rw [hG0, hG1] at he
      exact (hg1m j k' hk').2 (mem_union_right _ (mem_rowSet.mpr ⟨k, hk, he⟩))
    · rw [hG0, hG2] at he
      exact (hg2m j k' hk').2
        (mem_union_left _ (mem_union_right _ (mem_rowSet.mpr ⟨k, hk, he⟩)))
    · rw [hG1, hG2] at he
      exact (hg2m j k' hk').2 (mem_union_right _ (mem_rowSet.mpr ⟨k, hk, he⟩))
  refine ⟨x, G, ⟨hST, hE', hcolsub, hcoldisj, hcolcov, hcolm, hside, hnbcl, hwcl, hwinj, hE'w,
    hx2, fun j => ?_, hxtwo, fun i j k hk => ((hrow i).1 j k hk).1, fun i => (hrow i).2.1,
    fun i => (hrow i).2.2, fun i j k hk => ((hrow i).1 j k hk).2, ?_⟩, ?_⟩
  · have h1 := hxone j
    have h2 := hcol2 j
    simp only [hd] at h1
    omega
  · intro i i' j k k' hii hk hk'
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hii) with h | h
    · exact hlt i i' j k k' h hk hk'
    · exact fun he => hlt i' i j k' k h hk' hk he.symm
  · -- counting the cherries
    have hrows : ∑ i, ∑ j, x i j = ∑ i, #(nb i) := sum_congr rfl fun i _ => hxrow i
    rw [sum_comm] at hrows
    have hcols : ∀ j, ∑ i, x i j = d j + 2 * (if ∃ i, x i j = 2 then 1 else 0) := by
      intro j
      rw [sum_fin3_eq (fun i => hx2 i j), hxone j]
      congr 2
      have := hxtwo j
      split_ifs with h
      · obtain ⟨i, hi⟩ := h
        exact le_antisymm this (card_pos.mpr ⟨i, by simp [hi]⟩)
      · push Not at h
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun i _ => h i
    rw [sum_congr rfl fun j _ => hcols j, sum_add_distrib, ← mul_sum, sum_boole] at hrows
    simp only [Nat.cast_id] at hrows
    omega

end Crit

end CKLOT
