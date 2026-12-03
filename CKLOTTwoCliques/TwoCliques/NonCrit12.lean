/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.NonCrit11

/-!
# Lemma 3.2.5 (CKLOT, §3.2.4)

* `exists_asg325`: all vertices of `V₀` processed (induction with `asg325_insert`);
* `lemma_3_2_5` (**Lemma 3.2.5**): candidates `F t` with pair sets `E t` and own-side pairs `R`
  with `|R_w| + Σ_t d_{E t}(w) = 2N` for `w ∈ V₀` are extended to edge-disjoint exceptional
  systems `J t` (faithful: same `ℓ` and `A'B'`-edges) whose other edges are exactly the pairs of
  `R`, each used once.
-/

@[expose] public section

namespace CKLOT

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

section L325

variable {A A₀ B B₀ : Finset V} {ε₀ : ℝ} {n N c₁ c₂ : ℕ} {F : ℕ → ExcCand V}
  {E : ℕ → Finset (V × V)} {R : Finset (V × V)}

theorem exists_asg325 (hP : IsParts A A₀ B B₀)
    (hF : ∀ t < N, IsESC A A₀ B B₀ ε₀ n (F t))
    (hE : ∀ t < N, ∀ p ∈ E t, p.1 ∈ A ∪ A₀ ∧ p.2 ∈ B ∪ B₀)
    (hFE : ∀ t < N, ∀ e, (∃ l ∈ (F t).paths, e ∈ pathEdges l) ↔ ∃ p ∈ E t, e = s(p.1, p.2))
    (hch : ∀ t < N, ∀ l ∈ (F t).paths, l.IsChain fun u v => (u, v) ∈ E t ∨ (v, u) ∈ E t)
    (hR : ∀ q ∈ R, (q.1 ∈ A₀ ∧ q.2 ∈ A) ∨ (q.1 ∈ B₀ ∧ q.2 ∈ B))
    (hclu : ∀ x ∈ A ∪ B, #(R.filter fun q => q.2 = x) + ∑ t ∈ range N, edgeDeg (E t) x ≤ c₁)
    (hc₂ : ∀ t < N, #((F t).verts.toFinset.filter (· ∈ A ∪ B)) ≤ c₂)
    (hdeg0 : ∀ w ∈ A₀ ∪ B₀,
      #(R.filter fun q => q.1 = w) + ∑ t ∈ range N, edgeDeg (E t) w = 2 * N)
    (hm : ∀ w ∈ A₀ ∪ B₀, 2 * c₁ + (c₂ + 2 * #(A₀ ∪ B₀)) < #(R.filter fun q => q.1 = w)) :
    ∃ φ : V → ℕ → Bool → V, IsAsg325 A₀ B₀ N F R (A₀ ∪ B₀) φ := by
  suffices key : ∀ S ⊆ A₀ ∪ B₀, ∃ φ : V → ℕ → Bool → V, IsAsg325 A₀ B₀ N F R S φ from
    key _ subset_rfl
  intro S hS
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun v _ _ => v, ⟨by simp, by simp, by simp, by simp, by simp⟩⟩
  | insert w S hwS ih =>
    obtain ⟨φ, hφ⟩ := ih ((subset_insert _ _).trans hS)
    have hw := hS (mem_insert_self _ _)
    exact asg325_insert hP hF hE hFE hch hR hclu hc₂ hφ ((subset_insert _ _).trans hS) hw hwS
      (hdeg0 w hw) (hm w hw)

/-- **Lemma 3.2.5.** See the module docstring. The new edges at the slots are matched to the
pairs of `R` by Hall's theorem, one vertex of `V₀` after the other; the conditions are those of
the memoir: `Σ_t d_{F_t}(w) + |R_w| = 2N` on `V₀` (condition (iv)), every cluster vertex has at
most `c₁` edges in `R + Σ_t E t` (condition (v)), every candidate has at most `c₂` cluster
vertices ((ESC3)), and every `w ∈ V₀` has more than `2c₁ + c₂ + 2|V₀|` pairs in `R` (this replaces
condition (iii), which is used in the memoir only to prove it). -/
theorem lemma_3_2_5 (hP : IsParts A A₀ B B₀)
    (hF : ∀ t < N, IsESC A A₀ B B₀ ε₀ (Fintype.card V) (F t) ∧ 0 < (F t).ℓ)
    (hE : ∀ t < N, ∀ p ∈ E t, p.1 ∈ A ∪ A₀ ∧ p.2 ∈ B ∪ B₀)
    (hFE : ∀ t < N, ∀ e, (∃ l ∈ (F t).paths, e ∈ pathEdges l) ↔ ∃ p ∈ E t, e = s(p.1, p.2))
    (hch : ∀ t < N, ∀ l ∈ (F t).paths, l.IsChain fun u v => (u, v) ∈ E t ∨ (v, u) ∈ E t)
    (hEdisj : ∀ s < N, ∀ t < N, s ≠ t → ∀ p ∈ E s, p ∉ E t)
    (hR : ∀ q ∈ R, (q.1 ∈ A₀ ∧ q.2 ∈ A) ∨ (q.1 ∈ B₀ ∧ q.2 ∈ B))
    (hclu : ∀ x ∈ A ∪ B, #(R.filter fun q => q.2 = x) + ∑ t ∈ range N, edgeDeg (E t) x ≤ c₁)
    (hc₂ : ∀ t < N, #((F t).verts.toFinset.filter (· ∈ A ∪ B)) ≤ c₂)
    (hdeg0 : ∀ w ∈ A₀ ∪ B₀,
      #(R.filter fun q => q.1 = w) + ∑ t ∈ range N, edgeDeg (E t) w = 2 * N)
    (hm : ∀ w ∈ A₀ ∪ B₀, 2 * c₁ + (c₂ + 2 * #(A₀ ∪ B₀)) < #(R.filter fun q => q.1 = w)) :
    ∃ J : ℕ → ExcSys V,
      (∀ t < N, IsHES A A₀ B B₀ ε₀ (Fintype.card V) (J t) ∧ (J t).ℓ = (F t).ℓ ∧
        (∀ q ∈ (J t).paths, Link (fun u v => (u, v) ∈ E t ∨ (v, u) ∈ E t ∨ (u, v) ∈ R ∨
          (v, u) ∈ R) q.src q.inner q.tgt) ∧
        (∀ e ∈ (J t).edges, (∃ p ∈ E t, e = s(p.1, p.2)) ∨ ∃ q ∈ R, e = s(q.1, q.2)) ∧
        (∀ p ∈ E t, s(p.1, p.2) ∈ (J t).edges)) ∧
      (∀ q ∈ R, ∃ t < N, s(q.1, q.2) ∈ (J t).edges) ∧
      (∀ s < N, ∀ t < N, s ≠ t → ∀ e ∈ (J s).edges, e ∉ (J t).edges) := by
  classical
  set V₀ := A₀ ∪ B₀ with hV₀def
  have hST := hP.ST
  obtain ⟨φ, hφ⟩ := exists_asg325 hP (fun t ht => (hF t ht).1) hE hFE hch hR hclu hc₂ hdeg0 hm
  have hne : ∀ t < N, ∀ p ∈ (F t).paths, p ≠ [] := fun t ht => (hF t ht).1.ne_nil
  have hs : ∀ t < N, ∀ p ∈ (F t).paths, ∀ u m, p = u :: m → m = [] → u ∈ V₀ := by
    intro t ht p hp u m hpum hm
    subst hpum; subst hm
    exact (hF t ht).1.single _ hp u rfl
  have hRcl : ∀ q ∈ R, q.2 ∉ V₀ := fun q hq hq0 => by
    rcases hR q hq with h | h
    · exact (hP.V₀_not_cluster hq0).1 h.2
    · exact (hP.V₀_not_cluster hq0).2 h.2
  have hRside : ∀ q ∈ R, (q.1 ∈ A ∪ A₀ ∧ q.2 ∈ A ∪ A₀) ∨ (q.1 ∈ B ∪ B₀ ∧ q.2 ∈ B ∪ B₀) := by
    intro q hq
    rcases hR q hq with h | h
    · exact Or.inl ⟨mem_union_right _ h.1, mem_union_left _ h.2⟩
    · exact Or.inr ⟨mem_union_right _ h.1, mem_union_left _ h.2⟩
  let J : ℕ → ExcSys V := fun t =>
    if h : t < N then (F t).extend V₀ (fun v b => φ v t b) (hne t h) else ExcSys.empty
  have hJ : ∀ t (h : t < N), J t = (F t).extend V₀ (fun v b => φ v t b) (hne t h) :=
    fun t h => by simp only [J, h, ↓reduceDIte]
  -- the new edges of `J t`
  have hnew : ∀ t (ht : t < N), ∀ e ∈ (J t).edges, (∃ p ∈ E t, e = s(p.1, p.2)) ∨
      ∃ w b, (F t).Slot V₀ w b ∧ e = s(w, φ w t b) := by
    intro t ht e he
    rw [hJ t ht] at he
    obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp he
    obtain ⟨p, hp, rfl⟩ := (F t).mem_extend_paths V₀ _ (hne t ht) hq
    obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne t ht p hp)
    change e ∈ pathEdges (extList V₀ (fun v b => φ v t b) (u :: m)) at he
    rcases mem_pathEdges_extList (hs t ht _ hp u m rfl) he with h | ⟨hu, rfl⟩ | ⟨hz, rfl⟩
    · exact Or.inl ((hFE t ht e).mp ⟨_, hp, h⟩)
    · exact Or.inr ⟨u, false, ExcCand.slot_head hp rfl hu, Sym2.eq_swap⟩
    · exact Or.inr ⟨_, true, ExcCand.slot_last hp rfl hz, rfl⟩
  have hslotR : ∀ t < N, ∀ w b, (F t).Slot V₀ w b → (w, φ w t b) ∈ R := fun t ht w b hb =>
    hφ.mem w hb.1 t ht b hb
  refine ⟨J, fun t ht => ?_, fun q hq => ?_, fun s hs' t ht hst e he he' => ?_⟩
  · have hFt := (hF t ht).1
    have hcov : IsExcCover A A₀ B B₀ (J t) := by
      rw [hJ t ht]
      refine ExcCand.isExcCover_extend' hP hFt (fun w b hb p hp hx => ?_)
        (fun w b w' b' hb hb' h => ?_) (fun w hw b hb => ?_) (fun w hw b hb => ?_)
      · exact hφ.out w hb.1 t ht b hb (List.mem_flatten.mpr ⟨p, hp, hx⟩)
      · by_cases hww : w = w'
        · subst hww
          exact ⟨rfl, (hφ.inj w hb.1 t ht b t ht b' hb hb' h).2⟩
        · exact absurd h (hφ.sep w hb.1 w' hb'.1 hww t ht b b' hb hb')
      · rcases hR _ (hslotR t ht w b hb) with h | h
        · exact h.2
        · exact absurd h.1 (disjoint_left.mp hP.hA₀B₀ hw)
      · rcases hR _ (hslotR t ht w b hb) with h | h
        · exact absurd hw (disjoint_left.mp hP.hA₀B₀ h.1)
        · exact h.2
    have hℓ : (J t).ℓ = (F t).ℓ := by rw [hJ t ht]; rfl
    have h2ℓ := two_mul_ell_le_eCross hP hFt
    have hcr := hFt.cross
    have hsn : 0 ≤ √ε₀ * Fintype.card V := mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    refine ⟨⟨hcov, hℓ ▸ (hF t ht).2, ?_⟩, hℓ, fun q hq => ?_, fun e he => ?_, fun p hp => ?_⟩
    · rw [hℓ]
      have : ((2 * (F t).ℓ : ℕ) : ℝ) ≤ (F t).eCross (A ∪ A₀) (B ∪ B₀) := by exact_mod_cast h2ℓ
      linarith
    · rw [hJ t ht] at hq
      obtain ⟨p, hp, rfl⟩ := (F t).mem_extend_paths V₀ _ (hne t ht) hq
      obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne t ht p hp)
      show (extList V₀ (fun v b => φ v t b) (u :: m)).IsChain _
      refine isChain_extList' (hs t ht _ hp u m rfl)
        ((hch t ht _ hp).imp fun a b h => h.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h)))
        (fun hu => ?_) (fun hz => ?_)
      · exact Or.inr (Or.inr (Or.inr (hslotR t ht u false (ExcCand.slot_head hp rfl hu))))
      · exact Or.inr (Or.inr (Or.inl (hslotR t ht _ true (ExcCand.slot_last hp rfl hz))))
    · rcases hnew t ht e he with h | ⟨w, b, hb, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨_, hslotR t ht w b hb, rfl⟩
    · obtain ⟨l, hl, hel⟩ := (hFE t ht _).mpr ⟨p, hp, rfl⟩
      rw [hJ t ht]
      refine ExcSys.mem_edges.mpr ⟨_, (F t).extend_mem_paths V₀ _ (hne t ht) hl, ?_⟩
      obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne t ht l hl)
      exact mem_pathEdges_of_infix (infix_extList (hs t ht _ hl u m rfl)) hel
  · obtain ⟨t, ht, b, hb, hφq⟩ := hφ.surj q.1 (by
      rcases hR q hq with h | h
      · exact mem_union_left _ h.1
      · exact mem_union_right _ h.1) q hq rfl
    refine ⟨t, ht, ?_⟩
    rw [hJ t ht, ← hφq]
    exact slot_edge_mem (hne t ht) (hs t ht) hb
  · rcases hnew s hs' e he with ⟨p, hp, rfl⟩ | ⟨w, b, hb, rfl⟩ <;>
      rcases hnew t ht _ he' with ⟨p', hp', heq⟩ | ⟨w', b', hb', heq⟩
    · have : p = p' := by
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext h1 h2
        · exact absurd (h1 ▸ (hE t ht p' hp').2) (disjoint_left.mp hST (hE s hs' p hp).1)
      exact hEdisj s hs' t ht hst p hp (this ▸ hp')
    · exact sym2_eq_cross_false hST (hRside _ (hslotR t ht w' b' hb')) (hE s hs' p hp).1
        (hE s hs' p hp).2 heq.symm
    · exact sym2_eq_cross_false hST (hRside _ (hslotR s hs' w b hb)) (hE t ht p' hp').1
        (hE t ht p' hp').2 heq
    · have hw0 := hb.1
      have hw0' := hb'.1
      have hx := hRcl _ (hslotR s hs' w b hb)
      have hx' := hRcl _ (hslotR t ht w' b' hb')
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1
        exact hst (hφ.inj w hw0 s hs' b t ht b' hb hb' h2).1
      · exact absurd (h1 ▸ hw0) hx'

end L325

end CKLOT
