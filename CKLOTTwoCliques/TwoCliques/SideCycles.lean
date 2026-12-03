/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CyclicHamilton
public import CKLOTTwoCliques.TwoCliques.BalancedExtensions
public import CKLOTTwoCliques.TwoCliques.CyclicSystems

/-!
# Hamilton cycles on one side (CKLOT, Lemmas 5.3.2, 5.3.3 and 5.4.1 combined)

* `exists_group_cycles`: in one cyclic system, every fictive matching `F s` inside the home
  cluster `V_{home s}` is completed by a balanced extension `M' s` (arcs of the reserve from
  `V_{home s - 1}` to `V_{home s + 1}`) to a path sequence, and then (Lemma 5.4.1) to a directed
  Hamilton cycle `τ s`; the other arcs of `τ s` are arcs of the cyclic system.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

universe u

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem filter_tail_cl {k : ℕ} {cl : Fin k → Finset X}
    (hdisj : Pairwise fun a b => Disjoint (cl a) (cl b)) {S : Finset (X × X)} {u : Fin k}
    (hS : ∀ a ∈ S, a.1 ∈ cl u) (t : Fin k) :
    S.filter (fun a => a.1 ∈ cl t) = if t = u then S else ∅ := by
  ext a
  simp only [mem_filter]
  split_ifs with h
  · subst h; exact ⟨fun h => h.1, fun h => ⟨h, hS a h⟩⟩
  · simp only [Finset.notMem_empty, iff_false, not_and]
    exact fun ha hat => h (eq_of_mem_cl hdisj hat (hS a ha))

omit [Fintype X] in
theorem filter_head_cl {k : ℕ} {cl : Fin k → Finset X}
    (hdisj : Pairwise fun a b => Disjoint (cl a) (cl b)) {S : Finset (X × X)} {u : Fin k}
    (hS : ∀ a ∈ S, a.2 ∈ cl u) (t : Fin k) :
    S.filter (fun a => a.2 ∈ cl t) = if t = u then S else ∅ := by
  ext a
  simp only [mem_filter]
  split_ifs with h
  · subst h; exact ⟨fun h => h.1, fun h => ⟨h, hS a h⟩⟩
  · simp only [Finset.notMem_empty, iff_false, not_and]
    exact fun ha hat => h (eq_of_mem_cl hdisj hat (hS a ha))

/-- **Hamilton cycles in one cyclic system** extending fictive matchings inside the home clusters
by balanced extensions in the reserve. -/
theorem exists_group_cycles (n : ℕ) (hn : 4 ≤ n + 1) (p ε : ℝ) (hp : 0 < p)
    (hp1 : p ≤ 1 / 16) (hε : 0 < ε) (hε' : ε ≤ 1 / 10240) :
    ∃ N : ℕ, ∀ {X : Type u} [Fintype X] [DecidableEq X] (m q P L r : ℕ) (μ ε' ρ : ℝ)
      (cl : Fin (n + 1) → Finset X) (G : X → X → Prop)
      (h : ∀ t : Fin (n + 1), Fin r →
        (cl ((finRotate (n + 1)).symm t) ≃ cl (finRotate (n + 1) t)))
      (F : Fin q → Finset (X × X)) (home : Fin q → Fin (n + 1)),
      N ≤ m → (∀ t, #(cl t) = m) → (Pairwise fun a b => Disjoint (cl a) (cl b)) →
      (∀ x, ∃ t, x ∈ cl t) →
      (∀ x y, G x y → ∃ t, x ∈ cl t ∧ y ∈ cl (finRotate (n + 1) t)) →
      (∀ t, ∀ x ∈ cl t, (1 - μ - ε') * m ≤ (#((cl (finRotate (n + 1) t)).filter (G x ·)) : ℝ) ∧
        (#((cl (finRotate (n + 1) t)).filter (G x ·)) : ℝ) ≤ (1 - μ + ε') * m) →
      (∀ t, ∀ y ∈ cl (finRotate (n + 1) t), (1 - μ - ε') * m ≤ (#((cl t).filter (G · y)) : ℝ) ∧
        (#((cl t).filter (G · y)) : ℝ) ≤ (1 - μ + ε') * m) →
      (∀ t c c' x, (h t c x : X) = h t c' x → c = c') →
      (∀ s, ∀ a ∈ F s, a.1 ∈ cl (home s) ∧ a.2 ∈ cl (home s)) →
      (∀ s, ∀ a ∈ F s, ∀ b ∈ F s, a ≠ b → a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2) →
      (∀ s, ∀ a ∈ F s, a.1 ≠ a.2) → (∀ s, #(F s) ≤ L) →
      (∀ i, #(univ.filter fun s => home s = i) ≤ P) → P ≤ r * (m / L) →
      0 ≤ μ → 0 ≤ ε' → μ + ε' ≤ ε ^ 2 / 4 → (P : ℝ) ≤ ε ^ 2 * p * m / 4 →
      ((2 * L : ℕ) : ℝ) ≤ m / 16 → ε' + 2 * p + (2 * P + 2) / m ≤ ρ / 8 → ρ ≤ 1 / 8 →
      (q : ℝ) ≤ (1 - μ - ρ) * m → 256 / p ^ 2 ≤ m →
      ∃ τ : Fin q → Equiv.Perm X, ∃ M' : Fin q → Finset (X × X),
        (∀ s x y, (τ s).SameCycle x y) ∧
        (∀ s, ∀ a ∈ F s, τ s a.1 = a.2) ∧
        (∀ s, ∀ a ∈ M' s, τ s a.1 = a.2 ∧
          ∃ hx : a.1 ∈ cl ((finRotate (n + 1)).symm (home s)), ∃ c,
            (h (home s) c ⟨a.1, hx⟩ : X) = a.2) ∧
        (∀ s x, (∀ a ∈ F s, a.1 ≠ x) → (∀ a ∈ M' s, a.1 ≠ x) → G x (τ s x)) ∧
        (∀ s s', s ≠ s' → Disjoint (M' s) (M' s')) ∧
        (∀ s s' x, s ≠ s' → (∀ a ∈ F s, a.1 ≠ x) → (∀ a ∈ M' s, a.1 ≠ x) →
          (∀ a ∈ F s', a.1 ≠ x) → (∀ a ∈ M' s', a.1 ≠ x) → τ s x ≠ τ s' x) := by
  obtain ⟨N, hN⟩ := exists_cyclic_hamilton.{u} n hn p ε hp hp1 hε hε'
  refine ⟨N, ?_⟩
  intro X _ _ m q P L r μ ε' ρ cl G h F home hNm hcard hdisj hcov hG hGout hGin hdis hFcl hFm
    hFl hFL hP hPr hμ hε'0 hμε hPε hLm hρ hρ8 hq hm
  have hnxa : ∀ t, (finRotate (n + 1)) t = t + 1 := finRotate_apply
  have h1 : ∀ i : Fin (n + 1), (finRotate (n + 1)) i ≠ i := fun i => by
    rw [hnxa]; exact fin_add_one_ne (by omega) i
  have h2 : ∀ i : Fin (n + 1), (finRotate (n + 1)).symm i ≠ i := fun i e => h1 i (by
    conv_lhs => rw [← e]
    simp)
  have h3 : ∀ i : Fin (n + 1), (finRotate (n + 1)).symm i ≠ (finRotate (n + 1)) i := fun i e => by
    have : (finRotate (n + 1)) ((finRotate (n + 1)) i) = i := by rw [← e]; simp
    rw [hnxa, hnxa] at this
    exact fin_add_two_ne (by omega) i this
  obtain ⟨M', hM'1, hM'2, hM'3, hM'4⟩ := exists_balanced_extension cl hcard hdisj h hdis F home
    hFL hP hPr
  have hM'head : ∀ s, ∀ a ∈ M' s, a.2 ∈ cl ((finRotate (n + 1)) (home s)) := by
    intro s a ha
    obtain ⟨-, c, hx, hc⟩ := (hM'1 s a ha)
    rw [← hc]
    exact (h (home s) c ⟨a.1, hx⟩).2
  have hM'tail : ∀ s, ∀ a ∈ M' s, a.1 ∈ cl ((finRotate (n + 1)).symm (home s)) := fun s a ha => (hM'1 s a ha).1
  have hFM' : ∀ s, Disjoint (F s) (M' s) := by
    intro s
    rw [disjoint_left]
    intro a haF haM
    exact h2 (home s) (eq_of_mem_cl hdisj (hM'tail s a haM) (hFcl s a haF).1)
  set PS : Fin q → Finset (X × X) := fun s => F s ∪ M' s with hPSdef
  have hPS : IsCyclicPS cl PS home := by
    refine ⟨fun s a ha => ?_, fun s a ha => ?_, fun s a ha b hb hab => ?_, fun s a ha => ?_,
      fun s t => ?_⟩
    · rcases mem_union.mp ha with ha | ha
      · exact Or.inl (hFcl s a ha).1
      · exact Or.inr (hM'tail s a ha)
    · rcases mem_union.mp ha with ha | ha
      · exact Or.inl (hFcl s a ha).2
      · exact Or.inr (hM'head s a ha)
    · have nF : ∀ a ∈ F s, ∀ b ∈ M' s, ∀ x y, x = a.1 ∨ x = a.2 → y = b.1 ∨ y = b.2 → x ≠ y := by
        intro a ha b hb x y hx hy hxy
        have hxc : x ∈ cl (home s) := by
          rcases hx with rfl | rfl
          · exact (hFcl s a ha).1
          · exact (hFcl s a ha).2
        rcases hy with rfl | rfl
        · exact h2 _ (eq_of_mem_cl hdisj (hM'tail s b hb) (hxy ▸ hxc))
        · exact h1 _ (eq_of_mem_cl hdisj (hM'head s b hb) (hxy ▸ hxc))
      rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
      · exact hFm s a ha b hb hab
      · exact ⟨nF a ha b hb _ _ (Or.inl rfl) (Or.inl rfl), nF a ha b hb _ _ (Or.inl rfl) (Or.inr rfl),
          nF a ha b hb _ _ (Or.inr rfl) (Or.inl rfl), nF a ha b hb _ _ (Or.inr rfl) (Or.inr rfl)⟩
      · exact ⟨fun e => nF b hb a ha _ _ (Or.inl rfl) (Or.inl rfl) e.symm,
          fun e => nF b hb a ha _ _ (Or.inr rfl) (Or.inl rfl) e.symm,
          fun e => nF b hb a ha _ _ (Or.inl rfl) (Or.inr rfl) e.symm,
          fun e => nF b hb a ha _ _ (Or.inr rfl) (Or.inr rfl) e.symm⟩
      · refine ⟨fun e => hab (hM'3 s a ha b hb (Or.inl e)), fun e => ?_, fun e => ?_,
          fun e => hab (hM'3 s a ha b hb (Or.inr e))⟩
        · exact h3 _ (eq_of_mem_cl hdisj (hM'tail s a ha) (e ▸ hM'head s b hb))
        · exact h3 _ (eq_of_mem_cl hdisj (hM'tail s b hb) (e ▸ hM'head s a ha))
    · rcases mem_union.mp ha with ha | ha
      · exact hFl s a ha
      · exact fun e => h3 _ (eq_of_mem_cl hdisj (hM'tail s a ha) (e ▸ hM'head s a ha))
    · have hu : ∀ (p : X × X → Prop) [DecidablePred p], #((PS s).filter p) = #((F s).filter p) + #((M' s).filter p) := by
        intro p _
        rw [hPSdef, filter_union, card_union_of_disjoint (disjoint_filter_filter (hFM' s))]
      rw [hu, hu, filter_tail_cl hdisj (fun a ha => (hFcl s a ha).1),
        filter_tail_cl hdisj (hM'tail s), filter_head_cl hdisj (fun a ha => (hFcl s a ha).2),
        filter_head_cl hdisj (hM'head s)]
      have e1 : ((finRotate (n + 1)) t = home s) ↔ t = (finRotate (n + 1)).symm (home s) := by
        constructor
        · intro e; rw [← e]; simp
        · intro e; rw [e]; simp
      have e2 : ((finRotate (n + 1)) t = (finRotate (n + 1)) (home s)) ↔ t = home s := (finRotate (n + 1)).injective.eq_iff
      by_cases ht : t = home s
      · subst ht
        simp only [Ne.symm (h2 _), h1 _, ite_true, ite_false, card_empty,
          add_zero, zero_add, hM'2]
      · by_cases ht' : t = (finRotate (n + 1)).symm (home s)
        · subst ht'
          simp only [Equiv.apply_symm_apply, h2 _, Ne.symm (h1 _), ite_true,
            ite_false, card_empty, add_zero, zero_add, hM'2]
        · have hn1 : (finRotate (n + 1)) t ≠ home s := fun e => ht' (e1.mp e)
          have hn2 : (finRotate (n + 1)) t ≠ (finRotate (n + 1)) (home s) := fun e => ht (e2.mp e)
          simp only [ht, ht', hn1, hn2, ite_false, card_empty]
  have he₀ : ∀ s t, #((PS s).filter (·.2 ∈ cl t)) ≤ 2 * L := by
    intro s t
    refine (card_filter_le _ _).trans ((card_union_le _ _).trans ?_)
    rw [hM'2]; have := hFL s; omega
  obtain ⟨τ, hτ1, hτ2, hτ3, hτ4⟩ := hN m q P (2 * L) μ ε' ρ cl G PS home hNm hcard hdisj hcov
    hG hGout hGin hPS he₀ hP hμ hε'0 hμε hPε hLm hρ hρ8 hq hm
  have hnt : ∀ s x, (∀ a ∈ F s, a.1 ≠ x) → (∀ a ∈ M' s, a.1 ≠ x) → ∀ a ∈ PS s, a.1 ≠ x := by
    intro s x hF hM a ha
    rcases mem_union.mp ha with ha | ha
    · exact hF a ha
    · exact hM a ha
  refine ⟨τ, M', hτ1, fun s a ha => hτ2 s a (mem_union_left _ ha), fun s a ha => ?_,
    fun s x hF hM => hτ3 s x (hnt s x hF hM), hM'4, fun s s' x hss hF hM hF' hM' =>
      hτ4 s s' x hss (hnt s x hF hM) (hnt s' x hF' hM')⟩
  obtain ⟨hx, c, hx', hc⟩ := hM'1 s a ha
  exact ⟨hτ2 s a (mem_union_right _ ha), hx', c, hc⟩

omit [Fintype X] [DecidableEq X] in
theorem card_filter_split_on {Y : Finset X} {A B C : X → Prop} [DecidablePred A]
    [DecidablePred B] [DecidablePred C] (hC : ∀ y ∈ Y, C y ↔ A y ∧ ¬ B y)
    (hBA : ∀ y ∈ Y, B y → A y) : #(Y.filter C) + #(Y.filter B) = #(Y.filter A) := by
  have e1 : Y.filter C = (Y.filter A).filter (fun y => ¬ B y) := by
    ext y
    simp only [mem_filter]
    constructor
    · rintro ⟨hy, h⟩; exact ⟨⟨hy, ((hC y hy).mp h).1⟩, ((hC y hy).mp h).2⟩
    · rintro ⟨⟨hy, h1⟩, h2⟩; exact ⟨hy, (hC y hy).mpr ⟨h1, h2⟩⟩
  have e2 : Y.filter B = (Y.filter A).filter B := by
    ext y
    simp only [mem_filter]
    exact ⟨fun h => ⟨⟨h.1, hBA y h.1 h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [e1, e2, add_comm]
  exact card_filter_add_card_filter_not _

theorem fin_add_four_ne {n : ℕ} (hn : 5 ≤ n + 1) (t : Fin (n + 1)) : t + 1 + 1 + 1 + 1 ≠ t := by
  intro h
  have h1 : (1 : Fin (n + 1)) + 1 + 1 + 1 = 0 := by
    have := congrArg (fun x => x - t) h
    simpa only [add_assoc, add_sub_cancel_left, sub_self] using this
  have := congrArg Fin.val h1
  rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n + 1),
    Nat.mod_eq_of_lt (by omega : 1 + 1 < n + 1), Nat.mod_eq_of_lt (by omega : 1 + 1 + 1 < n + 1),
    Nat.mod_eq_of_lt (by omega : 1 + 1 + 1 + 1 < n + 1), Fin.val_zero] at this
  omega

open OverfullWork.PrunedCore in
theorem neighboursIn_eq_card_filter (G : SimpleGraph X) [DecidableRel G.Adj] (T : Finset X)
    (x : X) : neighboursIn G T x = #(T.filter (G.Adj x ·)) := by
  unfold neighboursIn
  congr 1
  ext y
  simp only [mem_filter, SimpleGraph.mem_neighborFinset]
  tauto

open OverfullWork.PrunedCore in
/-- **Edge-disjoint Hamilton cycles on one side** (Lemmas 5.3.2, 5.3.3 and 5.4.1 combined): the
clusters `A_1, …, A_K` (`K = 2K' + 1`) of a dense graph `G` are arranged along the `K'` Walecki
cyclic orders; the fictive matching `F s` lies in the cluster `A_{c s}` and is assigned to the
Walecki group `grp s`. Then there are directed Hamilton cycles `τ s` containing `F s`, whose other
arcs are edges of `G`, and no edge of `G` is used by two of them. -/
theorem exists_side_cycles (K' : ℕ) (hK' : 2 ≤ K') (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1 / 16) :
    ∃ N : ℕ, ∀ {X : Type u} [Fintype X] [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj]
      (m Nq P L r : ℕ) (θ ρ : ℝ) (Acl : Fin (2 * K' + 1) → Finset X)
      (F : Fin Nq → Finset (X × X)) (c : Fin Nq → Fin (2 * K' + 1)) (grp : Fin Nq → Fin K'),
      N ≤ m → (∀ a, #(Acl a) = m) → (Pairwise fun a b => Disjoint (Acl a) (Acl b)) →
      (∀ x, ∃ a, x ∈ Acl a) →
      (∀ a b, a ≠ b → ∀ v ∈ Acl a, (1 - θ) * m ≤ (#((Acl b).filter (G.Adj v ·)) : ℝ)) →
      (∀ s, ∀ e ∈ F s, e.1 ∈ Acl (c s) ∧ e.2 ∈ Acl (c s)) →
      (∀ s, ∀ e ∈ F s, ∀ e' ∈ F s, e ≠ e' →
        e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2) →
      (∀ s, ∀ e ∈ F s, e.1 ≠ e.2) → (∀ s, #(F s) ≤ L) →
      (∀ j i, #(univ.filter fun s => grp s = j ∧ c s = i) ≤ P) → P ≤ r * (m / L) →
      0 ≤ θ → θ + ((K' * r : ℕ) : ℝ) / m ≤ (1 / 10240) ^ 2 / 4 →
      (P : ℝ) ≤ (1 / 10240) ^ 2 * p * m / 4 → ((2 * L : ℕ) : ℝ) ≤ m / 16 →
      θ + 2 * p + (2 * P + 2) / m ≤ ρ / 8 → ρ ≤ 1 / 8 →
      (∀ j, (#(univ.filter fun s => grp s = j) : ℝ) ≤ (1 - ((K' * r : ℕ) : ℝ) / m - ρ) * m) →
      256 / p ^ 2 ≤ m →
      ∃ τ : Fin Nq → Equiv.Perm X, (∀ s x y, (τ s).SameCycle x y) ∧
        (∀ s, ∀ e ∈ F s, τ s e.1 = e.2) ∧
        (∀ s x, (∀ e ∈ F s, e.1 ≠ x) → G.Adj x (τ s x)) ∧
        (∀ s t x y, s ≠ t → (∀ e ∈ F s, e.1 ≠ x) → τ s x = y →
          ((∀ e ∈ F t, e.1 ≠ x) → τ t x ≠ y) ∧ ((∀ e ∈ F t, e.1 ≠ y) → τ t y ≠ x)) := by
  obtain ⟨N, hN⟩ := exists_group_cycles.{u} (2 * K') (by omega) p (1 / 10240) hp hp1
    (by norm_num) le_rfl
  refine ⟨N, ?_⟩
  intro X _ _ G _ m Nq P L r θ ρ Acl F c grp hNm hcard hdisj hcov hdeg hFcl hFm hFl hFL hP hPr
    hθ hθr hPε hLm hρ hρ8 hq hm
  have hrot : ∀ t : Fin (2 * K' + 1), finRotate (2 * K' + 1) t = t + 1 := finRotate_apply
  have hr1 : ∀ t : Fin (2 * K' + 1), finRotate (2 * K' + 1) t ≠ t := fun t => by
    rw [hrot]; exact fin_add_one_ne (by omega) t
  have hr2 : ∀ t : Fin (2 * K' + 1),
      (finRotate (2 * K' + 1)).symm t ≠ finRotate (2 * K' + 1) t := fun t e => by
    have : finRotate (2 * K' + 1) (finRotate (2 * K' + 1) t) = t := by rw [← e]; simp
    rw [hrot, hrot] at this
    exact fin_add_two_ne (by omega) t this
  have hm0 : (0 : ℝ) < m := by
    have : (0 : ℝ) < 256 / p ^ 2 := by positivity
    linarith
  -- Walecki cyclic orders and the reserves
  obtain ⟨e, -, hedis⟩ := exists_cyclic_orders K' (by omega)
  have hsmallR : (θ * m + (K' * r : ℕ) : ℝ) ≤ m / 4 := by
    have h1 := mul_le_mul_of_nonneg_right hθr hm0.le
    rw [add_mul, div_mul_cancel₀ _ hm0.ne'] at h1
    linarith
  set δ := ⌈(1 - θ) * (m : ℝ)⌉₊ with hδdef
  have hδ : ∀ a b, a ≠ b → ∀ v ∈ Acl a, δ ≤ neighboursIn G (Acl b) v := by
    intro a b hab v hv
    rw [neighboursIn_eq_card_filter]
    exact Nat.ceil_le.mpr (hdeg a b hab v hv)
  have hsmall : m + 2 * (K' * r) ≤ 2 * δ := by
    have h1 : (1 - θ) * (m : ℝ) ≤ δ := Nat.le_ceil _
    have h2 : (m : ℝ) + 2 * ((K' * r : ℕ) : ℝ) ≤ 2 * δ := by linarith
    exact_mod_cast h2
  obtain ⟨g, hgadj, hgsymm, hgdis⟩ := exists_reserves G Acl hcard hδ hsmall
  -- the cyclic systems
  obtain ⟨Gd, hGd⟩ : ∃ Gd : Fin K' → X → X → Prop, ∀ j x y, Gd j x y ↔
      G.Adj x y ∧ ¬ IsReserved g x y ∧
        ∃ t, x ∈ Acl (e j t) ∧ y ∈ Acl (e j (finRotate (2 * K' + 1) t)) :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  have hresG : ∀ x y, IsReserved g x y → G.Adj x y := fun x y h => IsReserved.adj g hgadj h
  have hresS : ∀ x y, IsReserved g x y → IsReserved g y x := fun x y h => IsReserved.symm g hgsymm h
  set μ : ℝ := ((K' * r : ℕ) : ℝ) / m with hμ
  have hμm : μ * m = ((K' * r : ℕ) : ℝ) := by rw [hμ, div_mul_cancel₀ _ hm0.ne']
  have hμ0 : 0 ≤ μ := by positivity
  -- the groups of path sequences
  obtain ⟨q, ι, -⟩ : ∃ (q : Fin K' → ℕ) (ι : ∀ j, Fin (q j) ≃ {s // grp s = j}), True :=
    ⟨_, fun j => (Fintype.equivFin _).symm, trivial⟩
  have hqc : ∀ j, q j = #(univ.filter fun s => grp s = j) := by
    intro j
    rw [← Fintype.card_subtype, ← Fintype.card_congr (ι j), Fintype.card_fin]
  have hej : ∀ j t t', t ≠ t' → e j t ≠ e j t' := fun j t t' h h' => h ((e j).injective h')
  have hgroup : ∀ j, ∃ τ' : Fin (q j) → Equiv.Perm X, ∃ M' : Fin (q j) → Finset (X × X),
      (∀ s x y, (τ' s).SameCycle x y) ∧
      (∀ s, ∀ a ∈ F (ι j s), τ' s a.1 = a.2) ∧
      (∀ s, ∀ a ∈ M' s, τ' s a.1 = a.2 ∧
        ∃ hx : a.1 ∈ Acl (e j ((finRotate (2 * K' + 1)).symm ((e j).symm (c (ι j s))))), ∃ c',
          (g j (e j ((finRotate (2 * K' + 1)).symm ((e j).symm (c (ι j s)))))
            (e j (finRotate (2 * K' + 1) ((e j).symm (c (ι j s))))) c' ⟨a.1, hx⟩ : X) = a.2) ∧
      (∀ s x, (∀ a ∈ F (ι j s), a.1 ≠ x) → (∀ a ∈ M' s, a.1 ≠ x) → Gd j x (τ' s x)) ∧
      (∀ s s', s ≠ s' → Disjoint (M' s) (M' s')) ∧
      (∀ s s' x, s ≠ s' → (∀ a ∈ F (ι j s), a.1 ≠ x) → (∀ a ∈ M' s, a.1 ≠ x) →
        (∀ a ∈ F (ι j s'), a.1 ≠ x) → (∀ a ∈ M' s', a.1 ≠ x) → τ' s x ≠ τ' s' x) := by
    intro j
    -- degrees in the cyclic system
    have hout : ∀ t, ∀ x ∈ Acl (e j t),
        (#((Acl (e j (finRotate (2 * K' + 1) t))).filter (Gd j x ·)) : ℝ) +
          ((K' * r : ℕ) : ℝ) = #((Acl (e j (finRotate (2 * K' + 1) t))).filter (G.Adj x ·)) := by
      intro t x hx
      have hab : e j t ≠ e j (finRotate (2 * K' + 1) t) := hej j _ _ (hr1 t).symm
      have hsplit := card_filter_split_on (Y := Acl (e j (finRotate (2 * K' + 1) t)))
        (A := (G.Adj x ·)) (B := (IsReserved g x ·)) (C := (Gd j x ·))
        (fun y hy => by
          rw [hGd]
          exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, t, hx, hy⟩⟩)
        (fun y _ h => hresG x y h)
      rw [card_reserved g hdisj hgdis hab hx] at hsplit
      exact_mod_cast hsplit
    have hin : ∀ t, ∀ y ∈ Acl (e j (finRotate (2 * K' + 1) t)),
        (#((Acl (e j t)).filter (Gd j · y)) : ℝ) + ((K' * r : ℕ) : ℝ) =
          #((Acl (e j t)).filter (G.Adj y ·)) := by
      intro t y hy
      have hab : e j (finRotate (2 * K' + 1) t) ≠ e j t := hej j _ _ (hr1 t)
      have hsplit := card_filter_split_on (Y := Acl (e j t))
        (A := (G.Adj y ·)) (B := (IsReserved g y ·)) (C := (Gd j · y))
        (fun x hx => by
          rw [hGd]
          exact ⟨fun h => ⟨h.1.symm, fun h' => h.2.1 (hresS y x h')⟩,
            fun h => ⟨h.1.symm, fun h' => h.2 (hresS x y h'), t, hx, hy⟩⟩)
        (fun x _ h => hresG y x h)
      rw [card_reserved g hdisj hgdis hab hy] at hsplit
      exact_mod_cast hsplit
    have hθm := mul_nonneg hθ hm0.le
    obtain ⟨τ', M', h1, h2, h3, h4, h5, h6⟩ := hN m (q j) P L r μ θ ρ (fun t => Acl (e j t)) (Gd j)
      (fun t c' => g j (e j ((finRotate (2 * K' + 1)).symm t)) (e j (finRotate (2 * K' + 1) t)) c')
      (fun i => F (ι j i)) (fun i => (e j).symm (c (ι j i)))
      hNm (fun t => hcard _) (fun a b hab => hdisj (hej j a b hab))
      (fun x => by
        obtain ⟨a, ha⟩ := hcov x
        exact ⟨(e j).symm a, by simpa using ha⟩)
      (fun x y h => ((hGd j x y).mp h).2.2)
      (fun t x hx => by
        have k1 := hout t x hx
        have k2 := hdeg _ _ (hej j _ _ (hr1 t).symm) x hx
        have k3 : (#((Acl (e j (finRotate (2 * K' + 1) t))).filter (G.Adj x ·)) : ℝ) ≤ m := by
          have := card_filter_le (Acl (e j (finRotate (2 * K' + 1) t))) (G.Adj x ·)
          rw [hcard] at this
          exact_mod_cast this
        constructor <;> linarith)
      (fun t y hy => by
        have k1 := hin t y hy
        have k2 := hdeg _ _ (hej j _ _ (hr1 t)) y hy
        have k3 : (#((Acl (e j t)).filter (G.Adj y ·)) : ℝ) ≤ m := by
          have := card_filter_le (Acl (e j t)) (G.Adj y ·)
          rw [hcard] at this
          exact_mod_cast this
        constructor <;> linarith)
      (fun t c' c'' x hxy => (hgdis j j _ _ c' c'' x (hej j _ _ (hr2 t)) hxy).2)
      (fun s a ha => by simpa only [Equiv.apply_symm_apply] using hFcl _ a ha)
      (fun s => hFm _) (fun s => hFl _) (fun s => hFL _)
      (fun i => by
        refine le_trans ?_ (hP j (e j i))
        refine card_le_card_of_injOn (fun s => (ι j s : Fin Nq)) (fun s hs => ?_)
          (fun s _ s' _ h => (ι j).injective (Subtype.ext h))
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hs ⊢
        exact ⟨(ι j s).2, (Equiv.symm_apply_eq _).mp hs⟩)
      hPr hμ0 hθ (by linarith) hPε hLm hρ hρ8 (by rw [hqc j]; exact hq j) hm
    exact ⟨τ', M', h1, h2, h3, h4, h5, h6⟩
  choose τg M'g hg1 hg2 hg3 hg4 hg5 hg6 using hgroup
  -- the reserve arcs
  obtain ⟨RA, hRA⟩ : ∃ RA : Fin K' → X → X → Prop, ∀ j x y, RA j x y ↔
      ∃ a b c', ∃ hx : x ∈ Acl a, a ≠ b ∧ (g j a b c' ⟨x, hx⟩ : X) = y :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  have hRAres : ∀ j x y, RA j x y → IsReserved g x y := by
    intro j x y h
    obtain ⟨a, b, c', hx, hab, h⟩ := (hRA j x y).mp h
    exact ⟨j, a, b, c', hx, hab, h⟩
  have hRAs : ∀ j x y, RA j x y → RA j y x := by
    intro j x y h
    obtain ⟨a, b, c', hx, hab, rfl⟩ := (hRA j x y).mp h
    exact (hRA j _ x).mpr ⟨b, a, c', (g j a b c' ⟨x, hx⟩).2, hab.symm, by
      rw [hgsymm j a b c' hab]; simp⟩
  have hRAu : ∀ j j' x y, RA j x y → RA j' x y → j = j' := by
    intro j j' x y h h'
    obtain ⟨a, b, c1, hx, hab, h1⟩ := (hRA j x y).mp h
    obtain ⟨a', b', c2, hx', hab', h2⟩ := (hRA j' x y).mp h'
    have hyb : y ∈ Acl b := by rw [← h1]; exact Subtype.prop _
    have hyb' : y ∈ Acl b' := by rw [← h2]; exact Subtype.prop _
    have ha : a = a' := eq_of_mem_cl hdisj hx hx'
    have hb : b = b' := eq_of_mem_cl hdisj hyb hyb'
    subst ha hb
    exact (hgdis _ _ _ _ _ _ ⟨x, hx⟩ hab (h1.trans h2.symm)).1
  -- reindexing
  set ixj : ∀ j s, grp s = j → Fin (q j) := fun j s h => (ι j).symm ⟨s, h⟩ with hixj
  have hιix : ∀ j s h, ((ι j (ixj j s h)) : Fin Nq) = s := by intro j s h; simp [hixj]
  have hcongr : ∀ j j' (_ : j = j') s (hs : grp s = j) (hs' : grp s = j'),
      τg j (ixj j s hs) = τg j' (ixj j' s hs') ∧ M'g j (ixj j s hs) = M'g j' (ixj j' s hs') := by
    intro j j' h
    subst h
    intro s hs hs'
    exact ⟨rfl, rfl⟩
  have hixinj : ∀ j s s' hs hs', ixj j s hs = ixj j s' hs' → s = s' := by
    intro j s s' hs hs' h
    have := congrArg (fun i => ((ι j i) : Fin Nq)) h
    simpa only [hιix] using this
  set τ : Fin Nq → Equiv.Perm X := fun s => τg (grp s) (ixj (grp s) s rfl) with hτ
  set M : Fin Nq → Finset (X × X) := fun s => M'g (grp s) (ixj (grp s) s rfl) with hM
  have hFs : ∀ s j (h : grp s = j), F (ι j (ixj j s h)) = F s := fun s j h => by rw [hιix]
  have P2 : ∀ s, ∀ a ∈ F s, τ s a.1 = a.2 := fun s a ha =>
    hg2 (grp s) (ixj (grp s) s rfl) a (by rw [hFs]; exact ha)
  have hnF : ∀ s j (h : grp s = j) x, (∀ a ∈ F s, a.1 ≠ x) →
      ∀ a ∈ F (ι j (ixj j s h)), a.1 ≠ x := fun s j h x hx => by rw [hFs]; exact hx
  -- classification of the real arcs
  have hclass : ∀ s x, (∀ a ∈ F s, a.1 ≠ x) →
      (RA (grp s) x (τ s x) ∧ (x, τ s x) ∈ M s ∧ ∃ h0, x ∈ Acl (e (grp s)
        ((finRotate (2 * K' + 1)).symm h0)) ∧ τ s x ∈ Acl (e (grp s) (finRotate (2 * K' + 1) h0))) ∨
      (Gd (grp s) x (τ s x) ∧ ∀ a ∈ M s, a.1 ≠ x) := by
    intro s x hx
    by_cases hMx : ∃ a ∈ M s, a.1 = x
    · obtain ⟨a, ha, rfl⟩ := hMx
      obtain ⟨hτa, hx', c', hc'⟩ := hg3 _ _ a ha
      have hτa' : τ s a.1 = a.2 := hτa
      left
      refine ⟨(hRA _ _ _).mpr ⟨_, _, c', hx', hej _ _ _ (hr2 _), hc'.trans hτa'.symm⟩, ?_,
        _, hx', ?_⟩
      · rw [hτa']; exact ha
      · rw [hτa', ← hc']; exact Subtype.prop _
    · push Not at hMx
      right
      exact ⟨hg4 _ _ x (hnF s _ rfl x hx) hMx, hMx⟩
  have P3 : ∀ s x, (∀ a ∈ F s, a.1 ≠ x) → G.Adj x (τ s x) := by
    intro s x hx
    rcases hclass s x hx with ⟨hR, -⟩ | ⟨hG, -⟩
    · exact hresG _ _ (hRAres _ _ _ hR)
    · exact ((hGd _ _ _).mp hG).1
  have hP5 : ∀ s t, s ≠ t → grp s = grp t → Disjoint (M s) (M t) := by
    intro s t hst hgg
    have e2 := (hcongr (grp t) (grp s) hgg.symm t rfl hgg.symm).2
    show Disjoint (M'g (grp s) (ixj (grp s) s rfl)) (M'g (grp t) (ixj (grp t) t rfl))
    rw [e2]
    exact hg5 _ _ _ (fun h => hst (hixinj _ _ _ _ _ h))
  have hP6 : ∀ s t x, s ≠ t → grp s = grp t → (∀ a ∈ F s, a.1 ≠ x) → (∀ a ∈ M s, a.1 ≠ x) →
      (∀ a ∈ F t, a.1 ≠ x) → (∀ a ∈ M t, a.1 ≠ x) → τ s x ≠ τ t x := by
    intro s t x hst hgg h1 h2 h3 h4
    obtain ⟨e1, e2⟩ := hcongr (grp t) (grp s) hgg.symm t rfl hgg.symm
    show τg (grp s) (ixj (grp s) s rfl) x ≠ τg (grp t) (ixj (grp t) t rfl) x
    rw [e1]
    refine hg6 _ _ _ x (fun h => hst (hixinj _ _ _ _ _ h)) (hnF s _ rfl x h1) h2
      (hnF t _ hgg.symm x h3) ?_
    have h4' : ∀ a ∈ M'g (grp t) (ixj (grp t) t rfl), a.1 ≠ x := h4
    rw [e2] at h4'
    exact h4'
  refine ⟨τ, fun s => hg1 _ _, P2, P3, fun s t x y hst hxs hy => ⟨fun hxt hyt => ?_,
    fun hyt hxt => ?_⟩⟩
  · -- the arc `x → y` used twice
    rcases hclass s x hxs with ⟨hRs, hMs, -⟩ | ⟨hGs, hMs⟩ <;>
      rcases hclass t x hxt with ⟨hRt, hMt, -⟩ | ⟨hGt, hMt⟩
    · rw [hy] at hRs hMs
      rw [hyt] at hRt hMt
      have hgg := hRAu _ _ _ _ hRs hRt
      exact disjoint_left.mp (hP5 s t hst hgg) hMs hMt
    · rw [hy] at hRs
      rw [hyt] at hGt
      exact ((hGd _ _ _).mp hGt).2.1 (hRAres _ _ _ hRs)
    · rw [hy] at hGs
      rw [hyt] at hRt
      exact ((hGd _ _ _).mp hGs).2.1 (hRAres _ _ _ hRt)
    · rw [hy] at hGs
      rw [hyt] at hGt
      obtain ⟨-, -, t1, hx1, hy1⟩ := (hGd _ _ _).mp hGs
      obtain ⟨-, -, t2, hx2, hy2⟩ := (hGd _ _ _).mp hGt
      have hc1 := eq_of_mem_cl hdisj hx1 hx2
      have hc2 := eq_of_mem_cl hdisj hy1 hy2
      obtain ⟨hgg, -⟩ := hedis (grp s) t1 (grp t) t2 (by rw [hc1, hc2])
      exact hP6 s t x hst hgg hxs hMs hxt hMt (hy.trans hyt.symm)
  · -- the arc `x → y` of `τ s` and the arc `y → x` of `τ t`
    rcases hclass s x hxs with ⟨hRs, hMs, h1, hx1, hy1⟩ | ⟨hGs, hMs⟩ <;>
      rcases hclass t y hyt with ⟨hRt, hMt, h2, hy2, hx2⟩ | ⟨hGt, hMt⟩
    · rw [hy] at hRs hy1
      rw [hxt] at hRt hx2
      have hgg := hRAu _ _ _ _ hRs (hRAs _ _ _ hRt)
      rw [hgg] at hx1 hy1
      have k1 := (e (grp t)).injective (eq_of_mem_cl hdisj hx1 hx2)
      have k2 := (e (grp t)).injective (eq_of_mem_cl hdisj hy1 hy2)
      have k3 : h1 = finRotate (2 * K' + 1) (finRotate (2 * K' + 1) h2) := by
        rw [← k1]; simp
      have k4 : h2 = finRotate (2 * K' + 1) (finRotate (2 * K' + 1) h1) := by
        rw [k2]; simp
      rw [k4, hrot, hrot, hrot, hrot] at k3
      exact fin_add_four_ne (by omega) h1 k3.symm
    · rw [hy] at hRs
      rw [hxt] at hGt
      exact ((hGd _ _ _).mp hGt).2.1 (hresS _ _ (hRAres _ _ _ hRs))
    · rw [hy] at hGs
      rw [hxt] at hRt
      exact ((hGd _ _ _).mp hGs).2.1 (hresS _ _ (hRAres _ _ _ hRt))
    · rw [hy] at hGs
      rw [hxt] at hGt
      obtain ⟨-, -, t1, hx1, hy1⟩ := (hGd _ _ _).mp hGs
      obtain ⟨-, -, t2, hy2, hx2⟩ := (hGd _ _ _).mp hGt
      have hc1 := eq_of_mem_cl hdisj hx1 hx2
      have hc2 := eq_of_mem_cl hdisj hy1 hy2
      obtain ⟨hgg, ht12⟩ := hedis (grp s) t1 (grp t) t2 (by rw [hc1, hc2, Sym2.eq_swap])
      rw [hgg, ht12] at hc1
      exact hr1 t2 ((e (grp t)).injective hc1).symm

end CKLOT
