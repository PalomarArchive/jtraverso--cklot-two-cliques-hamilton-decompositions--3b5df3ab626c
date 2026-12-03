/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CyclicFactors
public import OverfullWork.KuhnOsthusSparseReserveMerge
public import OverfullWork.SinglePairFactorMerge

/-!
# Merging the cycles of a 1-factor (CKLOT, Lemmas 5.4.4 and 5.4.6)

* `orbit_meets_far`: if a permutation winds around the cycle of clusters `V_t → V_{t+1}` except at
  a set of *tails* lying in `V_i ∪ V_{i-1}`, whose images lie in `V_i ∪ V_{i+1}` and are not tails,
  then every orbit meets `V_{i+2}`. So the orbits of the 1-factor extending a path sequence with
  home `i` can all be merged inside the pair `V_{i+2} → V_{i+3}`, which the path sequence does not
  touch.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

universe u

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem fin_add_one_ne {n : ℕ} (hn : 2 ≤ n + 1) (t : Fin (n + 1)) : t + 1 ≠ t := by
  intro h
  have h1 : (1 : Fin (n + 1)) = 0 := by
    have := congrArg (fun x => x - t) h
    simpa only [add_sub_cancel_left, sub_self] using this
  have := congrArg Fin.val h1
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n + 1), Fin.val_zero] at this
  omega

theorem fin_add_two_ne {n : ℕ} (hn : 3 ≤ n + 1) (t : Fin (n + 1)) : t + 1 + 1 ≠ t := by
  intro h
  have h1 : (1 : Fin (n + 1)) + 1 = 0 := by
    have := congrArg (fun x => x - t) h
    simpa only [add_assoc, add_sub_cancel_left, sub_self] using this
  have := congrArg Fin.val h1
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n + 1),
    Nat.mod_eq_of_lt (by omega : 1 + 1 < n + 1), Fin.val_zero] at this
  omega

theorem fin_add_three_ne {n : ℕ} (hn : 4 ≤ n + 1) (t : Fin (n + 1)) : t + 1 + 1 + 1 ≠ t := by
  intro h
  have h1 : (1 : Fin (n + 1)) + 1 + 1 = 0 := by
    have := congrArg (fun x => x - t) h
    simpa only [add_assoc, add_sub_cancel_left, sub_self] using this
  have := congrArg Fin.val h1
  rw [Fin.val_add, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n + 1),
    Nat.mod_eq_of_lt (by omega : 1 + 1 < n + 1), Nat.mod_eq_of_lt (by omega : 1 + 1 + 1 < n + 1),
    Fin.val_zero] at this
  omega

theorem exists_iterate_add_one {n : ℕ} (t s : Fin (n + 1)) :
    ∃ j : ℕ, (fun x : Fin (n + 1) => x + 1)^[j] t = s := by
  suffices h : ∀ d : ℕ, ∀ t s : Fin (n + 1), (s - t).val = d →
      ∃ j : ℕ, (fun x : Fin (n + 1) => x + 1)^[j] t = s from h _ t s rfl
  intro d
  induction d with
  | zero =>
    intro t s h
    refine ⟨0, ?_⟩
    have : s - t = 0 := Fin.ext h
    simp only [Function.iterate_zero, id_eq]
    exact (sub_eq_zero.mp this).symm
  | succ d ih =>
    intro t s h
    have hne : s - t ≠ 0 := fun h' => by rw [h'] at h; simp at h
    obtain ⟨j, hj⟩ := ih (t + 1) s (by
      rw [sub_add_eq_sub_sub, Fin.coe_sub_one]
      simp only [hne, ↓reduceIte, h]
      rfl)
    exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩

omit [Fintype X] in
/-- **Every orbit meets the cluster two steps after the home.** -/
theorem orbit_meets_far {n : ℕ} (hn : 3 ≤ n + 1) (cl : Fin (n + 1) → Finset X)
    (hdisj : Pairwise fun a b => Disjoint (cl a) (cl b)) (hcov : ∀ x, ∃ t, x ∈ cl t)
    (σ : Equiv.Perm X) (i : Fin (n + 1)) (Tails : Finset X)
    (hT : ∀ x ∈ Tails, x ∈ cl i ∨ x ∈ cl ((finRotate (n + 1)).symm i))
    (hstep : ∀ x t, x ∉ Tails → x ∈ cl t → σ x ∈ cl (finRotate (n + 1) t))
    (htail : ∀ x ∈ Tails, (σ x ∈ cl i ∨ σ x ∈ cl (finRotate (n + 1) i)) ∧ σ x ∉ Tails) :
    ∀ x, ∃ w ∈ cl (finRotate (n + 1) (finRotate (n + 1) i)), σ.SameCycle x w := by
  have hnx : ∀ t, finRotate (n + 1) t = t + 1 := finRotate_apply
  -- every orbit reaches `V_{i+1}`
  have claim : ∀ j : ℕ, ∀ x t, x ∈ cl t → (fun s : Fin (n + 1) => s + 1)^[j] t = i + 1 →
      ∃ y ∈ cl (i + 1), σ.SameCycle x y := by
    intro j
    induction j with
    | zero =>
      intro x t hx ht
      simp only [Function.iterate_zero, id_eq] at ht
      exact ⟨x, ht ▸ hx, Equiv.Perm.SameCycle.refl _ _⟩
    | succ j ih =>
      intro x t hx ht
      by_cases hxT : x ∈ Tails
      · obtain ⟨h1, h2⟩ := htail x hxT
        rcases h1 with h1 | h1
        · have h3 := hstep (σ x) i h2 h1
          rw [hnx] at h3
          exact ⟨σ (σ x), h3, (Equiv.Perm.SameCycle.refl σ x).apply_right.apply_right⟩
        · rw [hnx] at h1
          exact ⟨σ x, h1, (Equiv.Perm.SameCycle.refl σ x).apply_right⟩
      · have h1 := hstep x t hxT hx
        rw [hnx] at h1
        rw [Function.iterate_succ_apply] at ht
        obtain ⟨y, hy, hxy⟩ := ih (σ x) (t + 1) h1 ht
        exact ⟨y, hy, (Equiv.Perm.SameCycle.refl σ x).apply_right.trans hxy⟩
  intro x
  obtain ⟨t, hxt⟩ := hcov x
  obtain ⟨j, hj⟩ := exists_iterate_add_one t (i + 1)
  obtain ⟨y, hy, hxy⟩ := claim j x t hxt hj
  -- `y` is not a tail, so its image lies in `V_{i+2}`
  have hyT : y ∉ Tails := by
    intro hyT
    rcases hT y hyT with h | h
    · exact fin_add_one_ne (by omega) i (eq_of_mem_cl hdisj hy h)
    · have h1 := eq_of_mem_cl hdisj hy h
      have h2 : finRotate (n + 1) (i + 1) = i := by rw [h1, Equiv.apply_symm_apply]
      rw [hnx] at h2
      exact fin_add_two_ne hn i h2
  have h3 := hstep y (i + 1) hyT hy
  refine ⟨σ y, ?_, hxy.trans (Equiv.Perm.SameCycle.refl σ y).apply_right⟩
  rw [hnx, hnx]
  rw [hnx] at h3
  exact h3

open OverfullWork.DirectedRobustExpansion in
/-- **Merging all cycles of a 1-factor through one sparse superregular pair** (Lemma 5.4.4 for a
single pair, via PALOMAR-2026-11-22-000032's `exists_cut_merge_of_sparse_superregular_pair`): if
every orbit of `σ` meets `S` and the reserve `H'` from `S` to `σ(S)` (read on `S` through `σ`) is
sparse superregular, then replacing the arcs of `σ` leaving `S` by arcs of `H'` gives a
permutation with a single orbit. -/
theorem exists_merge_through_pair (d ε μ ζ ν τ γ : ℝ) (hd : 0 < d) (hε : 0 < ε) (hε1 : ε < 1)
    (hμ : 0 < μ) (hζ : 0 < ζ) (hν : 0 < ν) (hτ : 2 * ν ≤ τ)
    (hτγ : 16 * τ ≤ γ) (hγ : γ ≤ 1) (hGamma : γ ≤ ζ * d)
    (hScale : 160 * ε ≤ (ζ * μ) ^ 2)
    (hDiscard : 8 * ν ≤ τ * (ζ * d) ^ 2) (hνDensity : ν < (1 - ε) * d * ε) :
    ∃ N : ℕ, ∀ {X : Type u} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) (S : Finset X)
      (H' : X → X → Prop),
      (∀ x, ∃ w ∈ S, σ.SameCycle x w) →
      N ≤ #S → (16 : ℝ) * #S ≤ (ζ * d * #S) ^ 2 →
      (∀ v : S, ζ * d * (#S : ℝ) ≤ (inDegree (⟨fun a b => H' a (σ b)⟩ : Digraph S) v : ℝ)) →
      (∀ v : S, ζ * d * (#S : ℝ) ≤ (outDegree (⟨fun a b => H' a (σ b)⟩ : Digraph S) v : ℝ)) →
      (∀ x y : S, x ≠ y → (commonInNeighbours (⟨fun a b => H' a (σ b)⟩ : Digraph S) x y : ℝ) ≤
        (d / μ) ^ 2 * #S) →
      (∀ x y : S, x ≠ y → (commonInNeighbours (reverseArcs (⟨fun a b => H' a (σ b)⟩ : Digraph S))
        x y : ℝ) ≤ (d / μ) ^ 2 * #S) →
      (∀ A B : Finset S, ε * (#S : ℝ) ≤ (#A : ℝ) → ε * (#S : ℝ) ≤ (#B : ℝ) →
        (1 - ε) * d * (#A : ℝ) * (#B : ℝ) ≤
          (incidences (⟨fun a b => H' a (σ b)⟩ : Digraph S) A B : ℝ)) →
      ∃ τ' : Equiv.Perm X, (∀ x y, τ'.SameCycle x y) ∧ (∀ x ∉ S, τ' x = σ x) ∧
        (∀ x ∈ S, H' x (τ' x)) := by
  obtain ⟨N, hN⟩ := exists_cut_merge_of_sparse_superregular_pair.{u} d ε μ ζ ν τ γ hd hε hε1 hμ
    hζ hν hτ hτγ hγ hGamma hScale hDiscard hνDensity
  refine ⟨N, ?_⟩
  intro X _ _ σ S H' hall hn hdiag hin hout hcI hcO hreg
  obtain ⟨M, hM, -, hsame⟩ := hN σ S ⟨fun a b => H' a (σ b)⟩ (by simpa using hn)
    (by simpa using hdiag) (by simpa using hin) (by simpa using hout) (by simpa using hcI)
    (by simpa using hcO) (by simpa using hreg)
  refine ⟨replacedSuccessor σ S M, fun x y => hsame x y (hall x) (hall y), fun x hx => ?_,
    fun x hx => ?_⟩
  · rw [replacedSuccessor, Equiv.trans_apply]
    congr 1
    convert Equiv.Perm.ofSubtype_apply_of_not_mem M hx
  · rw [replacedSuccessor, Equiv.trans_apply]
    convert hM ⟨x, hx⟩ using 2
    convert Equiv.Perm.ofSubtype_apply_of_mem M hx

omit [Fintype X] in
/-- Counting through a bijection `S → T`. -/
theorem card_filter_subtype_map {S T : Finset X} (F : X → X) (hF : ∀ b ∈ S, F b ∈ T)
    (hinj : Set.InjOn F ↑S) (hcard : #S = #T) (P : X → Prop) :
    #((univ : Finset S).filter fun b : S => P (F b)) = #(T.filter P) := by
  refine card_bij (fun b _ => F b) (fun b hb => ?_) (fun b _ b' _ h => ?_) (fun y hy => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hb ⊢
    exact ⟨hF b b.2, hb⟩
  · exact Subtype.ext (hinj b.2 b'.2 h)
  · simp only [mem_filter] at hy
    have hsurj : ∀ y ∈ T, ∃ b ∈ S, F b = y := by
      have himg : S.image F = T := eq_of_subset_of_card_le
        (fun y hy => by obtain ⟨b, hb, rfl⟩ := mem_image.mp hy; exact hF b hb)
        (by rw [card_image_of_injOn hinj, hcard])
      intro y hy
      rw [← himg] at hy
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      exact ⟨b, hb, rfl⟩
    obtain ⟨b, hb, rfl⟩ := hsurj y hy.1
    exact ⟨⟨b, hb⟩, by simp [hy.2], rfl⟩

omit [Fintype X] [DecidableEq X] in
theorem card_filter_subtype {S : Finset X} (P : X → Prop) :
    #((univ : Finset S).filter fun a : S => P a) = #(S.filter P) := by
  refine card_bij (fun a _ => (a : X)) (fun a ha => ?_) (fun a _ a' _ h => Subtype.ext h)
    (fun y hy => ?_)
  · simp only [mem_filter, mem_univ, true_and] at ha ⊢
    exact ⟨a.2, ha⟩
  · simp only [mem_filter] at hy
    exact ⟨⟨y, hy.1⟩, by simp [hy.2], rfl⟩

open OverfullWork.DirectedRobustExpansion in
/-- **One merging step** (Lemma 5.4.6 for one path sequence): the 1-factor `σ` winds around the
cycle of clusters except at the tails of a path sequence with home `i`; if the available reserve
`H''` from `S = V_{i+2}` to `V_{i+3}` has minimum degree `pm/4`, codegrees at most `4p²m` and
relative density `(1 - ε) p` on `ε`-sets, then the arcs of `σ` leaving `S` can be replaced by arcs
of `H''` to obtain a permutation with a single orbit. -/
theorem exists_merge_step (p ε : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 10240) :
    ∃ N : ℕ, ∀ {X : Type u} [Fintype X] [DecidableEq X] {n m : ℕ} (cl : Fin (n + 1) → Finset X)
      (σ : Equiv.Perm X) (i : Fin (n + 1)) (Tails : Finset X) (H'' : X → X → Prop),
      4 ≤ n + 1 → (∀ t, #(cl t) = m) → (Pairwise fun a b => Disjoint (cl a) (cl b)) →
      (∀ x, ∃ t, x ∈ cl t) → N ≤ m → (16 : ℝ) * m ≤ (1 / 4 * p * m) ^ 2 →
      (∀ x ∈ Tails, x ∈ cl i ∨ x ∈ cl ((finRotate (n + 1)).symm i)) →
      (∀ x t, x ∉ Tails → x ∈ cl t → σ x ∈ cl (finRotate (n + 1) t)) →
      (∀ x ∈ Tails, (σ x ∈ cl i ∨ σ x ∈ cl (finRotate (n + 1) i)) ∧ σ x ∉ Tails) →
      let S := cl (finRotate (n + 1) (finRotate (n + 1) i))
      let T := cl (finRotate (n + 1) (finRotate (n + 1) (finRotate (n + 1) i)))
      (∀ a ∈ S, 1 / 4 * p * m ≤ (#(T.filter (H'' a ·)) : ℝ)) →
      (∀ y ∈ T, 1 / 4 * p * m ≤ (#(S.filter (H'' · y)) : ℝ)) →
      (∀ y ∈ T, ∀ y' ∈ T, y ≠ y' →
        (#(S.filter fun a => H'' a y ∧ H'' a y') : ℝ) ≤ (p / (1 / 2)) ^ 2 * m) →
      (∀ a ∈ S, ∀ a' ∈ S, a ≠ a' →
        (#(T.filter fun y => H'' a y ∧ H'' a' y) : ℝ) ≤ (p / (1 / 2)) ^ 2 * m) →
      (∀ A ⊆ S, ∀ B ⊆ T, ε * m ≤ (#A : ℝ) → ε * m ≤ (#B : ℝ) →
        (1 - ε) * p * #A * #B ≤ ((∑ y ∈ B, #(A.filter (H'' · y)) : ℕ) : ℝ)) →
      ∃ τ' : Equiv.Perm X, (∀ x y, τ'.SameCycle x y) ∧ (∀ x ∉ S, τ' x = σ x) ∧
        (∀ x ∈ S, H'' x (τ' x)) := by
  have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp.le hp1
  have hp3 : p ^ 3 ≤ p := by
    have : p ^ 3 = p * p ^ 2 := by ring
    rw [this]; exact mul_le_of_le_one_right hp.le hp2
  have hε1 : ε ≤ 1 := by linarith
  have hpε : p ^ 3 * ε ≤ p * ε := mul_le_mul_of_nonneg_right hp3 hε.le
  have hpε' : p * ε ≤ p := mul_le_of_le_one_right hp.le hε1
  have hpe0 : 0 < p * ε := mul_pos hp hε
  obtain ⟨N, hN⟩ := exists_merge_through_pair.{u} p ε (1 / 2) (1 / 4) (p ^ 3 * ε / 8192)
    (p / 64) (p / 4) hp hε (by linarith) (by norm_num) (by norm_num) (by positivity)
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num; linarith)
    (by
      have : (p / 64) * (1 / 4 * p) ^ 2 = p ^ 3 / 1024 := by ring
      rw [this]
      have : p ^ 3 * ε ≤ p ^ 3 := mul_le_of_le_one_right (by positivity) hε1
      linarith)
    (by
      have : (1 - ε) * p * ε = (1 - ε) * (p * ε) := by ring
      rw [this]
      have h1 : (1 / 2) * (p * ε) ≤ (1 - ε) * (p * ε) :=
        mul_le_mul_of_nonneg_right (by linarith) hpe0.le
      linarith)
  refine ⟨N, ?_⟩
  intro X _ _ n m cl σ i Tails H'' hk hcard hdisj hcov hN' hdiag hT hstep htail S T hout hin
    hcod1 hcod2 hdens
  have hnx : ∀ t, finRotate (n + 1) t = t + 1 := finRotate_apply
  have hall := orbit_meets_far (by omega) cl hdisj hcov σ i Tails hT hstep htail
  -- `S` contains no tail, so `σ` maps `S` into `T`
  have hSnot : ∀ b ∈ S, b ∉ Tails := by
    intro b hb hbT
    have hb' : b ∈ cl (i + 1 + 1) := by simpa only [S, hnx] using hb
    rcases hT b hbT with h | h
    · exact fin_add_two_ne (by omega) i (eq_of_mem_cl hdisj hb' h)
    · have h1 := eq_of_mem_cl hdisj hb' h
      have h2 : finRotate (n + 1) (i + 1 + 1) = i := by rw [h1, Equiv.apply_symm_apply]
      rw [hnx] at h2
      exact fin_add_three_ne hk i h2
  have hσST : ∀ b ∈ S, σ b ∈ T := fun b hb => hstep b _ (hSnot b hb) hb
  have hSc : #S = m := hcard _
  have hTc : #T = m := hcard _
  have hinj : Set.InjOn σ ↑S := fun a _ b _ h => σ.injective h
  let D : Digraph S := ⟨fun a b => H'' a (σ b)⟩
  have hSm : (#S : ℝ) = m := by exact_mod_cast hSc
  have hin' : ∀ v : S, 1 / 4 * p * (#S : ℝ) ≤ (inDegree D v : ℝ) := by
    intro v
    have e : inDegree D v = #(S.filter (H'' · (σ v))) := by
      unfold inDegree inNeighbours
      convert card_filter_subtype (S := S) (fun a => H'' a (σ v)) using 2
    rw [e, hSm]
    exact hin (σ v) (hσST v v.2)
  have hout' : ∀ v : S, 1 / 4 * p * (#S : ℝ) ≤ (outDegree D v : ℝ) := by
    intro v
    have e : outDegree D v = #(T.filter (H'' v ·)) := by
      unfold outDegree
      convert card_filter_subtype_map σ hσST hinj (hSc.trans hTc.symm) (H'' v) using 2
    rw [e, hSm]
    exact hout v v.2
  have hcI : ∀ x y : S, x ≠ y → (commonInNeighbours D x y : ℝ) ≤ (p / (1 / 2)) ^ 2 * #S := by
    intro x y hxy
    have e : commonInNeighbours D x y = #(S.filter fun a => H'' a (σ x) ∧ H'' a (σ y)) := by
      unfold commonInNeighbours
      convert card_filter_subtype (S := S) (fun a => H'' a (σ x) ∧ H'' a (σ y)) using 2 <;>
        (ext; simp [D])
    rw [e, hSm]
    exact hcod1 (σ x) (hσST x x.2) (σ y) (hσST y y.2)
      (fun h => hxy (Subtype.ext (σ.injective h)))
  have hcO : ∀ x y : S, x ≠ y →
      (commonInNeighbours (reverseArcs D) x y : ℝ) ≤ (p / (1 / 2)) ^ 2 * #S := by
    intro x y hxy
    have e : commonInNeighbours (reverseArcs D) x y =
        #(T.filter fun z => H'' x z ∧ H'' y z) := by
      unfold commonInNeighbours reverseArcs
      convert card_filter_subtype_map σ hσST hinj (hSc.trans hTc.symm)
        (fun z => H'' x z ∧ H'' y z) using 2 <;> (ext; simp [D])
    rw [e, hSm]
    exact hcod2 x x.2 y y.2 (fun h => hxy (Subtype.ext h))
  have hreg : ∀ A B : Finset S, ε * (#S : ℝ) ≤ (#A : ℝ) → ε * (#S : ℝ) ≤ (#B : ℝ) →
      (1 - ε) * p * (#A : ℝ) * (#B : ℝ) ≤ (incidences D A B : ℝ) := by
    intro A B hA hB
    let A' : Finset X := A.map (Function.Embedding.subtype _)
    let B' : Finset X := B.map ⟨fun b : S => σ b, fun a b h => Subtype.ext (σ.injective h)⟩
    have hA' : A' ⊆ S := fun x hx => by
      obtain ⟨a, -, rfl⟩ := mem_map.mp hx; exact a.2
    have hB' : B' ⊆ T := fun x hx => by
      obtain ⟨b, -, rfl⟩ := mem_map.mp hx; exact hσST b b.2
    have hcA : #A' = #A := card_map _
    have hcB : #B' = #B := card_map _
    have h := hdens A' hA' B' hB' (by rw [hcA, ← hSm]; exact hA) (by rw [hcB, ← hSm]; exact hB)
    rw [hcA, hcB] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    unfold incidences inNeighbours
    rw [sum_map]
    refine sum_congr rfl fun v _ => ?_
    rw [filter_map, card_map]
    congr 1
  obtain ⟨τ', h1, h2, h3⟩ := hN σ S H'' hall (by rw [hSc]; exact hN') (by rw [hSc]; linarith)
    hin' hout' hcI hcO hreg
  exact ⟨τ', h1, h2, h3⟩

end CKLOT
