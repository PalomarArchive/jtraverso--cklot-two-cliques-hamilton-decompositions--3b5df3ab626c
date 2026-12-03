/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.EllMergeAll

/-!
# Lemma 5.4.1 with consistency (Lemmas 5.4.1 and 5.4.5)

`exists_ordered_cyclic_hamilton`: `exists_cyclic_hamilton` where the factors are merged by
`exists_ordered_merge_all`, so that the `s`-th Hamilton cycle `τ s` also visits prescribed tails
`L s` of its path sequence `PS s` in the order of `L s` (a cyclic enumeration `T' s` of `τ s`
contains `L s` as a sublist). Same hypotheses as `exists_cyclic_hamilton`, plus
`|L s| ≤ (p³ε/32768)³ m`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

universe u

variable {X : Type*} [Fintype X] [DecidableEq X]

set_option maxHeartbeats 1000000 in
/-- **Lemma 5.4.1** (Hamilton cycles extending balanced path sequences in a cyclic system), with
the Hamilton cycles visiting prescribed tails `L s` of the path sequences in order
(Lemma 5.4.5). -/
theorem exists_ordered_cyclic_hamilton (n : ℕ) (hn : 4 ≤ n + 1) (p ε : ℝ) (hp : 0 < p)
    (hp1 : p ≤ 1 / 16) (hε : 0 < ε) (hε' : ε ≤ 1 / 10240) :
    ∃ N : ℕ, ∀ {X : Type u} [Fintype X] [DecidableEq X] (m q P e₀ : ℕ) (μ ε' ρ : ℝ)
      (cl : Fin (n + 1) → Finset X) (G : X → X → Prop) (PS : Fin q → Finset (X × X))
      (home : Fin q → Fin (n + 1)),
      N ≤ m → (∀ t, #(cl t) = m) → (Pairwise fun a b => Disjoint (cl a) (cl b)) →
      (∀ x, ∃ t, x ∈ cl t) →
      (∀ x y, G x y → ∃ t, x ∈ cl t ∧ y ∈ cl (finRotate (n + 1) t)) →
      (∀ t, ∀ x ∈ cl t, (1 - μ - ε') * m ≤ (#((cl (finRotate (n + 1) t)).filter (G x ·)) : ℝ) ∧
        (#((cl (finRotate (n + 1) t)).filter (G x ·)) : ℝ) ≤ (1 - μ + ε') * m) →
      (∀ t, ∀ y ∈ cl (finRotate (n + 1) t), (1 - μ - ε') * m ≤ (#((cl t).filter (G · y)) : ℝ) ∧
        (#((cl t).filter (G · y)) : ℝ) ≤ (1 - μ + ε') * m) →
      IsCyclicPS cl PS home → (∀ s t, #((PS s).filter (·.2 ∈ cl t)) ≤ e₀) →
      (∀ i, #(univ.filter fun s => home s = i) ≤ P) →
      0 ≤ μ → 0 ≤ ε' → μ + ε' ≤ ε ^ 2 / 4 → (P : ℝ) ≤ ε ^ 2 * p * m / 4 →
      (e₀ : ℝ) ≤ m / 16 → ε' + 2 * p + (2 * P + 2) / m ≤ ρ / 8 → ρ ≤ 1 / 8 →
      (q : ℝ) ≤ (1 - μ - ρ) * m → 256 / p ^ 2 ≤ m →
      ∀ L : Fin q → List X, (∀ s, (L s).Nodup) → (∀ s, ∀ t ∈ L s, ∃ a ∈ PS s, a.1 = t) →
        (∀ s, ((L s).length : ℝ) ≤ (p ^ 3 * ε / 32768) ^ 3 * m) →
      ∃ τ : Fin q → Equiv.Perm X, ∃ T' : Fin q → List X,
        (∀ s, (T' s).Nodup ∧ (∀ v, v ∈ T' s) ∧ CycChain (fun u w => τ s u = w) (T' s) ∧
          (L s).Sublist (T' s)) ∧
        (∀ s x y, (τ s).SameCycle x y) ∧
        (∀ s, ∀ a ∈ PS s, τ s a.1 = a.2) ∧
        (∀ s x, (∀ a ∈ PS s, a.1 ≠ x) → G x (τ s x)) ∧
        (∀ s s' x, s ≠ s' → (∀ a ∈ PS s, a.1 ≠ x) → (∀ a ∈ PS s', a.1 ≠ x) →
          τ s x ≠ τ s' x) := by
  set η : ℝ := p ^ 2 * ε ^ 3 / (16 * ((n + 1 : ℕ) : ℝ) ^ 2) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_arc_sample_tracking_codegrees.{u} η hη0
  obtain ⟨N₂, hN₂⟩ := exists_ordered_merge_all.{u} n hn p ε hp (by linarith) hε hε'
  refine ⟨max N₁ N₂, ?_⟩
  intro X _ _ m q P e₀ μ ε' ρ cl G PS home hNm hcard hdisj hcov hG hGout hGin hPS he₀ hP hμ
    hε'0 hμε hPε he₀m hρ hρ8 hq hm L hLnd hLT hLlen
  set nx := finRotate (n + 1) with hnx
  have hcardX := card_univ_of_partition hcard hdisj hcov
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  have hp2 : p ^ 2 ≤ 1 / 256 := by nlinarith
  have hm1 : (256 : ℝ) ≤ m := by
    have : 256 ≤ 256 / p ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hε1 : ε ≤ 1 := by linarith
  have hε3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε.le hε1
  -- the sample
  obtain ⟨H, hHG, hHin, hHout, hHrect, hHcI, hHcO⟩ := hN₁ (⟨G⟩ : Digraph X) p hp.le
    (by linarith) (by rw [hcardX]; exact (le_max_left _ _).trans (hNm.trans
      (Nat.le_mul_of_pos_left m (by omega))))
  set err1 : ℝ := p ^ 2 * ε ^ 3 * m / 16 with herr1
  have herr1' : η * (Fintype.card X : ℝ) ≤ err1 := by
    rw [hcardX, hη, herr1]
    push_cast
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have h0 : 0 ≤ p ^ 2 * ε ^ 3 * (m : ℝ) := by positivity
    nlinarith
  have herr2 : η * (Fintype.card X : ℝ) ^ 2 = p ^ 2 * ε ^ 3 * m ^ 2 / 16 := by
    rw [hcardX, hη]
    push_cast
    field_simp
  have hHGrel : ∀ x y, H.Adj x y → G x y := fun x y h => hHG h
  -- degrees of `H`
  have hHout_cl : ∀ t, ∀ x ∈ cl t, (outDegree H x : ℝ) = #((cl (nx t)).filter (H.Adj x ·)) := by
    intro t x hx
    unfold outDegree
    rw [filter_univ_eq_cl hdisj hHGrel hG hx]
  have hHin_cl : ∀ t, ∀ y ∈ cl (nx t), (inDegree H y : ℝ) = #((cl t).filter (H.Adj · y)) := by
    intro t y hy
    unfold inDegree inNeighbours
    rw [filter_univ_eq_cl' hdisj hHGrel hG hy]
  have hGout_cl : ∀ t, ∀ x ∈ cl t,
      (outDegree (⟨G⟩ : Digraph X) x : ℝ) = #((cl (nx t)).filter (G x ·)) := by
    intro t x hx
    unfold outDegree
    rw [filter_univ_eq_cl hdisj (fun x y h => h) hG hx]
  have hGin_cl : ∀ t, ∀ y ∈ cl (nx t),
      (inDegree (⟨G⟩ : Digraph X) y : ℝ) = #((cl t).filter (G · y)) := by
    intro t y hy
    unfold inDegree inNeighbours
    rw [filter_univ_eq_cl' hdisj (fun x y h => h) hG hy]
  -- cluster facts
  have hsucc : ∀ x y t, x ∈ cl t → G x y → y ∈ cl (nx t) := by
    intro x y t hx hxy
    obtain ⟨t', h1, h2⟩ := hG x y hxy
    rw [eq_of_mem_cl hdisj hx h1]
    exact h2
  have hpred : ∀ x y t, y ∈ cl (nx t) → G x y → x ∈ cl t := by
    intro x y t hy hxy
    obtain ⟨t', h1, h2⟩ := hG x y hxy
    rw [nx.injective (eq_of_mem_cl hdisj hy h2)]
    exact h1
  -- small quantities
  have hε2 : ε ^ 2 ≤ 1 / 1000000 := by nlinarith
  have hμs : μ + ε' ≤ 1 / 1000000 := by linarith
  have hpm : 0 ≤ p * m := by positivity
  have hρm : (ε' + 2 * p) * m + 2 * P + 2 ≤ ρ * m / 8 := by
    have h := mul_le_mul_of_nonneg_right hρ hm0.le
    rw [add_mul, div_mul_cancel₀ _ hm0.ne'] at h
    linarith
  have he3 : ε ^ 3 ≤ ε := by
    have := pow_le_pow_of_le_one hε.le hε1 (by norm_num : 1 ≤ 3)
    simpa using this
  have herr1p : err1 ≤ p * m / 100000 := by
    have h1 : p * ε ^ 3 ≤ 1 / 10240 :=
      (mul_le_of_le_one_left (by positivity) (by linarith)).trans (he3.trans hε')
    have h2 := mul_le_mul_of_nonneg_left h1 hpm
    have h3 : err1 = p * m * (p * ε ^ 3) / 16 := by rw [herr1]; ring
    rw [h3]
    linarith
  have herr1q : err1 ≤ p ^ 2 * m := by
    have h2 := mul_le_mul_of_nonneg_left hε3 (by positivity : (0 : ℝ) ≤ p ^ 2 * m)
    have h3 : err1 = p ^ 2 * m * ε ^ 3 / 16 := by rw [herr1]; ring
    rw [h3]
    have : 0 ≤ p ^ 2 * m * ε ^ 3 := by positivity
    linarith
  have hPs : (P : ℝ) ≤ p * m / 100000 := by
    have h2 := mul_le_mul_of_nonneg_left hε2 hpm
    have h3 : ε ^ 2 * p * m / 4 = p * m * ε ^ 2 / 4 := by ring
    have : 0 ≤ p * m * ε ^ 2 := by positivity
    linarith
  -- degree bounds of `H`
  have hHo : ∀ t, ∀ x ∈ cl t,
      p * ((1 - μ - ε') * m) - err1 ≤ (#((cl (nx t)).filter (H.Adj x ·)) : ℝ) ∧
      (#((cl (nx t)).filter (H.Adj x ·)) : ℝ) ≤ p * ((1 - μ + ε') * m) + err1 := by
    intro t x hx
    have h1 := hHout x
    rw [hHout_cl t x hx, hGout_cl t x hx, abs_lt] at h1
    obtain ⟨g1, g2⟩ := hGout t x hx
    have k1 := mul_le_mul_of_nonneg_left g1 hp.le
    have k2 := mul_le_mul_of_nonneg_left g2 hp.le
    constructor <;> linarith [h1.1, h1.2]
  have hHi : ∀ t, ∀ y ∈ cl (nx t),
      p * ((1 - μ - ε') * m) - err1 ≤ (#((cl t).filter (H.Adj · y)) : ℝ) ∧
      (#((cl t).filter (H.Adj · y)) : ℝ) ≤ p * ((1 - μ + ε') * m) + err1 := by
    intro t y hy
    have h1 := hHin y
    rw [hHin_cl t y hy, hGin_cl t y hy, abs_lt] at h1
    obtain ⟨g1, g2⟩ := hGin t y hy
    have k1 := mul_le_mul_of_nonneg_left g1 hp.le
    have k2 := mul_le_mul_of_nonneg_left g2 hp.le
    constructor <;> linarith [h1.1, h1.2]
  have hlo : p * ((1 - 1 / 1000000) * m) ≤ p * ((1 - μ - ε') * m) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hm0.le) hp.le
  have hhi : p * ((1 - μ + ε') * m) ≤ p * ((1 + 1 / 1000000) * m) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hm0.le) hp.le
  -- the remaining digraph `G - H`
  obtain ⟨R, hR⟩ : ∃ R : X → X → Prop, ∀ x y, R x y ↔ G x y ∧ ¬ H.Adj x y :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hRG : ∀ x y, R x y → G x y := fun x y h => ((hR x y).mp h).1
  have hRo : ∀ t, ∀ x ∈ cl t, (#((cl (nx t)).filter (R x ·)) : ℝ) =
      #((cl (nx t)).filter (G x ·)) - #((cl (nx t)).filter (H.Adj x ·)) := by
    intro t x hx
    have := card_filter_split (Y := cl (nx t)) (fun y => hR x y) (fun y h => hHGrel x y h)
    rw [← this]; push_cast; ring
  have hRi : ∀ t, ∀ y ∈ cl (nx t), (#((cl t).filter (R · y)) : ℝ) =
      #((cl t).filter (G · y)) - #((cl t).filter (H.Adj · y)) := by
    intro t y hy
    have := card_filter_split (Y := cl t) (fun x => hR x y) (fun x h => hHGrel x y h)
    rw [← this]; push_cast; ring
  -- the parameters of the 1-factors
  have hδ0 : 0 ≤ (1 - μ - ε' - 2 * p) * (m : ℝ) := by
    have : 0 ≤ 1 - μ - ε' - 2 * p := by linarith
    positivity
  obtain ⟨δ, hδ1, hδ2⟩ : ∃ δ : ℕ, (δ : ℝ) ≤ (1 - μ - ε' - 2 * p) * m ∧
      (1 - μ - ε' - 2 * p) * m - 1 < δ :=
    ⟨_, Nat.floor_le hδ0, by linarith [Nat.lt_floor_add_one ((1 - μ - ε' - 2 * p) * (m : ℝ))]⟩
  have hΔ0 : 0 ≤ (1 - μ + ε') * (m : ℝ) := by
    have : 0 ≤ 1 - μ + ε' := by linarith
    positivity
  obtain ⟨Δ, hΔ1, hΔ2⟩ : ∃ Δ : ℕ, (1 - μ + ε') * m ≤ Δ ∧ (Δ : ℝ) < (1 - μ + ε') * m + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one hΔ0⟩
  have hr0 : 0 ≤ (1 - μ - ρ) * (m : ℝ) := by
    have : 0 ≤ 1 - μ - ρ := by linarith
    positivity
  obtain ⟨r₀, hr1, hr2⟩ : ∃ r₀ : ℕ, (r₀ : ℝ) ≤ (1 - μ - ρ) * m ∧ (1 - μ - ρ) * m - 1 < r₀ :=
    ⟨_, Nat.floor_le hr0, by linarith [Nat.lt_floor_add_one ((1 - μ - ρ) * (m : ℝ))]⟩
  obtain ⟨hsize, hqr, hrδ, hδΔ, hrm, hkey⟩ := cyclic_params (P := P) (e₀ := e₀) (q := q) hm1 hμ
    hε'0 (by linarith) hp hρm hρ8 he₀m hq hδ1 hδ2 hΔ1 hΔ2 hr1 hr2
  have hδU : ∀ t, ∀ u ∈ cl t, δ ≤ #((cl (nx t)).filter (R u ·)) := by
    intro t u hu
    have h1 := hRo t u hu
    have h2 := (hGout t u hu).1
    have h3 := (hHo t u hu).2
    have : (δ : ℝ) ≤ #((cl (nx t)).filter (R u ·)) := by linarith
    exact_mod_cast this
  have hδW : ∀ t, ∀ w ∈ cl (nx t), δ ≤ #((cl t).filter (R · w)) := by
    intro t w hw
    have h1 := hRi t w hw
    have h2 := (hGin t w hw).1
    have h3 := (hHi t w hw).2
    have : (δ : ℝ) ≤ #((cl t).filter (R · w)) := by linarith
    exact_mod_cast this
  have hΔW : ∀ t, ∀ w ∈ cl (nx t), #((cl t).filter (R · w)) ≤ Δ := by
    intro t w hw
    have h1 : #((cl t).filter (R · w)) ≤ #((cl t).filter (G · w)) :=
      card_le_card (fun x hx => by
        rw [mem_filter] at hx ⊢
        exact ⟨hx.1, hRG x w hx.2⟩)
    have h2 := (hGin t w hw).2
    have : (#((cl t).filter (G · w)) : ℝ) ≤ Δ := by linarith
    have : #((cl t).filter (G · w)) ≤ Δ := by exact_mod_cast this
    omega
  obtain ⟨F, hF1, hF2, hF3⟩ := exists_cyclic_factors cl hcard hdisj hcov R hδU hδW hΔW PS home
    hPS he₀ hP hsize hqr hrδ hδΔ hrm hkey
  -- merging
  have hnt : ∀ s x, x ∉ (PS s).image Prod.fst → ∀ a ∈ PS s, a.1 ≠ x :=
    fun s x hx a ha he => hx (mem_image.mpr ⟨a, ha, he⟩)
  have hnt' : ∀ s x, (∀ a ∈ PS s, a.1 ≠ x) → x ∉ (PS s).image Prod.fst := by
    intro s x h hx
    obtain ⟨a, ha, he⟩ := mem_image.mp hx
    exact h a ha he
  have hcodG : ∀ t, ∀ y ∈ cl (nx t), ∀ y',
      (commonInNeighbours (⟨G⟩ : Digraph X) y y' : ℝ) ≤ m := by
    intro t y hy y'
    have : commonInNeighbours (⟨G⟩ : Digraph X) y y' ≤ #(cl t) := by
      unfold commonInNeighbours
      exact card_le_card (fun u hu => by
        simp only [mem_filter, mem_univ, true_and] at hu
        exact hpred u y t hy hu.1)
    rw [hcard] at this
    exact_mod_cast this
  have hcodG' : ∀ t, ∀ a ∈ cl t, ∀ a',
      (commonInNeighbours (reverseArcs (⟨G⟩ : Digraph X)) a a' : ℝ) ≤ m := by
    intro t a ha a'
    have : commonInNeighbours (reverseArcs (⟨G⟩ : Digraph X)) a a' ≤ #(cl (nx t)) := by
      unfold commonInNeighbours
      exact card_le_card (fun u hu => by
        simp only [mem_filter, mem_univ, true_and] at hu
        exact hsucc a u t ha hu.1)
    rw [hcard] at this
    exact_mod_cast this
  have h4p : (p / (1 / 2)) ^ 2 * (m : ℝ) = 4 * (p ^ 2 * m) := by ring
  have hp2m : 0 ≤ p ^ 2 * (m : ℝ) := by positivity
  obtain ⟨τ, T', hT', hτ1, hτ2, hτ3, hτ4⟩ := hN₂ m q P cl F (fun s => (PS s).image Prod.fst) home H.Adj
    ((le_max_right _ _).trans hNm)
    (by
      have h1 : 256 ≤ p ^ 2 * m := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < p ^ 2)).mp hm
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hm0.le
      nlinarith)
    hcard hdisj hcov hP
    (fun s x hx => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      exact hPS.tail_mem s a ha)
    (fun s x t hx hxt => (hF2 s x (hnt s x hx) t hxt).2)
    (fun s x hx => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      rw [hF1 s a ha]
      refine ⟨hPS.head_mem s a ha, fun hb => ?_⟩
      obtain ⟨b, hb, he⟩ := mem_image.mp hb
      by_cases hab : a = b
      · subst hab
        exact hPS.loop s a ha he
      · exact (hPS.matching s a ha b hb hab).2.2.1 he.symm)
    (fun i a ha => by
      have := (hHo _ a ha).1
      linarith)
    (fun i y hy => by
      have := (hHi _ y hy).1
      linarith)
    (fun i y hy y' hy' hne => by
      have k1 : (#((cl (nx (nx i))).filter fun a => H.Adj a y ∧ H.Adj a y') : ℝ) ≤
          commonInNeighbours H y y' := by
        unfold commonInNeighbours
        exact_mod_cast card_le_card (fun u hu => by
          simp only [mem_filter, mem_univ, true_and] at hu ⊢
          exact hu.2)
      have k2 := hHcI y y' hne
      rw [abs_lt] at k2
      have k3 := mul_le_mul_of_nonneg_left (hcodG _ y hy y') (sq_nonneg p)
      rw [h4p]
      linarith [k2.2])
    (fun i a ha a' ha' hne => by
      have k1 : (#((cl (nx (nx (nx i)))).filter fun y => H.Adj a y ∧ H.Adj a' y) : ℝ) ≤
          commonInNeighbours (reverseArcs H) a a' := by
        unfold commonInNeighbours
        exact_mod_cast card_le_card (fun u hu => by
          simp only [mem_filter, mem_univ, true_and] at hu ⊢
          exact hu.2)
      have k2 := hHcO a a' hne
      rw [abs_lt] at k2
      have k3 := mul_le_mul_of_nonneg_left (hcodG' _ a ha a') (sq_nonneg p)
      rw [h4p]
      linarith [k2.2])
    (fun i A hA B hB hAε hBε => by
      have hA0 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
      have hB0 : (0 : ℝ) ≤ #B := Nat.cast_nonneg _
      have perY : ∀ y ∈ cl (nx (nx (nx i))),
          (#A : ℝ) - (μ + ε') * m ≤ (inNeighbours (⟨G⟩ : Digraph X) A y : ℝ) := by
        intro y hy
        have h1 := (hGin _ y hy).1
        have h2 : #((cl (nx (nx i))).filter (G · y)) ≤
            inNeighbours (⟨G⟩ : Digraph X) A y + #(cl (nx (nx i)) \ A) := by
          unfold inNeighbours
          refine (card_le_card (fun u hu => ?_)).trans (card_union_le _ _)
          rw [mem_filter] at hu
          by_cases huA : u ∈ A
          · exact mem_union_left _ (mem_filter.mpr ⟨huA, hu.2⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hu.1, huA⟩)
        have h3 := card_sdiff_add_card_eq_card hA
        rw [hcard] at h3
        have h2' : (#((cl (nx (nx i))).filter (G · y)) : ℝ) ≤
            inNeighbours (⟨G⟩ : Digraph X) A y + #(cl (nx (nx i)) \ A) := by exact_mod_cast h2
        have h3' : (#(cl (nx (nx i)) \ A) : ℝ) + #A = m := by exact_mod_cast h3
        linarith
      have hincG : (#B : ℝ) * (#A - (μ + ε') * m) ≤ incidences (⟨G⟩ : Digraph X) A B := by
        unfold incidences
        push_cast
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun y hy => perY y (hB hy)
      have hincH : incidences H A B = ∑ y ∈ B, #(A.filter (H.Adj · y)) := rfl
      have k0 := hHrect A B
      rw [abs_lt, herr2, hincH] at k0
      have ki := mul_le_mul_of_nonneg_left hincG hp.le
      have k1 : (μ + ε') * m * #B ≤ ε ^ 2 / 4 * m * #B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμε hm0.le) hB0
      have k2 : ε * m * #B ≤ #A * #B := mul_le_mul_of_nonneg_right hAε hB0
      have k3 : ε * m * (ε * m) ≤ #A * #B := mul_le_mul hAε hBε (by positivity) hA0
      have hpε : 0 ≤ p * ε := by positivity
      have k1' := mul_le_mul_of_nonneg_left k1 hp.le
      have k2' := mul_le_mul_of_nonneg_left k2 hpε
      have k3' := mul_le_mul_of_nonneg_left k3 hpε
      have kP := mul_le_mul_of_nonneg_right hPε hB0
      have kp : p ^ 2 * ε ^ 3 * m ^ 2 ≤ p * ε ^ 3 * m ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
          (by positivity)
      linarith [k0.1, mul_nonneg hpε (mul_nonneg hA0 hB0)])
    L hLnd (fun s t ht => by
      obtain ⟨a, ha, rfl⟩ := hLT s t ht
      exact mem_image_of_mem _ ha) hLlen
  refine ⟨τ, T', hT', hτ1, fun s a ha => ?_, fun s x hx => ?_, fun s s' x hne hx hx' => ?_⟩
  · have hnot := not_mem_cl_add_two hn hdisj (hPS.tail_mem s a ha)
    rw [hτ2 s a.1 hnot, hF1 s a ha]
  · obtain ⟨t, ht⟩ := hcov x
    by_cases hxS : x ∈ cl (nx (nx (home s)))
    · exact hHGrel _ _ (hτ3 s x hxS)
    · rw [hτ2 s x hxS]
      exact hRG _ _ (hF2 s x hx t ht).1
  · obtain ⟨t, ht⟩ := hcov x
    by_cases hxS : x ∈ cl (nx (nx (home s))) <;> by_cases hxS' : x ∈ cl (nx (nx (home s')))
    · exact hτ4 s s' x hne hxS hxS'
    · rw [hτ2 s' x hxS']
      intro he
      have h1 := hτ3 s x hxS
      rw [he] at h1
      exact ((hR _ _).mp (hF2 s' x hx' t ht).1).2 h1
    · rw [hτ2 s x hxS]
      intro he
      have h1 := hτ3 s' x hxS'
      rw [← he] at h1
      exact ((hR _ _).mp (hF2 s x hx t ht).1).2 h1
    · rw [hτ2 s x hxS, hτ2 s' x hxS']
      exact hF3 s s' x hne hx hx'

end CKLOT
