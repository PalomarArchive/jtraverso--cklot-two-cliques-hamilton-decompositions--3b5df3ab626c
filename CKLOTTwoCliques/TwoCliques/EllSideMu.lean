/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.EllSide

/-!
# Consistent side cycles with a density deficit independent of the leftover

`exists_ordered_side_cycles_mu`: `exists_ordered_side_cycles` where the pairs of clusters have
degrees `(1 - μ₀ ± θ) m` (memoir Lemma 2.5.4(a): `1 - 4μ ± 4/K`) and the groups have size at most
`(1 - μ₀ - K'r/m - ρ) m`. Only the spread `θ` is tied to the leftover `ρ` (`θ + 2p + … ≤ ρ/8`);
the deficit `μ₀` enters the cyclic systems as part of their density `1 - μ` (Lemma 5.4.1 with
`μ = μ₀ + K'r/m`, `ε = θ`), subject only to `μ₀ + θ + K'r/m ≤ (1/10240)²/4`.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

universe u

variable {X : Type*} [Fintype X] [DecidableEq X]

open OverfullWork.PrunedCore in
/-- **Edge-disjoint Hamilton cycles on one side** (Lemmas 5.3.2, 5.3.3 and 5.4.1 combined): the
clusters `A_1, …, A_K` (`K = 2K' + 1`) of a dense graph `G` are arranged along the `K'` Walecki
cyclic orders; the fictive matching `F s` lies in the cluster `A_{c s}` and is assigned to the
Walecki group `grp s`. Then there are directed Hamilton cycles `τ s` containing `F s`, whose other
arcs are edges of `G`, and no edge of `G` is used by two of them; `τ s` visits the tails `Lf s` of
prescribed arcs of `F s` in order (Lemma 5.4.5). Density version of the memoir: the pairs of
clusters have degrees `(1 - μ₀ ± θ) m` with a deficit `μ₀` independent of the leftover `ρ`. -/
theorem exists_ordered_side_cycles_mu (K' : ℕ) (hK' : 2 ≤ K') (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1 / 16) :
    ∃ N : ℕ, ∀ {X : Type u} [Fintype X] [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj]
      (m Nq P L r : ℕ) (θ ρ μ₀ : ℝ) (Acl : Fin (2 * K' + 1) → Finset X)
      (F : Fin Nq → Finset (X × X)) (c : Fin Nq → Fin (2 * K' + 1)) (grp : Fin Nq → Fin K'),
      N ≤ m → (∀ a, #(Acl a) = m) → (Pairwise fun a b => Disjoint (Acl a) (Acl b)) →
      (∀ x, ∃ a, x ∈ Acl a) →
      (∀ a b, a ≠ b → ∀ v ∈ Acl a, (1 - μ₀ - θ) * m ≤ (#((Acl b).filter (G.Adj v ·)) : ℝ) ∧
        (#((Acl b).filter (G.Adj v ·)) : ℝ) ≤ (1 - μ₀ + θ) * m) →
      (∀ s, ∀ e ∈ F s, e.1 ∈ Acl (c s) ∧ e.2 ∈ Acl (c s)) →
      (∀ s, ∀ e ∈ F s, ∀ e' ∈ F s, e ≠ e' →
        e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2) →
      (∀ s, ∀ e ∈ F s, e.1 ≠ e.2) → (∀ s, #(F s) ≤ L) →
      (∀ j i, #(univ.filter fun s => grp s = j ∧ c s = i) ≤ P) → P ≤ r * (m / L) →
      0 ≤ θ → 0 ≤ μ₀ → μ₀ + θ + ((K' * r : ℕ) : ℝ) / m ≤ (1 / 10240) ^ 2 / 4 →
      (P : ℝ) ≤ (1 / 10240) ^ 2 * p * m / 4 → ((2 * L : ℕ) : ℝ) ≤ m / 16 →
      θ + 2 * p + (2 * P + 2) / m ≤ ρ / 8 → ρ ≤ 1 / 8 →
      (∀ j, (#(univ.filter fun s => grp s = j) : ℝ) ≤
        (1 - μ₀ - ((K' * r : ℕ) : ℝ) / m - ρ) * m) →
      256 / p ^ 2 ≤ m →
      ∀ Lf : Fin Nq → List X, (∀ s, (Lf s).Nodup) → (∀ s, ∀ t ∈ Lf s, ∃ a ∈ F s, a.1 = t) →
        (∀ s, ((Lf s).length : ℝ) ≤ (p ^ 3 * (1 / 10240) / 32768) ^ 3 * m) →
      ∃ τ : Fin Nq → Equiv.Perm X, ∃ T : Fin Nq → List X,
        (∀ s, (T s).Nodup ∧ (∀ v, v ∈ T s) ∧ CycChain (fun u w => τ s u = w) (T s) ∧
          (Lf s).Sublist (T s)) ∧
        (∀ s x y, (τ s).SameCycle x y) ∧
        (∀ s, ∀ e ∈ F s, τ s e.1 = e.2) ∧
        (∀ s x, (∀ e ∈ F s, e.1 ≠ x) → G.Adj x (τ s x)) ∧
        (∀ s t x y, s ≠ t → (∀ e ∈ F s, e.1 ≠ x) → τ s x = y →
          ((∀ e ∈ F t, e.1 ≠ x) → τ t x ≠ y) ∧ ((∀ e ∈ F t, e.1 ≠ y) → τ t y ≠ x)) := by
  obtain ⟨N, hN⟩ := exists_ordered_group_cycles.{u} (2 * K') (by omega) p (1 / 10240) hp hp1
    (by norm_num) le_rfl
  refine ⟨N, ?_⟩
  intro X _ _ G _ m Nq P L r θ ρ μ₀ Acl F c grp hNm hcard hdisj hcov hdeg hFcl hFm hFl hFL hP hPr
    hθ hμ₀ hθr hPε hLm hρ hρ8 hq hm Lf hLnd hLF hLlen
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
  have hsmallR : ((μ₀ + θ) * m + (K' * r : ℕ) : ℝ) ≤ m / 4 := by
    have h1 := mul_le_mul_of_nonneg_right hθr hm0.le
    rw [add_mul, div_mul_cancel₀ _ hm0.ne'] at h1
    linarith
  set δ := ⌈(1 - μ₀ - θ) * (m : ℝ)⌉₊ with hδdef
  have hδ : ∀ a b, a ≠ b → ∀ v ∈ Acl a, δ ≤ neighboursIn G (Acl b) v := by
    intro a b hab v hv
    rw [neighboursIn_eq_card_filter]
    exact Nat.ceil_le.mpr (hdeg a b hab v hv).1
  have hsmall : m + 2 * (K' * r) ≤ 2 * δ := by
    have h1 : (1 - μ₀ - θ) * (m : ℝ) ≤ δ := Nat.le_ceil _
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
  set μ : ℝ := μ₀ + ((K' * r : ℕ) : ℝ) / m with hμ
  have hμm : μ * m = μ₀ * m + ((K' * r : ℕ) : ℝ) := by
    rw [hμ, add_mul, div_mul_cancel₀ _ hm0.ne']
  have hμ0 : 0 ≤ μ := by positivity
  -- the groups of path sequences
  obtain ⟨q, ι, -⟩ : ∃ (q : Fin K' → ℕ) (ι : ∀ j, Fin (q j) ≃ {s // grp s = j}), True :=
    ⟨_, fun j => (Fintype.equivFin _).symm, trivial⟩
  have hqc : ∀ j, q j = #(univ.filter fun s => grp s = j) := by
    intro j
    rw [← Fintype.card_subtype, ← Fintype.card_congr (ι j), Fintype.card_fin]
  have hej : ∀ j t t', t ≠ t' → e j t ≠ e j t' := fun j t t' h h' => h ((e j).injective h')
  have hgroup : ∀ j, ∃ τ' : Fin (q j) → Equiv.Perm X, ∃ M' : Fin (q j) → Finset (X × X),
      ∃ Tl : Fin (q j) → List X,
      (∀ s, (Tl s).Nodup ∧ (∀ v, v ∈ Tl s) ∧ CycChain (fun u w => τ' s u = w) (Tl s) ∧
        (Lf (ι j s)).Sublist (Tl s)) ∧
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
    obtain ⟨τ', M', Tl, h0, h1, h2, h3, h4, h5, h6⟩ := hN m (q j) P L r μ θ ρ (fun t => Acl (e j t)) (Gd j)
      (fun t c' => g j (e j ((finRotate (2 * K' + 1)).symm t)) (e j (finRotate (2 * K' + 1) t)) c')
      (fun i => F (ι j i)) (fun i => (e j).symm (c (ι j i)))
      hNm (fun t => hcard _) (fun a b hab => hdisj (hej j a b hab))
      (fun x => by
        obtain ⟨a, ha⟩ := hcov x
        exact ⟨(e j).symm a, by simpa using ha⟩)
      (fun x y h => ((hGd j x y).mp h).2.2)
      (fun t x hx => by
        have k1 := hout t x hx
        have k2 := (hdeg _ _ (hej j _ _ (hr1 t).symm) x hx).1
        have k3 := (hdeg _ _ (hej j _ _ (hr1 t).symm) x hx).2
        constructor <;> linarith)
      (fun t y hy => by
        have k1 := hin t y hy
        have k2 := (hdeg _ _ (hej j _ _ (hr1 t)) y hy).1
        have k3 := (hdeg _ _ (hej j _ _ (hr1 t)) y hy).2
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
      hPr hμ0 hθ (by linarith) hPε hLm hρ hρ8 (by
        rw [hqc j]
        have e : (1 - μ - ρ) * (m : ℝ) = (1 - μ₀ - ((K' * r : ℕ) : ℝ) / m - ρ) * m := by
          rw [hμ]; ring
        rw [e]
        exact hq j) hm
      (fun i => Lf (ι j i)) (fun i => hLnd _) (fun i => hLF _) (fun i => hLlen _)
    exact ⟨τ', M', Tl, h0, h1, h2, h3, h4, h5, h6⟩
  choose τg M'g Tg hg0 hg1 hg2 hg3 hg4 hg5 hg6 using hgroup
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
  have P0 : ∀ s, (Tg (grp s) (ixj (grp s) s rfl)).Nodup ∧
      (∀ v, v ∈ Tg (grp s) (ixj (grp s) s rfl)) ∧
      CycChain (fun u w => τ s u = w) (Tg (grp s) (ixj (grp s) s rfl)) ∧
      (Lf s).Sublist (Tg (grp s) (ixj (grp s) s rfl)) := by
    intro s
    obtain ⟨k1, k2, k3, k4⟩ := hg0 (grp s) (ixj (grp s) s rfl)
    rw [hιix] at k4
    exact ⟨k1, k2, k3, k4⟩
  refine ⟨τ, fun s => Tg (grp s) (ixj (grp s) s rfl), P0, fun s => hg1 _ _, P2, P3,
    fun s t x y hst hxs hy => ⟨fun hxt hyt => ?_, fun hyt hxt => ?_⟩⟩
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
