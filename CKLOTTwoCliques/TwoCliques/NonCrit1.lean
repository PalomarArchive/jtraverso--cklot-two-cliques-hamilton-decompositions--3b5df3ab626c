/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Critical
public import CKLOTTwoCliques.TwoCliques.ManyHES

/-!
# Even matchings (CKLOT, Proposition 3.2.2)

A bipartite graph is given by a set `E` of ordered pairs from `S` to `T` (`S`, `T` disjoint), and a
decomposition of `E` by a colouring `c : V × V → ℕ` with colour classes `cls E c s`.

* `exists_equitable_matchCol`: an equitable colouring with `d + 1` matchings when `Δ ≤ d` (Vizing
  and the equitable recolouring of the robust-expanders package, Proposition 1.4.5 of the memoir);
* `move_two`: two disjoint pairs form a new colour class;
* `pair_odd`: pairing off the odd classes (the proof of Proposition 3.2.2);
* `split_even`: splitting even classes of size at least four until there are exactly `L` classes;
* `exists_even_matchings` (**Proposition 3.2.2**): if `Δ(E) ≤ d`, `e(E)` is even and
  `3(d + 1) + 2T₂ ≤ 2L ≤ e(E)`, then `E` decomposes into `L` non-empty even matchings of size at
  most `⌈e(E)/(d + 1)⌉`, the first `T₂` of which have exactly two edges.
-/

@[expose] public section

namespace CKLOT

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The colour class `s` of `c` in `E`. -/
def cls (E : Finset (V × V)) (c : V × V → ℕ) (s : ℕ) : Finset (V × V) :=
  E.filter fun p => c p = s

/-- The colour classes of `c` are matchings. -/
def IsMatchCol (E : Finset (V × V)) (c : V × V → ℕ) : Prop :=
  ∀ p ∈ E, ∀ p' ∈ E, c p = c p' → p ≠ p' → p.1 ≠ p'.1 ∧ p.2 ≠ p'.2

theorem mem_cls {E : Finset (V × V)} {c : V × V → ℕ} {s : ℕ} {p : V × V} :
    p ∈ cls E c s ↔ p ∈ E ∧ c p = s := mem_filter

theorem card_eq_sum_cls {E : Finset (V × V)} {c : V × V → ℕ} {q : ℕ}
    (hlt : ∀ p ∈ E, c p < q) : #E = ∑ s ∈ range q, #(cls E c s) :=
  card_eq_sum_card_fiberwise fun p hp => mem_range.mpr (hlt p (by exact_mod_cast hp))

/-! ### The graph of a set of pairs -/

/-- The simple graph of a set of pairs. -/
def pairGraph (E : Finset (V × V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (E : Finset (V × V)) : DecidableRel (pairGraph E).Adj := fun u v =>
  decidable_of_iff (u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)) Iff.rfl

theorem degree_pairGraph_le (E : Finset (V × V)) (v : V) :
    (pairGraph E).degree v ≤ edgeDeg E v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold edgeDeg
  refine card_le_card_of_injOn (fun w => if (v, w) ∈ E then (v, w) else (w, v)) ?_ ?_
  · intro w hw
    have hw' : (pairGraph E).Adj v w := by simpa using hw
    simp only [coe_filter, Set.mem_ofPred_eq]
    by_cases h : (v, w) ∈ E
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact ⟨hw'.2.resolve_left h, by simp⟩
  · intro w hw w' hw' h
    have hw1 : (pairGraph E).Adj v w := by simpa using hw
    have hw2 : (pairGraph E).Adj v w' := by simpa using hw'
    simp only at h
    split_ifs at h with h1 h2 h2
    · exact (Prod.mk.inj h).2
    · exact absurd (Prod.mk.inj h).2.symm hw1.1
    · exact absurd (Prod.mk.inj h).2 hw2.1
    · exact (Prod.mk.inj h).1

/-! ### Equitable colourings -/

theorem card_filter_fst_le_one {E : Finset (V × V)} {c : V × V → ℕ} (hM : IsMatchCol E c)
    (s : ℕ) (x : V) : #((cls E c s).filter fun p => p.1 = x) ≤ 1 := by
  refine card_le_one.mpr fun p hp p' hp' => ?_
  simp only [mem_filter, mem_cls] at hp hp'
  by_contra hne
  exact (hM p hp.1.1 p' hp'.1.1 (hp.1.2.trans hp'.1.2.symm) hne).1 (hp.2.trans hp'.2.symm)

theorem card_filter_snd_le_one {E : Finset (V × V)} {c : V × V → ℕ} (hM : IsMatchCol E c)
    (s : ℕ) (x : V) : #((cls E c s).filter fun p => p.2 = x) ≤ 1 := by
  refine card_le_one.mpr fun p hp p' hp' => ?_
  simp only [mem_filter, mem_cls] at hp hp'
  by_contra hne
  exact (hM p hp.1.1 p' hp'.1.1 (hp.1.2.trans hp'.1.2.symm) hne).2 (hp.2.trans hp'.2.symm)

/-- **Equitable matching colouring.** If `Δ(E) ≤ d`, then `E` has a colouring with `d + 1`
matchings whose sizes differ by at most one. -/
theorem exists_equitable_matchCol {S T : Finset V} (hST : Disjoint S T) {E : Finset (V × V)}
    (hE : ∀ p ∈ E, p.1 ∈ S ∧ p.2 ∈ T) {d : ℕ} (hdeg : ∀ v, edgeDeg E v ≤ d) :
    ∃ c : V × V → ℕ, (∀ p ∈ E, c p < d + 1) ∧ IsMatchCol E c ∧
      ∀ i < d + 1, ∀ j < d + 1, #(cls E c i) ≤ #(cls E c j) + 1 := by
  obtain ⟨C⟩ := SimpleGraph.MultiGraph.ofSimpleGraph_vizing (pairGraph E) d
    (fun v => (degree_pairGraph_le E v).trans (hdeg v))
  obtain ⟨C', hC'⟩ := C.exists_equitable
  have hmult : ∀ e, (SimpleGraph.MultiGraph.ofSimpleGraph (pairGraph E)).mult e =
      if e ∈ (pairGraph E).edgeSet then 1 else 0 := fun e => rfl
  have hcolle : ∀ e i, C'.col e i ≤ ∑ j, C'.col e j := fun e i =>
    single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)
  have hcol1 : ∀ e i, C'.col e i ≤ 1 := by
    intro e i
    have h := C'.sum_col e
    have := hcolle e i
    rw [hmult] at h
    split_ifs at h <;> omega
  have hedge : ∀ e i, C'.col e i = 1 → e ∈ (pairGraph E).edgeSet := by
    intro e i h1
    by_contra hn
    have h := C'.sum_col e
    have := hcolle e i
    rw [hmult] at h
    simp only [hn, ↓reduceIte] at h
    omega
  have huniq : ∀ e i j, C'.col e i = 1 → C'.col e j = 1 → i = j := by
    intro e i j hi hj
    by_contra hij
    have h := C'.sum_col e
    have h2 : C'.col e i + C'.col e j ≤ ∑ k, C'.col e k := by
      rw [← sum_pair hij]; exact sum_le_sum_of_subset (subset_univ _)
    rw [hmult] at h
    split_ifs at h <;> omega
  have hprop : ∀ e e' i x, C'.col e i = 1 → C'.col e' i = 1 → x ∈ e → x ∈ e' → e = e' := by
    intro e e' i x he he' hx hx'
    by_contra hne
    have h := C'.proper x i
    have h2 : C'.col e i + C'.col e' i ≤
        ∑ f ∈ univ.filter (fun f : Sym2 V => x ∈ f), C'.col f i := by
      rw [← sum_pair (f := fun f => C'.col f i) hne]
      exact sum_le_sum_of_subset fun f hf => by
        simp only [mem_insert, mem_singleton] at hf
        rcases hf with rfl | rfl <;> simp [hx, hx']
    omega
  have hne : ∀ p ∈ E, p.1 ≠ p.2 := fun p hp h =>
    disjoint_left.mp hST (hE p hp).1 (h ▸ (hE p hp).2)
  have hex : ∀ p ∈ E, ∃ i, C'.col s(p.1, p.2) i = 1 := by
    intro p hp
    have hmem : s(p.1, p.2) ∈ (pairGraph E).edgeSet :=
      (SimpleGraph.mem_edgeSet _).mpr ⟨hne p hp, Or.inl hp⟩
    have h := C'.sum_col s(p.1, p.2)
    rw [hmult, if_pos hmem] at h
    by_contra hn
    push Not at hn
    have : ∀ i, C'.col s(p.1, p.2) i = 0 := fun i => by
      have := hcol1 s(p.1, p.2) i; have := hn i; omega
    simp [this] at h
  -- orientation is determined
  have horient : ∀ p ∈ E, ∀ p' ∈ E, s(p.1, p.2) = s(p'.1, p'.2) → p = p' := by
    intro p hp p' hp' h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ (hE p' hp').2) (disjoint_left.mp hST (hE p hp).1)
  classical
  let c : V × V → ℕ := fun p =>
    if h : ∃ i, C'.col s(p.1, p.2) i = 1 then (Classical.choose h : Fin (d + 1)).val else 0
  have hc : ∀ p ∈ E, ∀ i : Fin (d + 1), C'.col s(p.1, p.2) i = 1 ↔ c p = i.val := by
    intro p hp i
    have h := hex p hp
    have hspec := Classical.choose_spec h
    simp only [c, h, ↓reduceDIte]
    constructor
    · intro hi; rw [huniq _ _ _ hspec hi]
    · intro hi
      rw [← Fin.ext_iff.mpr hi]
      exact hspec
  have hlt : ∀ p ∈ E, c p < d + 1 := by
    intro p hp
    simp only [c, hex p hp, ↓reduceDIte]
    exact (Classical.choose (hex p hp)).isLt
  -- the classes and the colour masses
  have hmass : ∀ i : Fin (d + 1), #(cls E c i) = C'.colourMass i := by
    intro i
    have hm : C'.colourMass i = #(univ.filter fun e : Sym2 V => C'.col e i = 1) := by
      rw [card_filter]
      show ∑ e, C'.col e i = _
      refine sum_congr rfl fun e _ => ?_
      have := hcol1 e i
      split_ifs with h <;> omega
    rw [hm]
    have himg : (cls E c i).image (fun p => s(p.1, p.2)) =
        univ.filter fun e : Sym2 V => C'.col e i = 1 := by
      ext e
      simp only [mem_image, mem_cls, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨p, ⟨hp, hpi⟩, rfl⟩
        exact (hc p hp i).mpr hpi
      · intro he
        have hmem := hedge e i he
        induction e using Sym2.ind with
        | h a b =>
          rw [SimpleGraph.mem_edgeSet] at hmem
          rcases hmem.2 with hab | hba
          · exact ⟨(a, b), ⟨hab, (hc _ hab i).mp he⟩, rfl⟩
          · refine ⟨(b, a), ⟨hba, (hc _ hba i).mp (by rw [Sym2.eq_swap]; exact he)⟩, ?_⟩
            exact Sym2.eq_swap
    rw [← himg, card_image_of_injOn]
    intro p hp p' hp' h
    exact horient p (mem_cls.mp hp).1 p' (mem_cls.mp hp').1 h
  refine ⟨c, hlt, ?_, ?_⟩
  · intro p hp p' hp' hcc hpp
    set i : Fin (d + 1) := ⟨c p, hlt p hp⟩
    have h1 : C'.col s(p.1, p.2) i = 1 := (hc p hp i).mpr rfl
    have h2 : C'.col s(p'.1, p'.2) i = 1 := (hc p' hp' i).mpr hcc.symm
    have hne' : s(p.1, p.2) ≠ s(p'.1, p'.2) := fun h => hpp (horient p hp p' hp' h)
    refine ⟨fun h => hne' ?_, fun h => hne' ?_⟩
    · exact hprop _ _ i p.1 h1 h2 (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_left _ _)
    · exact hprop _ _ i p.2 h1 h2 (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_right _ _)
  · intro i hi j hj
    have := hC' ⟨i, hi⟩ ⟨j, hj⟩
    rw [← hmass, ← hmass] at this
    exact this

/-! ### Moving two disjoint pairs into a new class -/

theorem move_two {E : Finset (V × V)} {c : V × V → ℕ} {q : ℕ} (hlt : ∀ p ∈ E, c p < q)
    (hM : IsMatchCol E c) {e e' : V × V} (he : e ∈ E) (he' : e' ∈ E) (hee : e ≠ e')
    (h1 : e.1 ≠ e'.1) (h2 : e.2 ≠ e'.2) :
    ∃ c' : V × V → ℕ, (∀ p ∈ E, c' p < q + 1) ∧ IsMatchCol E c' ∧ cls E c' q = {e, e'} ∧
      ∀ s, s ≠ q → cls E c' s = (cls E c s) \ {e, e'} := by
  classical
  refine ⟨fun p => if p = e ∨ p = e' then q else c p, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only
    split_ifs
    · omega
    · have := hlt p hp; omega
  · intro p hp p' hp' hcc hpp
    simp only at hcc
    by_cases hp1 : p = e ∨ p = e' <;> by_cases hp2 : p' = e ∨ p' = e' <;>
      simp only [hp1, hp2, ↓reduceIte] at hcc
    · rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl
      · exact absurd rfl hpp
      · exact ⟨h1, h2⟩
      · exact ⟨fun h => h1 h.symm, fun h => h2 h.symm⟩
      · exact absurd rfl hpp
    · exact absurd hcc (ne_of_gt (hlt p' hp'))
    · exact absurd hcc (ne_of_lt (hlt p hp))
    · exact hM p hp p' hp' hcc hpp
  · ext p
    simp only [mem_cls, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hp, hpq⟩
      by_contra h
      simp only [h, ↓reduceIte] at hpq
      exact absurd hpq (ne_of_lt (hlt p hp))
    · rintro (rfl | rfl)
      · exact ⟨he, by simp⟩
      · exact ⟨he', by simp⟩
  · intro s hs
    ext p
    simp only [mem_cls, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hp, hps⟩
      by_cases h : p = e ∨ p = e'
      · simp only [h, ↓reduceIte] at hps; exact absurd hps.symm hs
      · simp only [h, ↓reduceIte] at hps; exact ⟨⟨hp, hps⟩, h⟩
    · rintro ⟨⟨hp, hps⟩, h⟩
      simp only [h, ↓reduceIte]
      exact ⟨hp, hps⟩

theorem card_sdiff_pair_add {X : Finset (V × V)} {e e' : V × V} (hee : e ≠ e') :
    #(X \ {e, e'}) + (if e ∈ X then 1 else 0) + (if e' ∈ X then 1 else 0) = #X := by
  have h := card_sdiff_add_card_inter X {e, e'}
  have h2 : #(X ∩ {e, e'}) = (if e ∈ X then 1 else 0) + (if e' ∈ X then 1 else 0) := by
    rw [inter_comm, ← filter_mem_eq_inter, filter_insert, filter_singleton]
    by_cases h1 : e ∈ X <;> by_cases h2 : e' ∈ X <;> simp [h1, h2, hee]
  omega

/-- The sizes after `move_two`. -/
theorem card_cls_move {E : Finset (V × V)} {c c' : V × V → ℕ} {q : ℕ} {e e' : V × V}
    (he : e ∈ E) (he' : e' ∈ E) (hee : e ≠ e') (hq : cls E c' q = {e, e'})
    (hs : ∀ s, s ≠ q → cls E c' s = (cls E c s) \ {e, e'}) (s : ℕ) (h : s ≠ q) :
    #(cls E c' s) + (if c e = s then 1 else 0) + (if c e' = s then 1 else 0) =
      #(cls E c s) := by
  rw [hs s h]
  have := card_sdiff_pair_add (X := cls E c s) hee
  simp only [mem_cls, he, he', true_and] at this
  exact this

theorem not_odd_pred {x : ℕ} (hx : Odd x) : ¬ Odd (x - 1) := by
  rintro ⟨m, hm⟩
  obtain ⟨k, hk⟩ := hx
  omega

/-! ### Pairing off the odd classes -/

theorem pair_odd {E : Finset (V × V)} (hEv : Even #E) {U : ℕ} (hU : 2 ≤ U) :
    ∀ n : ℕ, ∀ (c : V × V → ℕ) (q : ℕ), (∀ p ∈ E, c p < q) → IsMatchCol E c →
      (∀ s < q, 0 < #(cls E c s) ∧ #(cls E c s) ≤ U ∧ (Odd #(cls E c s) → 3 ≤ #(cls E c s))) →
      #((range q).filter fun s => Odd #(cls E c s)) = n →
      ∃ (c' : V × V → ℕ) (q' : ℕ), (∀ p ∈ E, c' p < q') ∧ IsMatchCol E c' ∧
        (∀ s < q', 0 < #(cls E c' s) ∧ #(cls E c' s) ≤ U ∧ Even #(cls E c' s)) ∧
        2 * q' ≤ 2 * q + n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c q hlt hM hcl hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine ⟨c, q, hlt, hM, fun s hs => ⟨(hcl s hs).1, (hcl s hs).2.1, ?_⟩, by omega⟩
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have : s ∈ (range q).filter fun s => Odd #(cls E c s) :=
      mem_filter.mpr ⟨mem_range.mpr hs, hodd⟩
    rw [card_eq_zero] at hn
    simp [hn] at this
  -- the number of odd classes is even
  have hev : Even n := by
    rw [← hn, ← even_sum_iff_even_card_odd, ← card_eq_sum_cls hlt]
    exact hEv
  have h2 : 1 < #((range q).filter fun s => Odd #(cls E c s)) := by
    rw [hn]
    rcases hev with ⟨k, hk⟩
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h2
  simp only [mem_filter, mem_range] at ha hb
  have ha3 := (hcl a ha.1).2.2 ha.2
  have hb3 := (hcl b hb.1).2.2 hb.2
  obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < #(cls E c a))
  -- a pair of class `b` disjoint from `e`
  set Y := ((cls E c b).filter fun p => p.1 = e.1) ∪ ((cls E c b).filter fun p => p.2 = e.2)
    with hY
  have hbig : 0 < #(cls E c b \ Y) := by
    have h1 := card_filter_fst_le_one hM b e.1
    have h2 := card_filter_snd_le_one hM b e.2
    have h3 : #Y ≤ _ := card_union_le ((cls E c b).filter fun p => p.1 = e.1)
      ((cls E c b).filter fun p => p.2 = e.2)
    have h4 := card_sdiff_add_card_inter (cls E c b) Y
    have h5 : #(cls E c b ∩ Y) ≤ #Y := card_le_card inter_subset_right
    omega
  obtain ⟨e', he'⟩ := card_pos.mp hbig
  simp only [mem_sdiff, hY, mem_union, mem_filter, not_or, not_and] at he'
  obtain ⟨he'b, hn1, hn2⟩ := he'
  have heE := (mem_cls.mp he).1
  have he'E := (mem_cls.mp he'b).1
  have hca : c e = a := (mem_cls.mp he).2
  have hcb : c e' = b := (mem_cls.mp he'b).2
  have hee : e ≠ e' := fun h => hab (hca.symm.trans (h ▸ hcb))
  have h1 : e.1 ≠ e'.1 := fun h => hn1 he'b h.symm
  have h2' : e.2 ≠ e'.2 := fun h => hn2 he'b h.symm
  obtain ⟨c', hlt', hM', hq, hs⟩ := move_two hlt hM heE he'E hee h1 h2'
  have hsz := card_cls_move heE he'E hee hq hs
  have hqa : a ≠ q := Nat.ne_of_lt ha.1
  have hqb : b ≠ q := Nat.ne_of_lt hb.1
  have hsa : #(cls E c' a) + 1 = #(cls E c a) := by
    have := hsz a hqa
    rw [if_pos hca, if_neg (fun h => hab (h.symm.trans hcb))] at this; omega
  have hsb : #(cls E c' b) + 1 = #(cls E c b) := by
    have := hsz b hqb
    rw [if_neg (fun h => hab (hca.symm.trans h)), if_pos hcb] at this; omega
  have hsq : #(cls E c' q) = 2 := by rw [hq, card_pair hee]
  have hso : ∀ s, s ≠ a → s ≠ b → s ≠ q → #(cls E c' s) = #(cls E c s) := by
    intro s h1 h2 h3
    have := hsz s h3
    rw [if_neg (fun h => h1 (h.symm.trans hca)), if_neg (fun h => h2 (h.symm.trans hcb))]
      at this
    omega
  have hcl' : ∀ s < q + 1, 0 < #(cls E c' s) ∧ #(cls E c' s) ≤ U ∧
      (Odd #(cls E c' s) → 3 ≤ #(cls E c' s)) := by
    intro s hs
    by_cases hsq' : s = q
    · subst hsq'; rw [hsq]; exact ⟨by omega, hU, fun h => absurd h (by decide)⟩
    by_cases hsa' : s = a
    · subst hsa'
      have := (hcl s ha.1).2.1
      refine ⟨by omega, by omega, fun h => absurd h ?_⟩
      rw [show #(cls E c' s) = #(cls E c s) - 1 by omega]
      exact not_odd_pred ha.2
    by_cases hsb' : s = b
    · subst hsb'
      have := (hcl s hb.1).2.1
      refine ⟨by omega, by omega, fun h => absurd h ?_⟩
      rw [show #(cls E c' s) = #(cls E c s) - 1 by omega]
      exact not_odd_pred hb.2
    rw [hso s hsa' hsb' hsq']
    exact hcl s (by omega)
  have hn' : #((range (q + 1)).filter fun s => Odd #(cls E c' s)) = n - 2 := by
    have hset : (range (q + 1)).filter (fun s => Odd #(cls E c' s)) =
        ((range q).filter fun s => Odd #(cls E c s)).filter fun s => s ≠ a ∧ s ≠ b := by
      ext s
      simp only [mem_filter, mem_range]
      by_cases hsq' : s = q
      · subst hsq'; rw [hsq]; simp
      by_cases hsa' : s = a
      · subst hsa'
        rw [show #(cls E c' s) = #(cls E c s) - 1 by omega]
        simp [not_odd_pred ha.2]
      by_cases hsb' : s = b
      · subst hsb'
        rw [show #(cls E c' s) = #(cls E c s) - 1 by omega]
        simp [not_odd_pred hb.2]
      rw [hso s hsa' hsb' hsq']
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, hsa', hsb'⟩
      · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨by omega, h2⟩
    rw [hset]
    have hc := card_filter_add_card_filter_not (s := (range q).filter fun s =>
      Odd #(cls E c s)) (fun s => s ≠ a ∧ s ≠ b)
    have hab2 : ((range q).filter fun s => Odd #(cls E c s)).filter
        (fun s => ¬ (s ≠ a ∧ s ≠ b)) = {a, b} := by
      ext s
      simp only [mem_filter, mem_range, not_and, not_not, mem_insert, mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        by_cases hsa' : s = a
        · exact Or.inl hsa'
        · exact Or.inr (h hsa')
      · rintro (rfl | rfl)
        · exact ⟨ha, fun h => absurd rfl h⟩
        · exact ⟨hb, fun _ => rfl⟩
    rw [hab2, card_pair hab, hn] at hc
    omega
  obtain ⟨c'', q'', h1, h2, h3, h4⟩ := ih (n - 2) (by omega) c' (q + 1) hlt' hM' hcl' hn'
  exact ⟨c'', q'', h1, h2, h3, by omega⟩

/-! ### Splitting even classes -/

theorem split_even {E : Finset (V × V)} {U L q₁ : ℕ} (hU : 2 ≤ U) (hEL : 2 * L ≤ #E) :
    ∀ k : ℕ, ∀ (c : V × V → ℕ) (q : ℕ), L - q = k → q ≤ L → q₁ ≤ q → (∀ p ∈ E, c p < q) →
      IsMatchCol E c →
      (∀ s < q, 0 < #(cls E c s) ∧ #(cls E c s) ≤ U ∧ Even #(cls E c s)) →
      (∀ s, q₁ ≤ s → s < q → #(cls E c s) = 2) →
      ∃ c' : V × V → ℕ, (∀ p ∈ E, c' p < L) ∧ IsMatchCol E c' ∧
        (∀ s < L, 0 < #(cls E c' s) ∧ #(cls E c' s) ≤ U ∧ Even #(cls E c' s)) ∧
        (∀ s, q₁ ≤ s → s < L → #(cls E c' s) = 2) := by
  intro k
  induction k with
  | zero =>
    intro c q hk hqL _ hlt hM hcl h2
    have : q = L := by omega
    subst this
    exact ⟨c, hlt, hM, hcl, h2⟩
  | succ k ih =>
    intro c q hk hqL hq₁ hlt hM hcl h2
    -- a class with at least four pairs
    have hbig : ∃ a < q, 4 ≤ #(cls E c a) := by
      by_contra hn
      push Not at hn
      have hle : ∀ s ∈ range q, #(cls E c s) ≤ 2 := by
        intro s hs
        have hs' := mem_range.mp hs
        have := hn s hs'
        obtain ⟨m, hm⟩ := (hcl s hs').2.2
        omega
      have := sum_le_sum hle
      rw [← card_eq_sum_cls hlt, sum_const, card_range, smul_eq_mul] at this
      omega
    obtain ⟨a, haq, ha4⟩ := hbig
    have haq₁ : a < q₁ := by
      by_contra h
      have := h2 a (by omega) haq
      omega
    obtain ⟨e, he, e', he', hee⟩ := one_lt_card.mp (by omega : 1 < #(cls E c a))
    have heE := (mem_cls.mp he).1
    have he'E := (mem_cls.mp he').1
    have hca : c e = a := (mem_cls.mp he).2
    have hca' : c e' = a := (mem_cls.mp he').2
    obtain ⟨hd1, hd2⟩ := hM e heE e' he'E (hca.trans hca'.symm) hee
    obtain ⟨c', hlt', hM', hq, hs⟩ := move_two hlt hM heE he'E hee hd1 hd2
    have hsz := card_cls_move heE he'E hee hq hs
    have hqa : a ≠ q := Nat.ne_of_lt haq
    have hsa : #(cls E c' a) + 2 = #(cls E c a) := by
      have := hsz a hqa
      rw [if_pos hca, if_pos hca'] at this; omega
    have hsq : #(cls E c' q) = 2 := by rw [hq, card_pair hee]
    have hso : ∀ s, s ≠ a → s ≠ q → #(cls E c' s) = #(cls E c s) := by
      intro s h1 h3
      have := hsz s h3
      rw [if_neg (fun h => h1 (h.symm.trans hca)), if_neg (fun h => h1 (h.symm.trans hca'))]
        at this
      omega
    refine ih c' (q + 1) (by omega) (by omega) (by omega) hlt' hM' ?_ ?_
    · intro s hs
      by_cases hsq' : s = q
      · subst hsq'; rw [hsq]; exact ⟨by omega, hU, even_two⟩
      by_cases hsa' : s = a
      · subst hsa'
        have h := hcl s haq
        refine ⟨by omega, by omega, ?_⟩
        obtain ⟨m, hm⟩ := h.2.2
        exact ⟨m - 1, by omega⟩
      rw [hso s hsa' hsq']
      exact hcl s (by omega)
    · intro s hs1 hs2
      by_cases hsq' : s = q
      · subst hsq'; exact hsq
      rw [hso s (by omega) hsq']
      exact h2 s hs1 (by omega)

/-- **Proposition 3.2.2.** Let `E` be a set of pairs from `S` to `T` with `Δ(E) ≤ d`, `e(E)` even
and `3(d + 1) + 2T₂ ≤ 2L ≤ e(E)`. Then `E` decomposes into `L` non-empty even matchings (colour
classes `s < L` of `c`), each of size at most `(e(E) + d + 1)/(d + 1)`, and the classes `s < T₂`
have exactly two pairs. (The memoir uses König's theorem with `2λn/3` colours; here Vizing's `d + 1`
colours suffice.) -/
theorem exists_even_matchings {S T : Finset V} (hST : Disjoint S T) {E : Finset (V × V)}
    (hE : ∀ p ∈ E, p.1 ∈ S ∧ p.2 ∈ T) {d L T₂ : ℕ} (hdeg : ∀ v, edgeDeg E v ≤ d)
    (hEv : Even #E) (hL : 3 * (d + 1) + 2 * T₂ ≤ 2 * L) (hEL : 2 * L ≤ #E) :
    ∃ c : V × V → ℕ, (∀ p ∈ E, c p < L) ∧ IsMatchCol E c ∧
      (∀ s < L, Even #(cls E c s) ∧ 0 < #(cls E c s) ∧ (d + 1) * #(cls E c s) ≤ #E + (d + 1)) ∧
      ∀ s < T₂, #(cls E c s) = 2 := by
  obtain ⟨c, hlt, hM, heq⟩ := exists_equitable_matchCol hST hE hdeg
  have hsum := card_eq_sum_cls hlt
  set U := (#E + (d + 1)) / (d + 1) with hUdef
  have hUiff : ∀ x, x ≤ U ↔ (d + 1) * x ≤ #E + (d + 1) := by
    intro x
    rw [hUdef, Nat.le_div_iff_mul_le (by omega), mul_comm]
  -- bounds on the class sizes
  have hup : ∀ i < d + 1, (d + 1) * #(cls E c i) ≤ #E + (d + 1) := by
    intro i hi
    have : ∑ j ∈ range (d + 1), #(cls E c i) ≤ ∑ j ∈ range (d + 1), (#(cls E c j) + 1) :=
      sum_le_sum fun j hj => heq i hi j (mem_range.mp hj)
    rw [sum_const, card_range, smul_eq_mul, sum_add_distrib, ← hsum] at this
    simp at this
    linarith
  have hlow : ∀ i < d + 1, #E ≤ (d + 1) * (#(cls E c i) + 1) := by
    intro i hi
    have : ∑ j ∈ range (d + 1), #(cls E c j) ≤ ∑ j ∈ range (d + 1), (#(cls E c i) + 1) :=
      sum_le_sum fun j hj => heq j (mem_range.mp hj) i hi
    rw [sum_const, card_range, smul_eq_mul, ← hsum] at this
    exact this
  have hU2 : 2 ≤ U := by rw [hUiff]; nlinarith
  have hcl : ∀ s < d + 1, 0 < #(cls E c s) ∧ #(cls E c s) ≤ U ∧
      (Odd #(cls E c s) → 3 ≤ #(cls E c s)) := by
    intro s hs
    have h1 := hlow s hs
    have h2 : 2 ≤ #(cls E c s) := by
      by_contra h
      push Not at h
      have : (d + 1) * (#(cls E c s) + 1) ≤ (d + 1) * 2 :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    refine ⟨by omega, (hUiff _).mpr (hup s hs), fun ho => ?_⟩
    obtain ⟨k, hk⟩ := ho
    omega
  have hodd : #((range (d + 1)).filter fun s => Odd #(cls E c s)) ≤ d + 1 :=
    (card_filter_le _ _).trans (by simp)
  obtain ⟨c₁, q₁, hlt₁, hM₁, hcl₁, hq₁⟩ := pair_odd hEv hU2 _ c (d + 1) hlt hM hcl rfl
  have hq₁L : q₁ + T₂ ≤ L := by omega
  obtain ⟨c₂, hlt₂, hM₂, hcl₂, h2₂⟩ := split_even (q₁ := q₁) hU2 hEL (L - q₁) c₁ q₁ rfl
    (by omega) le_rfl hlt₁ hM₁ hcl₁ (fun s h1 h2 => absurd h2 (by omega))
  -- reverse the order of the classes
  refine ⟨fun p => L - 1 - c₂ p, ?_, ?_, ?_, ?_⟩
  · intro p hp; have := hlt₂ p hp; show L - 1 - c₂ p < L; omega
  · intro p hp p' hp' hcc hpp
    have := hlt₂ p hp; have := hlt₂ p' hp'
    exact hM₂ p hp p' hp' (by simp only at hcc; omega) hpp
  · have hrev : ∀ s < L, cls E (fun p => L - 1 - c₂ p) s = cls E c₂ (L - 1 - s) := by
      intro s hs
      ext p
      simp only [mem_cls]
      constructor
      · rintro ⟨hp, h⟩; have := hlt₂ p hp; exact ⟨hp, by omega⟩
      · rintro ⟨hp, h⟩; have := hlt₂ p hp; exact ⟨hp, by omega⟩
    intro s hs
    rw [hrev s hs]
    obtain ⟨h1, h2, h3⟩ := hcl₂ (L - 1 - s) (by omega)
    exact ⟨h3, h1, (hUiff _).mp h2⟩
  · intro s hs
    have hrev : cls E (fun p => L - 1 - c₂ p) s = cls E c₂ (L - 1 - s) := by
      ext p
      simp only [mem_cls]
      constructor
      · rintro ⟨hp, h⟩; have := hlt₂ p hp; exact ⟨hp, by omega⟩
      · rintro ⟨hp, h⟩; have := hlt₂ p hp; exact ⟨hp, by omega⟩
    rw [hrev]
    exact h2₂ _ (by omega) (by omega)

end CKLOT
