import RotaBinary.PairWindow

/-!
# The complement row bounds the pair windows of a further row

Let rows `0, 1` of a frame of five bases of `𝔽₂⁶` be the coordinate basis and row `2` the
complement basis `J + e_t`, and let the frame have a pair window at a row `i0` outside these
three. Since `Φ` is invertible, `Φ J` is nonzero at some row `c`; the columns `c` and
`pairPartner c` share the window of the rows `c` and `pairPartner c` of `Φ`, and each holds one
vector `J + e_p` of the complement row. If the vector of a further row `k` in one of these columns
were a coordinate vector, the form of row `c` would be fixed by its values on five distinct
coordinates and by its sum (`row_eq_smul_of_five_values`), the form of row `pairPartner c` would
be a multiple of it, and `Φ` would be singular (`det_eq_zero_of_complement_window`); it is not `J`
either, since `Φ J` is nonzero at `c`. So the row `k` has two distinct vectors that are neither
coordinate vectors nor `J` (`exists_offCoordinate_pair_of_pairWindow`).

Hence the frame `(e, e, J - I, V, W)` has no pair window at the row `4` when all vectors of `V`
but one are coordinate vectors or `J`, and none at the row `3` under the same condition on `W`
(`not_pairWindow_four_of_offCoordinate_le_one`, `not_pairWindow_three_of_offCoordinate_le_one`).
This holds for `allOnesRow` and `transvectionRow`: the frame
`(e, e, J - I, allOnesRow, allOnesRow)` has no pair window at the rows `3, 4`
(`allOnesFrame_not_pairWindow_three_four`), and the frame
`(e, e, J - I, transvectionRow, allOnesRow)`, with two rows `3, 4` different as sets, lies in the
remainder of `R2' 5` and has no pair window at these rows
(`transvectionAllOnesFrame_remainder_not_pairWindow`).

## decide sites

`pairPartner_ne_self` (one fixed involution without fixed points),
`transvectionRow_zero_ne_allOnesRow` (one fixed vector against the six fixed vectors of
`allOnesRow`), the fixed value `(2 : ZMod 2) = 0` and inequalities of fixed indices of `Fin 5`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The partner of a coordinate is another coordinate. -/
theorem pairPartner_ne_self : ∀ c : Fin 6, pairPartner c ≠ c := by
  decide

/-- **A form pinned by five values.** If `f` vanishes on three distinct coordinates `a, b, q`, is
`1` at two distinct coordinates `p, p'` and has sum `1`, then every `g` that vanishes on `a, b, q`
and equals its own sum at `p` and `p'` is its sum times `f`. -/
theorem row_eq_smul_of_five_values (f g : Fin 6 → ZMod 2) (a b q p p' : Fin 6)
    (hab : a ≠ b) (haq : a ≠ q) (hbq : b ≠ q) (hpp : p ≠ p')
    (hfa : f a = 0) (hfb : f b = 0) (hfq : f q = 0) (hfp : f p = 1) (hfp' : f p' = 1)
    (hf : ∑ s, f s = 1) (hga : g a = 0) (hgb : g b = 0) (hgq : g q = 0)
    (hgp : g p = ∑ s, g s) (hgp' : g p' = ∑ s, g s) :
    g = (∑ s, g s) • f := by
  classical
  obtain ⟨G, hG⟩ : ∃ G, ∑ s, g s = G := ⟨_, rfl⟩
  rw [hG] at hgp hgp' ⊢
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hpa : p ≠ a := fun e => by rw [e, hfa] at hfp; exact zero_ne_one hfp
  have hpb : p ≠ b := fun e => by rw [e, hfb] at hfp; exact zero_ne_one hfp
  have hpq : p ≠ q := fun e => by rw [e, hfq] at hfp; exact zero_ne_one hfp
  have hpa' : p' ≠ a := fun e => by rw [e, hfa] at hfp'; exact zero_ne_one hfp'
  have hpb' : p' ≠ b := fun e => by rw [e, hfb] at hfp'; exact zero_ne_one hfp'
  have hpq' : p' ≠ q := fun e => by rw [e, hfq] at hfp'; exact zero_ne_one hfp'
  have hS0 : ∀ s ∈ ({a, b, q, p, p'} : Finset (Fin 6)), g s + G * f s = 0 := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with e | e | e | e | e <;> rw [e]
    · rw [hga, hfa, mul_zero, add_zero]
    · rw [hgb, hfb, mul_zero, add_zero]
    · rw [hgq, hfq, mul_zero, add_zero]
    · rw [hgp, hfp]
      linear_combination G * h2
    · rw [hgp', hfp']
      linear_combination G * h2
  have hcard : ({a, b, q, p, p'} : Finset (Fin 6)).card = 5 := by
    have n1 : p ∉ ({p'} : Finset (Fin 6)) := by simp [hpp]
    have n2 : q ∉ ({p, p'} : Finset (Fin 6)) := by simp [hpq.symm, hpq'.symm]
    have n3 : b ∉ ({q, p, p'} : Finset (Fin 6)) := by simp [hbq, hpb.symm, hpb'.symm]
    have n4 : a ∉ ({b, q, p, p'} : Finset (Fin 6)) := by simp [hab, haq, hpa.symm, hpa'.symm]
    rw [Finset.card_insert_of_notMem n4, Finset.card_insert_of_notMem n3,
      Finset.card_insert_of_notMem n2, Finset.card_insert_of_notMem n1, Finset.card_singleton]
  have hc1 : ({a, b, q, p, p'} : Finset (Fin 6))ᶜ.card = 1 := by
    rw [Finset.card_compl, hcard, Fintype.card_fin]
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 hc1
  have hsum : ∑ s, (g s + G * f s) = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hf, hG]
    linear_combination G * h2
  have hall : ∀ s, g s + G * f s = 0 := by
    intro s
    by_cases hs : s ∈ ({a, b, q, p, p'} : Finset (Fin 6))
    · exact hS0 s hs
    · have hst : s = t := by
        have hm : s ∈ ({a, b, q, p, p'} : Finset (Fin 6))ᶜ := Finset.mem_compl.2 hs
        rw [ht] at hm
        exact Finset.mem_singleton.1 hm
      have e := Finset.sum_add_sum_compl ({a, b, q, p, p'} : Finset (Fin 6))
        (fun s => g s + G * f s)
      rw [Finset.sum_eq_zero hS0, zero_add, ht, Finset.sum_singleton, hsum] at e
      rw [hst]
      exact e
  funext s
  rw [Pi.smul_apply, smul_eq_mul]
  linear_combination hall s - G * f s * h2

/-- **The window of the complement row forces a singular matrix.** If the rows `c ≠ c'` of `Φ`
vanish on three distinct coordinates `a, b, q` and on the complement vectors `J + e_p`, `J + e_p'`
with `p ≠ p'`, and row `c` has nonzero sum, then `det Φ = 0`. -/
theorem det_eq_zero_of_complement_window (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)) (c c' : Fin 6)
    (hcc : c ≠ c') (hJ : ∑ s, Φ c s ≠ 0) (a b q p p' : Fin 6) (hab : a ≠ b) (haq : a ≠ q)
    (hbq : b ≠ q) (hpp : p ≠ p')
    (hr : ∀ r, r = c ∨ r = c' → Φ r a = 0 ∧ Φ r b = 0 ∧ Φ r q = 0 ∧
      ∑ s, Φ r s - Φ r p = 0 ∧ ∑ s, Φ r s - Φ r p' = 0) :
    Φ.det = 0 := by
  have hf1 : ∑ s, Φ c s = 1 := zmod_two_eq_one_of_ne_zero _ hJ
  obtain ⟨ha, hb, hq, hp, hp'⟩ := hr c (Or.inl rfl)
  obtain ⟨ga, gb, gq, gp, gp'⟩ := hr c' (Or.inr rfl)
  have hfp : Φ c p = 1 := by rw [← hf1]; exact (sub_eq_zero.1 hp).symm
  have hfp' : Φ c p' = 1 := by rw [← hf1]; exact (sub_eq_zero.1 hp').symm
  have hrow := row_eq_smul_of_five_values (Φ c) (Φ c') a b q p p' hab haq hbq hpp ha hb hq hfp
    hfp' hf1 ga gb gq (sub_eq_zero.1 gp).symm (sub_eq_zero.1 gp').symm
  by_cases hG : ∑ s, Φ c' s = 0
  · refine Matrix.det_eq_zero_of_row_eq_zero c' fun j => ?_
    rw [hrow, hG, zero_smul, Pi.zero_apply]
  · refine Matrix.det_zero_of_row_eq hcc ?_
    rw [hrow, zmod_two_eq_one_of_ne_zero _ hG, one_smul]

/-- **One column of the window.** In a column whose rows other than `i0` lie in the window of the
rows `c, c'` of an invertible `Φ` with `Φ J` nonzero at `c`, the vector of the row `k` is neither
a coordinate vector nor `J`, provided a second complement vector `J + e_p'` lies in the window. -/
theorem offCoordinate_of_complement_window (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2) (i0 k : Fin 5)
    (h0 : A 0 = fun t => Pi.single t 1) (h1 : A 1 = fun t => Pi.single t 1)
    (h2 : A 2 = complementBasis) (h0i : (0 : Fin 5) ≠ i0) (h1i : (1 : Fin 5) ≠ i0)
    (h2i : (2 : Fin 5) ≠ i0) (hki : k ≠ i0) (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    (Φ : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hΦ : Φ.det ≠ 0) (c c' : Fin 6) (hcc : c ≠ c')
    (hJ : ∑ s, Φ c s ≠ 0) (σ : Fin 5 → Fin 6) (p' : Fin 6) (hp' : σ 2 ≠ p')
    (hind : LinearIndependent (ZMod 2) fun i : {i // i ≠ i0} => A i.1 (σ i.1))
    (hw : ∀ i, i ≠ i0 → ∀ r, r = c ∨ r = c' → (Φ *ᵥ A i (σ i)) r = 0)
    (hw' : ∀ r, r = c ∨ r = c' → (Φ *ᵥ complementBasis p') r = 0) :
    (∀ t, A k (σ k) ≠ Pi.single t 1) ∧ A k (σ k) ≠ fun _ => 1 := by
  have hJv : ∀ r, (Φ *ᵥ fun _ : Fin 6 => (1 : ZMod 2)) r = ∑ s, Φ r s := fun r => by
    simp [Matrix.mulVec, dotProduct]
  refine ⟨fun t e => hΦ ?_, fun e => hJ ?_⟩
  · have hidx : ∀ (i j : Fin 5) (hi : i ≠ i0) (hj : j ≠ i0), A i (σ i) = A j (σ j) → i = j :=
      fun i j hi hj e => congrArg Subtype.val
        (hind.injective (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e)
    have hab : σ 0 ≠ σ 1 := fun e' => by
      have := hidx 0 1 h0i h1i (by rw [h0, h1, e'])
      exact absurd this (by decide)
    have haq : σ 0 ≠ t := fun e' => by
      have := hidx 0 k h0i hki (by rw [e, h0, e'])
      exact hk0 this.symm
    have hbq : σ 1 ≠ t := fun e' => by
      have := hidx 1 k h1i hki (by rw [e, h1, e'])
      exact hk1 this.symm
    refine det_eq_zero_of_complement_window Φ c c' hcc hJ (σ 0) (σ 1) t (σ 2) p' hab haq hbq
      hp' fun r hr => ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := hw 0 h0i r hr
      simp only [h0, mulVec_coord_apply] at this
      exact this
    · have := hw 1 h1i r hr
      simp only [h1, mulVec_coord_apply] at this
      exact this
    · have := hw k hki r hr
      rw [e, mulVec_coord_apply] at this
      exact this
    · have := hw 2 h2i r hr
      rw [h2, mulVec_complementBasis_apply] at this
      exact this
    · have := hw' r hr
      rw [mulVec_complementBasis_apply] at this
      exact this
  · have := hw k hki c (Or.inl rfl)
    rw [e, hJv] at this
    exact this

/-- **The complement row leaves two vectors of a further row off the coordinates and off `J`.** If
rows `0, 1` are the coordinate basis and row `2` the complement basis, a pair window at a row `i0`
outside them gives two distinct vectors of every other row `k ≠ 0, 1` that are neither coordinate
vectors nor `J`. -/
theorem exists_offCoordinate_pair_of_pairWindow (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2)
    (i0 k : Fin 5) (h0 : A 0 = fun t => Pi.single t 1) (h1 : A 1 = fun t => Pi.single t 1)
    (h2 : A 2 = complementBasis) (h0i : (0 : Fin 5) ≠ i0) (h1i : (1 : Fin 5) ≠ i0)
    (h2i : (2 : Fin 5) ≠ i0) (hki : k ≠ i0) (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    (h : PairWindow A i0) :
    ∃ q q' : Fin 6, q ≠ q' ∧ (∀ t, A k q ≠ Pi.single t 1) ∧ A k q ≠ (fun _ => 1) ∧
      (∀ t, A k q' ≠ Pi.single t 1) ∧ A k q' ≠ (fun _ => 1) := by
  obtain ⟨Φ, σ0, hΦ, hker, hind⟩ := h
  have hJv : (fun _ : Fin 6 => (1 : ZMod 2)) ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  have hJ : Φ *ᵥ (fun _ : Fin 6 => (1 : ZMod 2)) ≠ 0 :=
    fun e => hJv (Matrix.eq_zero_of_mulVec_eq_zero hΦ e)
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hJ
  have hJc : ∑ s, Φ c s ≠ 0 := by
    have hv : (Φ *ᵥ fun _ : Fin 6 => (1 : ZMod 2)) c = ∑ s, Φ c s := by
      simp [Matrix.mulVec, dotProduct]
    intro e
    apply hc
    rw [hv, e, Pi.zero_apply]
  have hne : c ≠ pairPartner c := (pairPartner_ne_self c).symm
  have hwc : ∀ i, i ≠ i0 → ∀ r, r = c ∨ r = pairPartner c → (Φ *ᵥ A i (σ0 i c)) r = 0 := by
    intro i hi r hr
    rcases hr with hr | hr <;> rw [hr]
    · exact (hker c i hi).1
    · exact (hker c i hi).2
  have hwc' : ∀ i, i ≠ i0 → ∀ r, r = c ∨ r = pairPartner c →
      (Φ *ᵥ A i (σ0 i (pairPartner c))) r = 0 := by
    intro i hi r hr
    have hk := hker (pairPartner c) i hi
    rw [pairPartner_pairPartner] at hk
    rcases hr with hr | hr <;> rw [hr]
    · exact hk.2
    · exact hk.1
  have hp : σ0 2 c ≠ σ0 2 (pairPartner c) := fun e => hne ((σ0 2).injective e)
  have hq : σ0 k c ≠ σ0 k (pairPartner c) := fun e => hne ((σ0 k).injective e)
  have h2c : ∀ r, r = c ∨ r = pairPartner c →
      (Φ *ᵥ complementBasis (σ0 2 (pairPartner c))) r = 0 := fun r hr => by
    have := hwc' 2 h2i r hr
    rwa [h2] at this
  have h2c' : ∀ r, r = c ∨ r = pairPartner c → (Φ *ᵥ complementBasis (σ0 2 c)) r = 0 :=
    fun r hr => by
      have := hwc 2 h2i r hr
      rwa [h2] at this
  obtain ⟨hx1, hx2⟩ := offCoordinate_of_complement_window A i0 k h0 h1 h2 h0i h1i h2i hki hk0
    hk1 Φ hΦ c (pairPartner c) hne hJc (fun i => σ0 i c) (σ0 2 (pairPartner c)) hp (hind c)
    hwc h2c
  obtain ⟨hy1, hy2⟩ := offCoordinate_of_complement_window A i0 k h0 h1 h2 h0i h1i h2i hki hk0
    hk1 Φ hΦ c (pairPartner c) hne hJc (fun i => σ0 i (pairPartner c)) (σ0 2 c) hp.symm
    (hind (pairPartner c)) hwc' h2c'
  exact ⟨σ0 k c, σ0 k (pairPartner c), hq, hx1, hx2, hy1, hy2⟩

/-- **A pair window at the row `4` of `(e, e, J - I, V, W)`** leaves two distinct vectors of `V`
that are neither coordinate vectors nor `J`. -/
theorem exists_offCoordinate_pair_of_pairWindow_four (V W : Fin 6 → Fin 6 → ZMod 2)
    (h : PairWindow (twoWindowFrame complementBasis V W) 4) :
    ∃ q q' : Fin 6, q ≠ q' ∧ (∀ t, V q ≠ Pi.single t 1) ∧ V q ≠ (fun _ => 1) ∧
      (∀ t, V q' ≠ Pi.single t 1) ∧ V q' ≠ (fun _ => 1) := by
  have := exists_offCoordinate_pair_of_pairWindow _ 4 3 (twoWindowFrame_zero _ _ _)
    (twoWindowFrame_one _ _ _) (twoWindowFrame_two _ _ _) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h
  rwa [twoWindowFrame_three] at this

/-- **A pair window at the row `3` of `(e, e, J - I, V, W)`** leaves two distinct vectors of `W`
that are neither coordinate vectors nor `J`. -/
theorem exists_offCoordinate_pair_of_pairWindow_three (V W : Fin 6 → Fin 6 → ZMod 2)
    (h : PairWindow (twoWindowFrame complementBasis V W) 3) :
    ∃ q q' : Fin 6, q ≠ q' ∧ (∀ t, W q ≠ Pi.single t 1) ∧ W q ≠ (fun _ => 1) ∧
      (∀ t, W q' ≠ Pi.single t 1) ∧ W q' ≠ (fun _ => 1) := by
  have := exists_offCoordinate_pair_of_pairWindow _ 3 4 (twoWindowFrame_zero _ _ _)
    (twoWindowFrame_one _ _ _) (twoWindowFrame_two _ _ _) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h
  rwa [twoWindowFrame_four] at this

/-- A family with at most one vector off the coordinate vectors and `J` has no two such vectors.
-/
theorem false_of_offCoordinate_pair (V : Fin 6 → Fin 6 → ZMod 2) (q0 : Fin 6)
    (hV : ∀ q, q ≠ q0 → (∃ t, V q = Pi.single t 1) ∨ V q = fun _ => 1) (q q' : Fin 6)
    (hqq : q ≠ q') (hq1 : ∀ t, V q ≠ Pi.single t 1) (hq2 : V q ≠ fun _ => 1)
    (hq1' : ∀ t, V q' ≠ Pi.single t 1) (hq2' : V q' ≠ fun _ => 1) : False := by
  by_cases e : q = q0
  · rcases hV q' (fun e' => hqq (e.trans e'.symm)) with ⟨t, ht⟩ | ht
    · exact hq1' t ht
    · exact hq2' ht
  · rcases hV q e with ⟨t, ht⟩ | ht
    · exact hq1 t ht
    · exact hq2 ht

/-- **No pair window at the row `4`** of `(e, e, J - I, V, W)` when all vectors of `V` but one are
coordinate vectors or `J`. -/
theorem not_pairWindow_four_of_offCoordinate_le_one (V W : Fin 6 → Fin 6 → ZMod 2) (q0 : Fin 6)
    (hV : ∀ q, q ≠ q0 → (∃ t, V q = Pi.single t 1) ∨ V q = fun _ => 1) :
    ¬ PairWindow (twoWindowFrame complementBasis V W) 4 := fun h => by
  obtain ⟨q, q', hqq, h1, h2, h1', h2'⟩ := exists_offCoordinate_pair_of_pairWindow_four V W h
  exact false_of_offCoordinate_pair V q0 hV q q' hqq h1 h2 h1' h2'

/-- **No pair window at the row `3`** of `(e, e, J - I, V, W)` when all vectors of `W` but one are
coordinate vectors or `J`. -/
theorem not_pairWindow_three_of_offCoordinate_le_one (V W : Fin 6 → Fin 6 → ZMod 2) (q0 : Fin 6)
    (hW : ∀ q, q ≠ q0 → (∃ t, W q = Pi.single t 1) ∨ W q = fun _ => 1) :
    ¬ PairWindow (twoWindowFrame complementBasis V W) 3 := fun h => by
  obtain ⟨q, q', hqq, h1, h2, h1', h2'⟩ := exists_offCoordinate_pair_of_pairWindow_three V W h
  exact false_of_offCoordinate_pair W q0 hW q q' hqq h1 h2 h1' h2'

/-- Off the vector `0`, `allOnesRow` is the coordinate basis. -/
theorem allOnesRow_offCoordinate_le_one :
    ∀ q, q ≠ 0 → (∃ t, allOnesRow q = Pi.single t 1) ∨ allOnesRow q = fun _ => 1 :=
  fun q hq => Or.inl ⟨q, allOnesRow_of_ne hq⟩

/-- Off the vector `0`, `transvectionRow` is the coordinate basis. -/
theorem transvectionRow_offCoordinate_le_one :
    ∀ q, q ≠ 0 → (∃ t, transvectionRow q = Pi.single t 1) ∨ transvectionRow q = fun _ => 1 := by
  intro q hq
  refine Or.inl ⟨q, funext fun s => ?_⟩
  simp [transvectionRow, Pi.single_apply, hq]

theorem not_pairWindow_allOnesRow_four (W : Fin 6 → Fin 6 → ZMod 2) :
    ¬ PairWindow (twoWindowFrame complementBasis allOnesRow W) 4 :=
  not_pairWindow_four_of_offCoordinate_le_one _ _ 0 allOnesRow_offCoordinate_le_one

theorem not_pairWindow_allOnesRow_three (V : Fin 6 → Fin 6 → ZMod 2) :
    ¬ PairWindow (twoWindowFrame complementBasis V allOnesRow) 3 :=
  not_pairWindow_three_of_offCoordinate_le_one _ _ 0 allOnesRow_offCoordinate_le_one

theorem not_pairWindow_transvectionRow_four (W : Fin 6 → Fin 6 → ZMod 2) :
    ¬ PairWindow (twoWindowFrame complementBasis transvectionRow W) 4 :=
  not_pairWindow_four_of_offCoordinate_le_one _ _ 0 transvectionRow_offCoordinate_le_one

theorem not_pairWindow_transvectionRow_three (V : Fin 6 → Fin 6 → ZMod 2) :
    ¬ PairWindow (twoWindowFrame complementBasis V transvectionRow) 3 :=
  not_pairWindow_three_of_offCoordinate_le_one _ _ 0 transvectionRow_offCoordinate_le_one

/-- **The frame `(e, e, J - I, allOnesRow, allOnesRow)` has no pair window at the rows `3` and
`4`**; its pair window lies at the row `2` (`pairWindow_allOnesFrame`). -/
theorem allOnesFrame_not_pairWindow_three_four :
    ¬ PairWindow (twoWindowFrame complementBasis allOnesRow allOnesRow) 3 ∧
      ¬ PairWindow (twoWindowFrame complementBasis allOnesRow allOnesRow) 4 :=
  ⟨not_pairWindow_allOnesRow_three _, not_pairWindow_allOnesRow_four _⟩

/-- The vector `e_0 + e_1` of `transvectionRow` is no vector of `allOnesRow` (decide site). -/
theorem transvectionRow_zero_ne_allOnesRow : ∀ k' : Fin 6, transvectionRow 0 ≠ allOnesRow k' := by
  decide

/-- **A member of the class with two different rows `3, 4` and no pair window at them.** The frame
`(e, e, J - I, transvectionRow, allOnesRow)` lies in the remainder of `R2' 5`, its
rows `3` and `4` are different as sets, and it has no pair window at the rows `3` and `4`. -/
theorem transvectionAllOnesFrame_remainder_not_pairWindow :
    RemainderSix (twoWindowFrame complementBasis transvectionRow allOnesRow) ∧
      (∃ k, ∀ k', transvectionRow k ≠ allOnesRow k') ∧
      ¬ PairWindow (twoWindowFrame complementBasis transvectionRow allOnesRow) 3 ∧
      ¬ PairWindow (twoWindowFrame complementBasis transvectionRow allOnesRow) 4 := by
  have hT : LinearIndependent (ZMod 2) transvectionRow := by
    have h := transvectionFrame_indep 4
    rwa [doubleComplementFrame_four] at h
  have hJ : LinearIndependent (ZMod 2) allOnesRow := by
    have h := chainRemainderSix_allOnesFrame.1.1 3
    rwa [twoWindowFrame_three] at h
  exact ⟨(remainderSix_twoWindowFrame_iff transvectionRow allOnesRow hT hJ
      ⟨0, transvectionRow_zero_not_single⟩ ⟨0, transvectionRow_zero_not_complement⟩).2
      ⟨0, allOnesRow_zero_not_single⟩, ⟨0, transvectionRow_zero_ne_allOnesRow⟩,
    not_pairWindow_allOnesRow_three _, not_pairWindow_transvectionRow_four _⟩

end RotaBinary
