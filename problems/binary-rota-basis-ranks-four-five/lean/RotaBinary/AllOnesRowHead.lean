import RotaBinary.PivotClassBasis

/-!
# A head at every coordinate when the all-ones vector is a row

For an invertible `v` over `𝔽₂` and two rows `i ≠ j`, the expansion of `1 = det (v v⁻¹)` along
the rows `j, i` of `v` and the columns `j, i` of `B = v⁻¹` is a sum over ordered pairs `(s, t)`
of `(v j s v i t + v j t v i s) D(s, t)` with `D(s, t) = B s j B t i + B s i B t j`; the swap
`(s, t) ↦ (t, s)` pairs equal terms, so some pair has both factors one. For such a pair the other
rows are independent off `s, t` (`exists_pair_two_row_laplace`).

When `j` is the all-ones row and `i` is a row with the most zeros, the pair has `v i s = 0` and
`v i t = 1`, the other three rows form an invertible block on the complement of `s, t`, and a
`3 × 3` Laplace expansion of this block gives a row with value one on a zero `z` of `i` and an
invertible `2 × 2` minor of the other two rows. The heads at `0` of `isVHead_of_free` and
`isUHead_of_seed` are read from these data, class by class in the values on `z` and the two
remaining coordinates (`hasVOrUHead_zero_of_allOnes_row`).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- **Two-row Laplace over the field with two elements.** -/
theorem exists_pair_two_row_laplace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι (ZMod 2)} (hv : v.det ≠ 0) {i j : ι} (hij : i ≠ j) :
    ∃ s t, v j s * v i t + v j t * v i s = 1 ∧
      ∀ c : ι → ZMod 2, c i = 0 → c j = 0 → (∀ k, k ≠ s → k ≠ t → (c ᵥ* v) k = 0) →
        c = 0 := by
  have hu : IsUnit v.det := isUnit_iff_ne_zero.mpr hv
  have hvB : v * v⁻¹ = 1 := mul_nonsing_inv v hu
  set B := v⁻¹ with hB
  have hDs : ∀ s, B s j * B s i + B s i * B s j = 0 := fun s => by
    rw [mul_comm (B s i) (B s j)]
    exact CharTwo.add_self_eq_zero _
  have hD : ∃ s t, v j s * v i t + v j t * v i s = 1 ∧ B s j * B t i + B s i * B t j = 1 := by
    by_contra hne'
    have hne : ∀ s t, v j s * v i t + v j t * v i s = 1 → B s j * B t i + B s i * B t j ≠ 1 :=
      fun s t h h' => hne' ⟨s, t, h, h'⟩
    have hsum : ∑ q : ι × ι, v j q.1 * v i q.2 * (B q.1 j * B q.2 i + B q.1 i * B q.2 j) = 1 := by
      rw [Fintype.sum_prod_type' (fun s t => v j s * v i t * (B s j * B t i + B s i * B t j))]
      have e : ∀ a b, (v * B) a b = ∑ k, v a k * B k b := fun a b => mul_apply
      have h1 : (v * B) j j * (v * B) i i + (v * B) j i * (v * B) i j = 1 := by
        rw [hvB, one_apply_eq, one_apply_eq, one_apply_ne hij.symm, one_apply_ne hij]
        ring
      rw [e, e, e, e, Fintype.sum_mul_sum, Fintype.sum_mul_sum, ← Finset.sum_add_distrib] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    have hzero : ∑ q : ι × ι, v j q.1 * v i q.2 * (B q.1 j * B q.2 i + B q.1 i * B q.2 j) = 0 := by
      refine Finset.sum_ninvolution Prod.swap (fun q => ?_) (fun q hq => ?_)
        (fun q => Finset.mem_univ _) (fun q => Prod.swap_swap q)
      · obtain ⟨s, t⟩ := q
        have e : v j s * v i t * (B s j * B t i + B s i * B t j) +
            v j t * v i s * (B t j * B s i + B t i * B s j) =
            (v j s * v i t + v j t * v i s) * (B s j * B t i + B s i * B t j) := by ring
        simp only [Prod.fst_swap, Prod.snd_swap]
        rw [e]
        rcases eq_zero_or_eq_one_zmod_two (v j s * v i t + v j t * v i s) with h | h
        · rw [h, zero_mul]
        · rw [h, one_mul]
          rcases eq_zero_or_eq_one_zmod_two (B s j * B t i + B s i * B t j) with h' | h'
          · exact h'
          · exact absurd h' (hne s t h)
      · obtain ⟨s, t⟩ := q
        intro heq
        apply hq
        have hts : t = s := (Prod.ext_iff.mp heq).1
        subst hts
        simp only
        rw [hDs, mul_zero]
    rw [hzero] at hsum
    exact zero_ne_one hsum
  obtain ⟨s, t, hcoef, hst1⟩ := hD
  have hst : s ≠ t := by
    rintro rfl
    rw [hDs] at hst1
    exact zero_ne_one hst1
  refine ⟨s, t, hcoef, fun c hci hcj hc => ?_⟩
  have hcy : c = (c ᵥ* v) ᵥ* B := by rw [vecMul_vecMul, hvB, vecMul_one]
  have hcol : ∀ l, c l = (c ᵥ* v) s * B s l + (c ᵥ* v) t * B t l := by
    intro l
    conv_lhs => rw [hcy]
    exact Fintype.sum_eq_add s t hst fun k hk => by rw [hc k hk.1 hk.2, zero_mul]
  have e1 := hcol j
  have e2 := hcol i
  rw [hcj] at e1
  rw [hci] at e2
  obtain ⟨ys, yt⟩ := eq_zero_of_minor (a := B s j) (b := B s i) (c := B t j) (d := B t i)
    (x := (c ᵥ* v) s) (y := (c ᵥ* v) t) hst1 (by linear_combination -e1)
    (by linear_combination -e2)
  have hy : c ᵥ* v = 0 := by
    funext k
    by_cases hks : k = s
    · rw [hks, ys, Pi.zero_apply]
    · by_cases hkt : k = t
      · rw [hkt, yt, Pi.zero_apply]
      · exact hc k hks hkt
  rw [hcy, hy, zero_vecMul]

/-- A bijection of the coordinates given by an injective list. -/
noncomputable def permOfInjective (f : Fin 5 → Fin 5) (hf : Function.Injective f) :
    Equiv.Perm (Fin 5) :=
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)

theorem permOfInjective_apply (f : Fin 5 → Fin 5) (hf : Function.Injective f) (k : Fin 5) :
    permOfInjective f hf k = f k :=
  rfl

/-- A rearrangement of an injective list of five coordinates is injective. -/
theorem injective_vec_comp {a0 a1 a2 a3 a4 : Fin 5}
    (h : Function.Injective ![a0, a1, a2, a3, a4]) (i0 i1 i2 i3 i4 : Fin 5)
    (hi : Function.Injective ![i0, i1, i2, i3, i4]) :
    Function.Injective ![![a0, a1, a2, a3, a4] i0, ![a0, a1, a2, a3, a4] i1,
      ![a0, a1, a2, a3, a4] i2, ![a0, a1, a2, a3, a4] i3, ![a0, a1, a2, a3, a4] i4] := by
  have e : ![![a0, a1, a2, a3, a4] i0, ![a0, a1, a2, a3, a4] i1,
      ![a0, a1, a2, a3, a4] i2, ![a0, a1, a2, a3, a4] i3, ![a0, a1, a2, a3, a4] i4] =
      ![a0, a1, a2, a3, a4] ∘ ![i0, i1, i2, i3, i4] := by
    funext k
    fin_cases k <;> rfl
  rw [e]
  exact h.comp hi

/-- Every coordinate is one of five distinct coordinates. -/
theorem forall_of_injective_five {a0 a1 a2 a3 a4 : Fin 5}
    (h : Function.Injective ![a0, a1, a2, a3, a4]) {P : Fin 5 → Prop} (h0 : P a0) (h1 : P a1)
    (h2 : P a2) (h3 : P a3) (h4 : P a4) : ∀ k, P k := by
  intro k
  obtain ⟨m, rfl⟩ := (Finite.injective_iff_surjective.mp h) k
  fin_cases m
  exacts [h0, h1, h2, h3, h4]

/-- **A V-head at `0` through an all-ones row.** The order of the first two coordinates is
chosen so that the second is not `0`. -/
theorem hasVOrUHead_of_allOnes_free {v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {o0 o1 o2 o3 o4 r0 r1 r2 r3 r4 : Fin 5}
    (ho : Function.Injective ![o0, o1, o2, o3, o4])
    (hr : Function.Injective ![r0, r1, r2, r3, r4])
    (hJ : ∀ k, v r1 k = 1) (h2 : o2 ≠ 0) (hw2 : v r0 o2 = 0) (hw : v r0 o0 + v r0 o1 = 1)
    (hc2 : v r2 o2 = 1) (hc3 : v r2 o3 = 0)
    (hm : v r3 o3 * v r4 o4 + v r3 o4 * v r4 o3 = 1) : HasVOrUHead 0 v := by
  by_cases h1 : o1 = 0
  · have ho' := injective_vec_comp ho 1 0 2 3 4 (by decide)
    have h01 : o0 ≠ o1 := fun h => absurd (@ho 0 1 h) (by decide)
    have h0 : o0 ≠ 0 := by
      rw [← h1]
      exact h01
    exact Or.inl ⟨permOfInjective _ ho', r0, r1, r2,
      isVHead_of_free (ρ := permOfInjective _ hr) h0 h2 hw2 ((add_comm _ _).trans hw)
        ((hJ _).trans (hJ _).symm) (Or.inl (hJ _)) hc2 hc3 hm⟩
  · exact Or.inl ⟨permOfInjective _ ho, r0, r1, r2,
      isVHead_of_free (ρ := permOfInjective _ hr) h1 h2 hw2 hw ((hJ _).trans (hJ _).symm)
        (Or.inl (hJ _)) hc2 hc3 hm⟩

/-- **A U-head at `0` through an all-ones row.** -/
theorem hasVOrUHead_of_allOnes_seed {v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {o1 o2 o3 o4 r0 r1 r2 r3 r4 : Fin 5}
    (ho : Function.Injective ![0, o1, o2, o3, o4])
    (hr : Function.Injective ![r0, r1, r2, r3, r4])
    (hJ : ∀ k, v r1 k = 1) (hw2 : v r0 o2 = 0) (hw : v r0 0 + v r0 o1 = 1)
    (hX : ∀ x2 x3 x4 : ZMod 2,
      v r2 o3 * x2 + v r3 o3 * x3 + v r4 o3 * x4 = 0 →
      v r2 o4 * x2 + v r3 o4 * x3 + v r4 o4 * x4 = 0 →
      v r2 0 * x2 + v r3 0 * x3 + v r4 0 * x4 = 0 → x2 = 0 ∧ x3 = 0 ∧ x4 = 0) :
    HasVOrUHead 0 v :=
  Or.inr ⟨permOfInjective _ ho, r0, r1, isUHead_of_seed (ρ := permOfInjective _ hr) rfl hw2 hw
    ((hJ _).trans (hJ _).symm) (Or.inl (hJ _)) hX⟩

/-- Two equal rows give determinant zero. -/
theorem det_eq_zero_of_two_rows {v : Matrix (Fin 5) (Fin 5) (ZMod 2)} {r1 r2 : Fin 5}
    (h12 : r1 ≠ r2) (h : ∀ k, v r1 k = v r2 k) : v.det = 0 :=
  det_zero_of_row_eq h12 (funext h)

/-- Four rows with zero sum give determinant zero. -/
theorem det_eq_zero_of_four_rows {v : Matrix (Fin 5) (Fin 5) (ZMod 2)} {r1 r2 r3 r4 : Fin 5}
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h14 : r1 ≠ r4)
    (h : ∀ k, v r1 k + v r2 k + v r3 k + v r4 k = 0) : v.det = 0 := by
  refine exists_vecMul_eq_zero_iff.mp
    ⟨Pi.single r1 1 + Pi.single r2 1 + Pi.single r3 1 + Pi.single r4 1, fun hc => ?_, ?_⟩
  · have e := congrFun hc r1
    simp [h12.symm, h13.symm, h14.symm] at e
  · funext k
    simp only [add_vecMul, single_one_vecMul, Pi.add_apply, Pi.zero_apply]
    exact h k

/-- Five rows with zero sum give determinant zero. -/
theorem det_eq_zero_of_five_rows {v : Matrix (Fin 5) (Fin 5) (ZMod 2)} {r1 r2 r3 r4 r5 : Fin 5}
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h14 : r1 ≠ r4) (h15 : r1 ≠ r5)
    (h : ∀ k, v r1 k + v r2 k + v r3 k + v r4 k + v r5 k = 0) : v.det = 0 := by
  refine exists_vecMul_eq_zero_iff.mp
    ⟨Pi.single r1 1 + Pi.single r2 1 + Pi.single r3 1 + Pi.single r4 1 + Pi.single r5 1,
      fun hc => ?_, ?_⟩
  · have e := congrFun hc r1
    simp [h12.symm, h13.symm, h14.symm, h15.symm] at e
  · funext k
    simp only [add_vecMul, single_one_vecMul, Pi.add_apply, Pi.zero_apply]
    exact h k

/-- Two distinct values in the field with two elements sum to one. -/
theorem add_eq_one_of_ne {x y : ZMod 2} (h : x ≠ y) : x + y = 1 := by
  revert x y
  decide

/-- Five pairwise distinct coordinates form an injective list. -/
theorem injective_five_of_ne {a0 a1 a2 a3 a4 : Fin 5} (h01 : a0 ≠ a1) (h02 : a0 ≠ a2)
    (h03 : a0 ≠ a3) (h04 : a0 ≠ a4) (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4) :
    Function.Injective ![a0, a1, a2, a3, a4] := by
  intro m n hmn
  fin_cases m <;> fin_cases n <;> simp_all

/-- Two distinct coordinates extend to an injective list of five. -/
theorem exists_injective_of_two {p q : Fin 5} (h : p ≠ q) :
    ∃ a b c : Fin 5, Function.Injective ![p, q, a, b, c] := by
  have hcard : (Finset.univ \ {p, q} : Finset (Fin 5)).card = 3 := by
    have e := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({p, q} : Finset (Fin 5)))
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair h] at e
    omega
  obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := Finset.card_eq_three.mp hcard
  have hm : ∀ x, x ∈ ({a, b, c} : Finset (Fin 5)) → x ≠ p ∧ x ≠ q := by
    intro x hx
    rw [← hS] at hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hx
    exact hx
  obtain ⟨hap, haq⟩ := hm a (by simp)
  obtain ⟨hbp, hbq⟩ := hm b (by simp)
  obtain ⟨hcp, hcq⟩ := hm c (by simp)
  exact ⟨a, b, c, injective_five_of_ne h (Ne.symm hap) (Ne.symm hbp) (Ne.symm hcp) (Ne.symm haq)
    (Ne.symm hbq) (Ne.symm hcq) hab hac hbc⟩

/-- Three distinct coordinates extend to an injective list of five. -/
theorem exists_injective_of_three {p q r : Fin 5} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ d e : Fin 5, Function.Injective ![p, q, r, d, e] := by
  have h3 : ({p, q, r} : Finset (Fin 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr]
  have hcard : (Finset.univ \ {p, q, r} : Finset (Fin 5)).card = 2 := by
    have e := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({p, q, r} : Finset (Fin 5)))
    rw [Finset.card_univ, Fintype.card_fin, h3] at e
    omega
  obtain ⟨d, e, hde, hS⟩ := Finset.card_eq_two.mp hcard
  have hm : ∀ x, x ∈ ({d, e} : Finset (Fin 5)) → x ≠ p ∧ x ≠ q ∧ x ≠ r := by
    intro x hx
    rw [← hS] at hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hx
    exact hx
  obtain ⟨hdp, hdq, hdr⟩ := hm d (by simp)
  obtain ⟨hep, heq, her⟩ := hm e (by simp)
  exact ⟨d, e, injective_five_of_ne hpq hpr (Ne.symm hdp) (Ne.symm hep) hqr (Ne.symm hdq)
    (Ne.symm heq) (Ne.symm hdr) (Ne.symm her) hde⟩

/-- The rows `a, b, c` of `v` have zero kernel on the coordinates `k1, k2, k3`. -/
def Ker3 (v : Matrix (Fin 5) (Fin 5) (ZMod 2)) (a b c k1 k2 k3 : Fin 5) : Prop :=
  ∀ x1 x2 x3 : ZMod 2, v a k1 * x1 + v b k1 * x2 + v c k1 * x3 = 0 →
    v a k2 * x1 + v b k2 * x2 + v c k2 * x3 = 0 →
    v a k3 * x1 + v b k3 * x2 + v c k3 * x3 = 0 → x1 = 0 ∧ x2 = 0 ∧ x3 = 0

theorem Ker3.swap_rows_left {v : Matrix (Fin 5) (Fin 5) (ZMod 2)} {a b c k1 k2 k3 : Fin 5}
    (h : Ker3 v a b c k1 k2 k3) : Ker3 v b a c k1 k2 k3 := by
  intro x1 x2 x3 e1 e2 e3
  obtain ⟨y1, y2, y3⟩ := h x2 x1 x3 (by linear_combination e1) (by linear_combination e2)
    (by linear_combination e3)
  exact ⟨y2, y1, y3⟩

theorem Ker3.swap_rows_right {v : Matrix (Fin 5) (Fin 5) (ZMod 2)} {a b c k1 k2 k3 : Fin 5}
    (h : Ker3 v a b c k1 k2 k3) : Ker3 v a c b k1 k2 k3 := by
  intro x1 x2 x3 e1 e2 e3
  obtain ⟨y1, y2, y3⟩ := h x1 x3 x2 (by linear_combination e1) (by linear_combination e2)
    (by linear_combination e3)
  exact ⟨y1, y3, y2⟩

theorem Ker3.swap_cols_right {v : Matrix (Fin 5) (Fin 5) (ZMod 2)} {a b c k1 k2 k3 : Fin 5}
    (h : Ker3 v a b c k1 k2 k3) : Ker3 v a b c k1 k3 k2 :=
  fun x1 x2 x3 e1 e2 e3 => h x1 x2 x3 e1 e3 e2

theorem Ker3.rotate_cols {v : Matrix (Fin 5) (Fin 5) (ZMod 2)} {a b c k1 k2 k3 : Fin 5}
    (h : Ker3 v a b c k1 k2 k3) : Ker3 v a b c k2 k3 k1 :=
  fun x1 x2 x3 e1 e2 e3 => h x1 x2 x3 e3 e1 e2

/-- **The Laplace expansion of a `3 × 3` block along its first coordinate.** -/
theorem laplace_of_ker3 {v : Matrix (Fin 5) (Fin 5) (ZMod 2)} {a b c k1 k2 k3 : Fin 5}
    (h : Ker3 v a b c k1 k2 k3) :
    v a k1 * (v b k2 * v c k3 + v b k3 * v c k2) + v b k1 * (v a k2 * v c k3 + v a k3 * v c k2) +
      v c k1 * (v a k2 * v b k3 + v a k3 * v b k2) = 1 := by
  let N : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    !![v a k1, v a k2, v a k3; v b k1, v b k2, v b k3; v c k1, v c k2, v c k3]
  have hdet : N.det ≠ 0 := by
    intro hd
    obtain ⟨y, hy0, hy⟩ := exists_vecMul_eq_zero_iff.mpr hd
    have e0 : y 0 * v a k1 + y 1 * v b k1 + y 2 * v c k1 = 0 := by
      simpa [N, vecMul, dotProduct, Fin.sum_univ_three] using congrFun hy 0
    have e1 : y 0 * v a k2 + y 1 * v b k2 + y 2 * v c k2 = 0 := by
      simpa [N, vecMul, dotProduct, Fin.sum_univ_three] using congrFun hy 1
    have e2 : y 0 * v a k3 + y 1 * v b k3 + y 2 * v c k3 = 0 := by
      simpa [N, vecMul, dotProduct, Fin.sum_univ_three] using congrFun hy 2
    obtain ⟨y1, y2, y3⟩ := h (y 0) (y 1) (y 2) (by linear_combination e0) (by linear_combination e1)
      (by linear_combination e2)
    exact hy0 (funext fun k => by fin_cases k <;> assumption)
  have hP : N.det = v a k1 * (v b k2 * v c k3 + v b k3 * v c k2) +
      v b k1 * (v a k2 * v c k3 + v a k3 * v c k2) +
      v c k1 * (v a k2 * v b k3 + v a k3 * v b k2) := by
    rw [det_fin_three]
    simp only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
    simp [N]
    ring
  rw [hP] at hdet
  rcases eq_zero_or_eq_one_zmod_two (v a k1 * (v b k2 * v c k3 + v b k3 * v c k2) +
      v b k1 * (v a k2 * v c k3 + v a k3 * v c k2) +
      v c k1 * (v a k2 * v b k3 + v a k3 * v b k2)) with h0 | h0
  · exact absurd h0 hdet
  · exact h0

/-- **A qualifying row.** One of the three rows has value one at `k1` and the minor of the
other two on `k2, k3` equal to one. -/
theorem qualifier_of_ker3 {v : Matrix (Fin 5) (Fin 5) (ZMod 2)} {a b c k1 k2 k3 : Fin 5}
    (h : Ker3 v a b c k1 k2 k3) :
    (v a k1 = 1 ∧ v b k2 * v c k3 + v b k3 * v c k2 = 1) ∨
      (v b k1 = 1 ∧ v a k2 * v c k3 + v a k3 * v c k2 = 1) ∨
      (v c k1 = 1 ∧ v a k2 * v b k3 + v a k3 * v b k2 = 1) := by
  have hP := laplace_of_ker3 h
  by_cases ha : v a k1 * (v b k2 * v c k3 + v b k3 * v c k2) = 0
  · by_cases hb : v b k1 * (v a k2 * v c k3 + v a k3 * v c k2) = 0
    · refine Or.inr (Or.inr (mul_ne_zero_zmod_two fun hc => ?_))
      rw [ha, hb, hc] at hP
      exact absurd hP (by decide)
    · exact Or.inr (Or.inl (mul_ne_zero_zmod_two hb))
  · exact Or.inl (mul_ne_zero_zmod_two ha)

/-- The data of the law: a row `j` of ones, a row `i` with zeros at `s, z` and a one at
`t`, the coordinate `0` outside the zeros of `i` other than `s`, and `i` with the most
zeros in the form used below. -/
structure AllOnesFrame (v : Matrix (Fin 5) (Fin 5) (ZMod 2)) (j i s t z : Fin 5) : Prop where
  det : v.det ≠ 0
  one : ∀ k, v j k = 1
  xs : v i s = 0
  xt : v i t = 1
  xz : v i z = 0
  z0 : z ≠ 0
  s0 : s = 0 ∨ v i 0 = 1
  ext : ∀ r k1 k2 k3 : Fin 5, k1 ≠ k2 → k1 ≠ k3 → k2 ≠ k3 → v r k1 = 0 → v r k2 = 0 →
    v r k3 = 0 → ∃ k, k ≠ s ∧ k ≠ z ∧ v i k = 0

theorem AllOnesFrame.ne_zero {v : Matrix (Fin 5) (Fin 5) (ZMod 2)} {j i s t z k : Fin 5}
    (F : AllOnesFrame v j i s t z) (hks : k ≠ s) (hk : v i k = 0) : k ≠ 0 := by
  rintro rfl
  rcases F.s0 with h | h
  · exact hks h.symm
  · rw [hk] at h
    exact zero_ne_one h

/-- When the zeros of `i` are exactly `s, z`, no row has three zeros. -/
theorem AllOnesFrame.no_three_zeros {v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {j i s t z d e : Fin 5} (F : AllOnesFrame v j i s t z)
    (hc : Function.Injective ![s, t, z, d, e]) (hxd : v i d = 1) (hxe : v i e = 1)
    {r k1 k2 k3 : Fin 5} (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3) (h1 : v r k1 = 0)
    (h2 : v r k2 = 0) (h3 : v r k3 = 0) : False := by
  obtain ⟨k, hks, hkz, hk⟩ := F.ext r k1 k2 k3 h12 h13 h23 h1 h2 h3
  revert hks hkz hk
  refine forall_of_injective_five hc (P := fun k => k ≠ s → k ≠ z → v i k = 0 → False)
    (fun h _ _ => h rfl) (fun _ _ h => ?_) (fun _ h _ => h rfl) (fun _ _ h => ?_)
    (fun _ _ h => ?_) k
  · rw [F.xt] at h
    exact one_ne_zero h
  · rw [hxd] at h
    exact one_ne_zero h
  · rw [hxe] at h
    exact one_ne_zero h

/-- **A row of ones on `z, d, e` with a unit pair.** The row `a` is `111` on `z, d, e`,
the rows `b, c` are `·10`
and `·01` there. -/
theorem hasVOrUHead_of_kOne {v : Matrix (Fin 5) (Fin 5) (ZMod 2)} {j i s t z d e a b c : Fin 5}
    (F : AllOnesFrame v j i s t z) (hr : Function.Injective ![j, i, a, b, c])
    (hc : Function.Injective ![s, t, z, d, e])
    (ha2 : v a z = 1) (ha3 : v a d = 1) (ha4 : v a e = 1) (hb3 : v b d = 1) (hb4 : v b e = 0)
    (hc3 : v c d = 0) (hc4 : v c e = 1) : HasVOrUHead 0 v := by
  have hJ := F.one
  have hxs := F.xs
  have hxt := F.xt
  have hxz := F.xz
  have hds : d ≠ s := hc.ne (by decide : (3 : Fin 5) ≠ 0)
  have hes : e ≠ s := hc.ne (by decide : (4 : Fin 5) ≠ 0)
  rcases eq_zero_or_eq_one_zmod_two (v b z) with hb2 | hb2
  swap
  · exact hasVOrUHead_of_allOnes_free (o0 := s) (o1 := t) (o2 := z) (o3 := e) (o4 := d)
      (r0 := i) (r1 := j) (r2 := b) (r3 := a) (r4 := c)
      (injective_vec_comp hc 0 1 2 4 3 (by decide)) (injective_vec_comp hr 1 0 3 2 4 (by decide))
      hJ F.z0 hxz (by simp only [hxs, hxt]; decide) hb2 hb4
      (by simp only [ha4, hc3, ha3, hc4]; decide)
  rcases eq_zero_or_eq_one_zmod_two (v c z) with hc2 | hc2
  swap
  · exact hasVOrUHead_of_allOnes_free (o0 := s) (o1 := t) (o2 := z) (o3 := d) (o4 := e)
      (r0 := i) (r1 := j) (r2 := c) (r3 := a) (r4 := b)
      hc (injective_vec_comp hr 1 0 4 2 3 (by decide))
      hJ F.z0 hxz (by simp only [hxs, hxt]; decide) hc2 hc3
      (by simp only [ha3, hb4, ha4, hb3]; decide)
  rcases eq_zero_or_eq_one_zmod_two (v i d) with hxd | hxd
  · exact hasVOrUHead_of_allOnes_free (o0 := s) (o1 := t) (o2 := d) (o3 := z) (o4 := e)
      (r0 := i) (r1 := j) (r2 := b) (r3 := a) (r4 := c)
      (injective_vec_comp hc 0 1 3 2 4 (by decide)) (injective_vec_comp hr 1 0 3 2 4 (by decide))
      hJ (F.ne_zero hds hxd) hxd (by simp only [hxs, hxt]; decide) hb3 hb2
      (by simp only [ha2, hc4, ha4, hc2]; decide)
  rcases eq_zero_or_eq_one_zmod_two (v i e) with hxe | hxe
  · exact hasVOrUHead_of_allOnes_free (o0 := s) (o1 := t) (o2 := e) (o3 := z) (o4 := d)
      (r0 := i) (r1 := j) (r2 := c) (r3 := a) (r4 := b)
      (injective_vec_comp hc 0 1 4 2 3 (by decide)) (injective_vec_comp hr 1 0 4 2 3 (by decide))
      hJ (F.ne_zero hes hxe) hxe (by simp only [hxs, hxt]; decide) hc4 hc2
      (by simp only [ha2, hb3, ha3, hb2]; decide)
  have hσc : v c s = 1 := by
    rcases eq_zero_or_eq_one_zmod_two (v c s) with h | h
    · exact (F.no_three_zeros hc hxd hxe (hc.ne (by decide : (0 : Fin 5) ≠ 2))
        (hc.ne (by decide : (0 : Fin 5) ≠ 3)) (hc.ne (by decide : (2 : Fin 5) ≠ 3)) h hc2 hc3).elim
    · exact h
  rcases eq_zero_or_eq_one_zmod_two (v a s) with hσa | hσa
  · exact hasVOrUHead_of_allOnes_free (o0 := e) (o1 := d) (o2 := z) (o3 := s) (o4 := t)
      (r0 := b) (r1 := j) (r2 := a) (r3 := i) (r4 := c)
      (injective_vec_comp hc 4 3 2 0 1 (by decide)) (injective_vec_comp hr 3 0 2 1 4 (by decide))
      hJ F.z0 hb2 (by simp only [hb4, hb3]; decide) ha2 hσa
      (by simp only [hxs, hxt, hσc, zero_mul, zero_add]; decide)
  exfalso
  apply F.det
  have hσb : v b s = 1 := by
    rcases eq_zero_or_eq_one_zmod_two (v b s) with h | h
    · exact (F.no_three_zeros hc hxd hxe (hc.ne (by decide : (0 : Fin 5) ≠ 2))
        (hc.ne (by decide : (0 : Fin 5) ≠ 4)) (hc.ne (by decide : (2 : Fin 5) ≠ 4)) h hb2 hb4).elim
    · exact h
  have hτb : v b t = 1 := by
    rcases eq_zero_or_eq_one_zmod_two (v b t) with h | h
    · exact (F.no_three_zeros hc hxd hxe (hc.ne (by decide : (1 : Fin 5) ≠ 2))
        (hc.ne (by decide : (1 : Fin 5) ≠ 4)) (hc.ne (by decide : (2 : Fin 5) ≠ 4)) h hb2 hb4).elim
    · exact h
  have hτc : v c t = 1 := by
    rcases eq_zero_or_eq_one_zmod_two (v c t) with h | h
    · exact (F.no_three_zeros hc hxd hxe (hc.ne (by decide : (1 : Fin 5) ≠ 2))
        (hc.ne (by decide : (1 : Fin 5) ≠ 3)) (hc.ne (by decide : (2 : Fin 5) ≠ 3)) h hc2 hc3).elim
    · exact h
  rcases eq_zero_or_eq_one_zmod_two (v a t) with hτa | hτa
  · exact det_eq_zero_of_five_rows (r1 := j) (r2 := a) (r3 := i) (r4 := b) (r5 := c)
      (hr.ne (by decide : (0 : Fin 5) ≠ 2)) (hr.ne (by decide : (0 : Fin 5) ≠ 1))
      (hr.ne (by decide : (0 : Fin 5) ≠ 3)) (hr.ne (by decide : (0 : Fin 5) ≠ 4))
      (forall_of_injective_five hc (by simp only [hJ, hσa, hxs, hσb, hσc]; decide)
        (by simp only [hJ, hτa, hxt, hτb, hτc]; decide)
        (by simp only [hJ, ha2, hxz, hb2, hc2]; decide)
        (by simp only [hJ, ha3, hxd, hb3, hc3]; decide)
        (by simp only [hJ, ha4, hxe, hb4, hc4]; decide))
  · exact det_eq_zero_of_two_rows (r1 := j) (r2 := a) (hr.ne (by decide : (0 : Fin 5) ≠ 2))
      (forall_of_injective_five hc (by simp only [hJ, hσa]) (by simp only [hJ, hτa])
        (by simp only [hJ, ha2]) (by simp only [hJ, ha3]) (by simp only [hJ, ha4]))

/-- **A row of ones on `z, d, e` with rows `·11` and `·10`, when `i` is `011` there.** -/
theorem hasVOrUHead_of_kTwo_ra {v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {j i s t z d e a b c : Fin 5}
    (F : AllOnesFrame v j i s t z) (hr : Function.Injective ![j, i, a, b, c])
    (hc : Function.Injective ![s, t, z, d, e])
    (ha2 : v a z = 1) (ha3 : v a d = 1) (ha4 : v a e = 1) (hb2 : v b z = 0) (hb3 : v b d = 1)
    (hb4 : v b e = 1) (hc3 : v c d = 1) (hc4 : v c e = 0) (hxd : v i d = 1) (hxe : v i e = 1) :
    HasVOrUHead 0 v := by
  have hJ := F.one
  have hxs := F.xs
  have hxt := F.xt
  have hxz := F.xz
  have hja : j ≠ a := hr.ne (by decide : (0 : Fin 5) ≠ 2)
  have hji : j ≠ i := hr.ne (by decide : (0 : Fin 5) ≠ 1)
  have hjb : j ≠ b := hr.ne (by decide : (0 : Fin 5) ≠ 3)
  have hib : i ≠ b := hr.ne (by decide : (1 : Fin 5) ≠ 3)
  rcases eq_zero_or_eq_one_zmod_two (v c z) with hα | hα
  · have hσc : v c s = 1 := by
      rcases eq_zero_or_eq_one_zmod_two (v c s) with h | h
      · exact (F.no_three_zeros hc hxd hxe (hc.ne (by decide : (0 : Fin 5) ≠ 2))
          (hc.ne (by decide : (0 : Fin 5) ≠ 4)) (hc.ne (by decide : (2 : Fin 5) ≠ 4)) h hα hc4).elim
      · exact h
    have hτc : v c t = 1 := by
      rcases eq_zero_or_eq_one_zmod_two (v c t) with h | h
      · exact (F.no_three_zeros hc hxd hxe (hc.ne (by decide : (1 : Fin 5) ≠ 2))
          (hc.ne (by decide : (1 : Fin 5) ≠ 4)) (hc.ne (by decide : (2 : Fin 5) ≠ 4)) h hα hc4).elim
      · exact h
    rcases eq_zero_or_eq_one_zmod_two (v a t) with hτa | hτa
    · exact hasVOrUHead_of_allOnes_free (o0 := s) (o1 := d) (o2 := z) (o3 := t) (o4 := e)
        (r0 := i) (r1 := j) (r2 := a) (r3 := b) (r4 := c)
        (injective_vec_comp hc 0 3 2 1 4 (by decide)) (injective_vec_comp hr 1 0 2 3 4 (by decide))
        hJ F.z0 hxz (by simp only [hxs, hxd]; decide) ha2 hτa
        (by simp only [hc4, hb4, hτc, mul_zero, zero_add]; decide)
    rcases eq_zero_or_eq_one_zmod_two (v a s) with hσa | hσa
    swap
    · exact (F.det (det_eq_zero_of_two_rows hja
        (forall_of_injective_five hc (by simp only [hJ, hσa]) (by simp only [hJ, hτa])
          (by simp only [hJ, ha2]) (by simp only [hJ, ha3]) (by simp only [hJ, ha4])))).elim
    rcases eq_zero_or_eq_one_zmod_two (v b t) with hτb | hτb
    swap
    · exfalso
      apply F.det
      rcases eq_zero_or_eq_one_zmod_two (v b s) with hσb | hσb
      · exact det_eq_zero_of_two_rows hib
          (forall_of_injective_five hc (by simp only [hxs, hσb]) (by simp only [hxt, hτb])
            (by simp only [hxz, hb2]) (by simp only [hxd, hb3]) (by simp only [hxe, hb4]))
      · exact det_eq_zero_of_four_rows (r1 := j) (r2 := a) (r3 := i) (r4 := b) hja hji hjb
          (forall_of_injective_five hc (by simp only [hJ, hσa, hxs, hσb]; decide)
            (by simp only [hJ, hτa, hxt, hτb]; decide)
            (by simp only [hJ, ha2, hxz, hb2]; decide)
            (by simp only [hJ, ha3, hxd, hb3]; decide)
            (by simp only [hJ, ha4, hxe, hb4]; decide))
    have hσb : v b s = 1 := by
      rcases eq_zero_or_eq_one_zmod_two (v b s) with h | h
      · exact (F.no_three_zeros hc hxd hxe (hc.ne (by decide : (0 : Fin 5) ≠ 1))
          (hc.ne (by decide : (0 : Fin 5) ≠ 2)) (hc.ne (by decide : (1 : Fin 5) ≠ 2)) h hτb
          hb2).elim
      · exact h
    by_cases hs : s = 0
    · subst hs
      refine hasVOrUHead_of_allOnes_seed (o1 := t) (o2 := z) (o3 := d) (o4 := e)
        (r0 := i) (r1 := j) (r2 := a) (r3 := b) (r4 := c)
        hc (injective_vec_comp hr 1 0 2 3 4 (by decide))
        hJ hxz (by simp only [hxs, hxt]; decide) fun x2 x3 x4 e1 e2 e3 => ?_
      simp only [ha3, hb3, hc3, one_mul] at e1
      simp only [ha4, hb4, hc4, one_mul, zero_mul, add_zero] at e2
      simp only [hσa, hσb, hσc, zero_mul, one_mul, zero_add] at e3
      exact ⟨by linear_combination e1 - e3, by linear_combination e3 - e1 + e2,
        by linear_combination e1 - e2⟩
    · exact hasVOrUHead_of_allOnes_free (o0 := d) (o1 := z) (o2 := s) (o3 := e) (o4 := t)
        (r0 := i) (r1 := j) (r2 := c) (r3 := a) (r4 := b)
        (injective_vec_comp hc 3 2 0 4 1 (by decide)) (injective_vec_comp hr 1 0 4 2 3 (by decide))
        hJ hs hxs (by simp only [hxd, hxz]; decide) hσc hc4
        (by simp only [ha4, hτb, hτa, hb4]; decide)
  · by_cases hτ : v a t = v b t
    swap
    · exact hasVOrUHead_of_allOnes_free (o0 := s) (o1 := d) (o2 := z) (o3 := e) (o4 := t)
        (r0 := i) (r1 := j) (r2 := c) (r3 := a) (r4 := b)
        (injective_vec_comp hc 0 3 2 4 1 (by decide)) (injective_vec_comp hr 1 0 4 2 3 (by decide))
        hJ F.z0 hxz (by simp only [hxs, hxd]; decide) hα hc4
        (by rw [ha4, hb4, one_mul, mul_one, add_comm]; exact add_eq_one_of_ne hτ)
    rcases eq_zero_or_eq_one_zmod_two (v a t) with hτa | hτa
    swap
    · have hτb : v b t = 1 := hτ ▸ hτa
      exfalso
      apply F.det
      rcases eq_zero_or_eq_one_zmod_two (v b s) with hσb | hσb
      · exact det_eq_zero_of_two_rows hib
          (forall_of_injective_five hc (by simp only [hxs, hσb]) (by simp only [hxt, hτb])
            (by simp only [hxz, hb2]) (by simp only [hxd, hb3]) (by simp only [hxe, hb4]))
      rcases eq_zero_or_eq_one_zmod_two (v a s) with hσa | hσa
      · exact det_eq_zero_of_four_rows (r1 := j) (r2 := a) (r3 := i) (r4 := b) hja hji hjb
          (forall_of_injective_five hc (by simp only [hJ, hσa, hxs, hσb]; decide)
            (by simp only [hJ, hτa, hxt, hτb]; decide)
            (by simp only [hJ, ha2, hxz, hb2]; decide)
            (by simp only [hJ, ha3, hxd, hb3]; decide)
            (by simp only [hJ, ha4, hxe, hb4]; decide))
      · exact det_eq_zero_of_two_rows hja
          (forall_of_injective_five hc (by simp only [hJ, hσa]) (by simp only [hJ, hτa])
            (by simp only [hJ, ha2]) (by simp only [hJ, ha3]) (by simp only [hJ, ha4]))
    have hτb : v b t = 0 := hτ ▸ hτa
    by_cases hσ : v a s = v b s
    swap
    · exfalso
      apply F.det
      refine det_eq_zero_of_four_rows (r1 := j) (r2 := a) (r3 := i) (r4 := b) hja hji hjb
        (forall_of_injective_five hc ?_ (by simp only [hJ, hτa, hxt, hτb]; decide)
          (by simp only [hJ, ha2, hxz, hb2]; decide)
          (by simp only [hJ, ha3, hxd, hb3]; decide)
          (by simp only [hJ, ha4, hxe, hb4]; decide))
      simp only [hJ, hxs, add_zero]
      rw [add_assoc, add_eq_one_of_ne hσ]
      decide
    rcases eq_zero_or_eq_one_zmod_two (v c t) with hτc | hτc
    swap
    · exact hasVOrUHead_of_allOnes_free (o0 := s) (o1 := d) (o2 := z) (o3 := t) (o4 := e)
        (r0 := i) (r1 := j) (r2 := a) (r3 := b) (r4 := c)
        (injective_vec_comp hc 0 3 2 1 4 (by decide)) (injective_vec_comp hr 1 0 2 3 4 (by decide))
        hJ F.z0 hxz (by simp only [hxs, hxd]; decide) ha2 hτa
        (by simp only [hτb, hc4, hb4, hτc, mul_zero, zero_add]; decide)
    have hσb : v b s = 1 := by
      rcases eq_zero_or_eq_one_zmod_two (v b s) with h | h
      · exact (F.no_three_zeros hc hxd hxe (hc.ne (by decide : (0 : Fin 5) ≠ 1))
          (hc.ne (by decide : (0 : Fin 5) ≠ 2)) (hc.ne (by decide : (1 : Fin 5) ≠ 2)) h hτb
          hb2).elim
      · exact h
    have hσa : v a s = 1 := hσ.trans hσb
    exact hasVOrUHead_of_allOnes_free (o0 := t) (o1 := d) (o2 := z) (o3 := e) (o4 := s)
      (r0 := b) (r1 := j) (r2 := c) (r3 := i) (r4 := a)
      (injective_vec_comp hc 1 3 2 4 0 (by decide)) (injective_vec_comp hr 3 0 4 1 2 (by decide))
      hJ F.z0 hb2 (by simp only [hτb, hb3]; decide) hα hc4
      (by simp only [hxe, hσa, hxs, ha4]; decide)

/-- **A row of ones on `z, d, e` with rows `·11` and `·10`, when `i` is `010` there and
`c` is `110`.** -/
theorem hasVOrUHead_of_kTwo_rb {v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {j i s t z d e a b c : Fin 5}
    (F : AllOnesFrame v j i s t z) (hr : Function.Injective ![j, i, a, b, c])
    (hc : Function.Injective ![s, t, z, d, e])
    (ha2 : v a z = 1) (ha3 : v a d = 1) (ha4 : v a e = 1) (hb2 : v b z = 0) (hb3 : v b d = 1)
    (hb4 : v b e = 1) (hc2 : v c z = 1) (hc3 : v c d = 1) (hc4 : v c e = 0) (hxd : v i d = 1)
    (hxe : v i e = 0) : HasVOrUHead 0 v := by
  have hJ := F.one
  have hxs := F.xs
  have hxt := F.xt
  have hxz := F.xz
  have hes : e ≠ s := hc.ne (by decide : (4 : Fin 5) ≠ 0)
  have hja : j ≠ a := hr.ne (by decide : (0 : Fin 5) ≠ 2)
  have hji : j ≠ i := hr.ne (by decide : (0 : Fin 5) ≠ 1)
  have hjb : j ≠ b := hr.ne (by decide : (0 : Fin 5) ≠ 3)
  have hjc : j ≠ c := hr.ne (by decide : (0 : Fin 5) ≠ 4)
  have hai : a ≠ i := hr.ne (by decide : (2 : Fin 5) ≠ 1)
  have hab : a ≠ b := hr.ne (by decide : (2 : Fin 5) ≠ 3)
  have hac : a ≠ c := hr.ne (by decide : (2 : Fin 5) ≠ 4)
  by_cases hτb : v a t = v b t
  swap
  · exact hasVOrUHead_of_allOnes_free (o0 := s) (o1 := d) (o2 := z) (o3 := e) (o4 := t)
      (r0 := i) (r1 := j) (r2 := c) (r3 := a) (r4 := b)
      (injective_vec_comp hc 0 3 2 4 1 (by decide)) (injective_vec_comp hr 1 0 4 2 3 (by decide))
      hJ F.z0 hxz (by simp only [hxs, hxd]; decide) hc2 hc4
      (by rw [ha4, hb4, one_mul, mul_one, add_comm]; exact add_eq_one_of_ne hτb)
  by_cases hτc : v a t = v c t
  swap
  · exact hasVOrUHead_of_allOnes_free (o0 := s) (o1 := d) (o2 := e) (o3 := z) (o4 := t)
      (r0 := i) (r1 := j) (r2 := b) (r3 := a) (r4 := c)
      (injective_vec_comp hc 0 3 4 2 1 (by decide)) (injective_vec_comp hr 1 0 3 2 4 (by decide))
      hJ (F.ne_zero hes hxe) hxe (by simp only [hxs, hxd]; decide) hb4 hb2
      (by rw [ha2, hc2, one_mul, mul_one]; exact add_eq_one_of_ne (Ne.symm hτc))
  rcases eq_zero_or_eq_one_zmod_two (v a t) with hτ | hτ
  · have hbt : v b t = 0 := hτb ▸ hτ
    have hct : v c t = 0 := hτc ▸ hτ
    by_cases hσ : v b s = v c s
    swap
    · exfalso
      apply F.det
      refine det_eq_zero_of_four_rows (r1 := j) (r2 := i) (r3 := b) (r4 := c) hji hjb hjc
        (forall_of_injective_five hc ?_ (by simp only [hJ, hxt, hbt, hct]; decide)
          (by simp only [hJ, hxz, hb2, hc2]; decide)
          (by simp only [hJ, hxd, hb3, hc3]; decide)
          (by simp only [hJ, hxe, hb4, hc4]; decide))
      simp only [hJ, hxs, add_zero]
      rw [add_assoc, add_eq_one_of_ne hσ]
      decide
    rcases eq_zero_or_eq_one_zmod_two (v b s) with hσb | hσb
    · exact hasVOrUHead_of_allOnes_free (o0 := s) (o1 := d) (o2 := z) (o3 := t) (o4 := e)
        (r0 := b) (r1 := j) (r2 := c) (r3 := i) (r4 := a)
        (injective_vec_comp hc 0 3 2 1 4 (by decide)) (injective_vec_comp hr 3 0 4 1 2 (by decide))
        hJ F.z0 hb2 (by simp only [hσb, hb3]; decide) hc2 hct
        (by simp only [hxt, ha4, hxe, hτ]; decide)
    · exact hasVOrUHead_of_allOnes_free (o0 := t) (o1 := s) (o2 := z) (o3 := e) (o4 := d)
        (r0 := b) (r1 := j) (r2 := c) (r3 := i) (r4 := a)
        (injective_vec_comp hc 1 0 2 4 3 (by decide)) (injective_vec_comp hr 3 0 4 1 2 (by decide))
        hJ F.z0 hb2 (by simp only [hbt, hσb]; decide) hc2 hc4
        (by simp only [hxe, ha3, hxd, ha4]; decide)
  · have hbt : v b t = 1 := hτb ▸ hτ
    have hct : v c t = 1 := hτc ▸ hτ
    exfalso
    apply F.det
    rcases eq_zero_or_eq_one_zmod_two (v a s) with hσa | hσa
    · by_cases hσ : v b s = v c s
      · refine det_eq_zero_of_four_rows (r1 := a) (r2 := i) (r3 := b) (r4 := c) hai hab hac
          (forall_of_injective_five hc ?_ (by simp only [hτ, hxt, hbt, hct]; decide)
            (by simp only [ha2, hxz, hb2, hc2]; decide)
            (by simp only [ha3, hxd, hb3, hc3]; decide)
            (by simp only [ha4, hxe, hb4, hc4]; decide))
        simp only [hσa, hxs, hσ, zero_add]
        exact CharTwo.add_self_eq_zero _
      · refine det_eq_zero_of_four_rows (r1 := j) (r2 := i) (r3 := b) (r4 := c) hji hjb hjc
          (forall_of_injective_five hc ?_ (by simp only [hJ, hxt, hbt, hct]; decide)
            (by simp only [hJ, hxz, hb2, hc2]; decide)
            (by simp only [hJ, hxd, hb3, hc3]; decide)
            (by simp only [hJ, hxe, hb4, hc4]; decide))
        simp only [hJ, hxs, add_zero]
        rw [add_assoc, add_eq_one_of_ne hσ]
        decide
    · exact det_eq_zero_of_two_rows hja
        (forall_of_injective_five hc (by simp only [hJ, hσa]) (by simp only [hJ, hτ])
          (by simp only [hJ, ha2]) (by simp only [hJ, ha3]) (by simp only [hJ, ha4]))

/-- **A row of ones on `z, d, e` with rows `·11` and `·10`.** The row `a` is `111` on
`z, d, e`, the rows `b, c` are `·11`
and `·10` there. -/
theorem hasVOrUHead_of_kTwo {v : Matrix (Fin 5) (Fin 5) (ZMod 2)} {j i s t z d e a b c : Fin 5}
    (F : AllOnesFrame v j i s t z) (hr : Function.Injective ![j, i, a, b, c])
    (hc : Function.Injective ![s, t, z, d, e]) (hY : Ker3 v a b c z d e)
    (ha2 : v a z = 1) (ha3 : v a d = 1) (ha4 : v a e = 1) (hb3 : v b d = 1) (hb4 : v b e = 1)
    (hc3 : v c d = 1) (hc4 : v c e = 0) : HasVOrUHead 0 v := by
  have hJ := F.one
  have hxs := F.xs
  have hxt := F.xt
  have hds : d ≠ s := hc.ne (by decide : (3 : Fin 5) ≠ 0)
  have hes : e ≠ s := hc.ne (by decide : (4 : Fin 5) ≠ 0)
  have hb2 : v b z = 0 := by
    rcases eq_zero_or_eq_one_zmod_two (v b z) with h | h
    · exact h
    · exact absurd (hY 1 1 0 (by rw [ha2, h, mul_zero, add_zero]; decide)
        (by rw [ha3, hb3, mul_zero, add_zero]; decide)
        (by rw [ha4, hb4, mul_zero, add_zero]; decide)).1 one_ne_zero
  rcases eq_zero_or_eq_one_zmod_two (v i d) with hxd | hxd
  · exact hasVOrUHead_of_allOnes_free (o0 := s) (o1 := t) (o2 := d) (o3 := e) (o4 := z)
      (r0 := i) (r1 := j) (r2 := c) (r3 := a) (r4 := b)
      (injective_vec_comp hc 0 1 3 4 2 (by decide)) (injective_vec_comp hr 1 0 4 2 3 (by decide))
      hJ (F.ne_zero hds hxd) hxd (by simp only [hxs, hxt]; decide) hc3 hc4
      (by simp only [ha4, hb2, ha2, hb4]; decide)
  rcases eq_zero_or_eq_one_zmod_two (v i e) with hxe | hxe
  · rcases eq_zero_or_eq_one_zmod_two (v c z) with hα | hα
    · exact hasVOrUHead_of_allOnes_free (o0 := s) (o1 := t) (o2 := e) (o3 := z) (o4 := d)
        (r0 := i) (r1 := j) (r2 := b) (r3 := a) (r4 := c)
        (injective_vec_comp hc 0 1 4 2 3 (by decide)) (injective_vec_comp hr 1 0 3 2 4 (by decide))
        hJ (F.ne_zero hes hxe) hxe (by simp only [hxs, hxt]; decide) hb4 hb2
        (by simp only [ha2, hc3, ha3, hα]; decide)
    · exact hasVOrUHead_of_kTwo_rb F hr hc ha2 ha3 ha4 hb2 hb3 hb4 hα hc3 hc4 hxd hxe
  · exact hasVOrUHead_of_kTwo_ra F hr hc ha2 ha3 ha4 hb2 hb3 hb4 hc3 hc4 hxd hxe

/-- **The residual node.** The row `a` is `111` on `z, d, e` and the rows `b, c` have
minor one on `d, e`: six classes, each of one of the two forms above. -/
theorem hasVOrUHead_of_kNode {v : Matrix (Fin 5) (Fin 5) (ZMod 2)} {j i s t z d e a b c : Fin 5}
    (F : AllOnesFrame v j i s t z) (hr : Function.Injective ![j, i, a, b, c])
    (hc : Function.Injective ![s, t, z, d, e]) (hY : Ker3 v a b c z d e)
    (ha2 : v a z = 1) (ha3 : v a d = 1) (ha4 : v a e = 1)
    (hm : v b d * v c e + v b e * v c d = 1) : HasVOrUHead 0 v := by
  have hr' : Function.Injective ![j, i, a, c, b] := injective_vec_comp hr 0 1 2 4 3 (by decide)
  have hc' : Function.Injective ![s, t, z, e, d] := injective_vec_comp hc 0 1 2 4 3 (by decide)
  rcases eq_zero_or_eq_one_zmod_two (v b d) with hb3 | hb3 <;>
    rcases eq_zero_or_eq_one_zmod_two (v b e) with hb4 | hb4
  · rw [hb3, hb4, zero_mul, zero_mul, add_zero] at hm
    exact absurd hm (by decide)
  · have hc3 : v c d = 1 := by
      rw [hb3, hb4, zero_mul, zero_add, one_mul] at hm
      exact hm
    rcases eq_zero_or_eq_one_zmod_two (v c e) with hc4 | hc4
    · exact hasVOrUHead_of_kOne F hr' hc ha2 ha3 ha4 hc3 hc4 hb3 hb4
    · exact hasVOrUHead_of_kTwo F hr' hc' hY.swap_rows_right.swap_cols_right ha2 ha4 ha3 hc4 hc3
        hb4 hb3
  · have hc4 : v c e = 1 := by
      rw [hb3, hb4, zero_mul, add_zero, one_mul] at hm
      exact hm
    rcases eq_zero_or_eq_one_zmod_two (v c d) with hc3 | hc3
    · exact hasVOrUHead_of_kOne F hr hc ha2 ha3 ha4 hb3 hb4 hc3 hc4
    · exact hasVOrUHead_of_kTwo F hr' hc hY.swap_rows_right ha2 ha3 ha4 hc3 hc4 hb3 hb4
  · rw [hb3, hb4, one_mul, one_mul] at hm
    rcases eq_zero_or_eq_one_zmod_two (v c d) with hc3 | hc3
    · have hc4 : v c e = 1 := by
        rw [hc3, add_zero] at hm
        exact hm
      exact hasVOrUHead_of_kTwo F hr hc' hY.swap_cols_right ha2 ha4 ha3 hb4 hb3 hc4 hc3
    · have hc4 : v c e = 0 := by
        rw [hc3] at hm
        linear_combination hm
      exact hasVOrUHead_of_kTwo F hr hc hY ha2 ha3 ha4 hb3 hb4 hc3 hc4

/-- **The node of a qualifying row.** The row `a` has value one at `z` and the rows `b, c`
have minor one on `d, e`. -/
theorem hasVOrUHead_of_eNode {v : Matrix (Fin 5) (Fin 5) (ZMod 2)} {j i s t z d e a b c : Fin 5}
    (F : AllOnesFrame v j i s t z) (hr : Function.Injective ![j, i, a, b, c])
    (hc : Function.Injective ![s, t, z, d, e]) (hY : Ker3 v a b c z d e) (ha2 : v a z = 1)
    (hm : v b d * v c e + v b e * v c d = 1) : HasVOrUHead 0 v := by
  have hJ := F.one
  have hxs := F.xs
  have hxt := F.xt
  rcases eq_zero_or_eq_one_zmod_two (v a d) with ha3 | ha3
  · exact hasVOrUHead_of_allOnes_free (o0 := s) (o1 := t) (o2 := z) (o3 := d) (o4 := e)
      (r0 := i) (r1 := j) (r2 := a) (r3 := b) (r4 := c)
      hc (injective_vec_comp hr 1 0 2 3 4 (by decide))
      hJ F.z0 F.xz (by simp only [hxs, hxt]; decide) ha2 ha3 hm
  rcases eq_zero_or_eq_one_zmod_two (v a e) with ha4 | ha4
  · exact hasVOrUHead_of_allOnes_free (o0 := s) (o1 := t) (o2 := z) (o3 := e) (o4 := d)
      (r0 := i) (r1 := j) (r2 := a) (r3 := b) (r4 := c)
      (injective_vec_comp hc 0 1 2 4 3 (by decide)) (injective_vec_comp hr 1 0 2 3 4 (by decide))
      hJ F.z0 F.xz (by simp only [hxs, hxt]; decide) ha2 ha4 (by rw [add_comm]; exact hm)
  exact hasVOrUHead_of_kNode F hr hc hY ha2 ha3 ha4 hm

/-- **The Laplace node.** The rows `a, b, c` have zero kernel on `z, d, e`. -/
theorem hasVOrUHead_of_dNode {v : Matrix (Fin 5) (Fin 5) (ZMod 2)} {j i s t z d e a b c : Fin 5}
    (F : AllOnesFrame v j i s t z) (hr : Function.Injective ![j, i, a, b, c])
    (hc : Function.Injective ![s, t, z, d, e]) (hY : Ker3 v a b c z d e) : HasVOrUHead 0 v := by
  rcases qualifier_of_ker3 hY with ⟨h1, hm⟩ | ⟨h1, hm⟩ | ⟨h1, hm⟩
  · exact hasVOrUHead_of_eNode F hr hc hY h1 hm
  · exact hasVOrUHead_of_eNode (a := b) (b := a) (c := c) F
      (injective_vec_comp hr 0 1 3 2 4 (by decide)) hc hY.swap_rows_left h1 hm
  · exact hasVOrUHead_of_eNode (a := c) (b := a) (c := b) F
      (injective_vec_comp hr 0 1 4 2 3 (by decide)) hc hY.swap_rows_right.swap_rows_left h1 hm

/-- **An invertible `v` with a vector with two zeros and the all-ones vector as a row
has a head at `0`.** The row `x` with the most zeros and the all-ones row give, by the
two-row Laplace expansion, a zero-one pair `s, t` of `x` whose complement carries an
invertible block of the other three rows; the heads are read from this block. -/
theorem hasVOrUHead_zero_of_allOnes_row {v : Matrix (Fin 5) (Fin 5) (ZMod 2)} (hv : v.det ≠ 0)
    (h2 : HasTwoZeros v) (hJ : ∃ j, ∀ k, v j k = 1) : HasVOrUHead 0 v := by
  obtain ⟨j, hj⟩ := hJ
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun r => (Finset.univ.filter fun k => v r k = 0).card) Finset.univ_nonempty
  obtain ⟨r0, k, k', hkk, hk, hk'⟩ := h2
  have h2i : 2 ≤ (Finset.univ.filter fun l => v i l = 0).card := by
    have hsub : ({k, k'} : Finset (Fin 5)) ⊆ Finset.univ.filter fun l => v r0 l = 0 := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> simp [hk, hk']
    have e := Finset.card_le_card hsub
    rw [Finset.card_pair hkk] at e
    exact e.trans (hi r0 (Finset.mem_univ _))
  have hij : i ≠ j := by
    rintro rfl
    have e : (Finset.univ.filter fun l => v i l = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro l _
      rw [hj]
      exact one_ne_zero
    rw [e, Finset.card_empty] at h2i
    omega
  obtain ⟨s0, t0, hst0, hker0⟩ := exists_pair_two_row_laplace hv hij
  rw [hj, hj, one_mul, one_mul] at hst0
  obtain ⟨s, t, hxs, hxt, hker⟩ : ∃ s t, v i s = 0 ∧ v i t = 1 ∧
      ∀ c : Fin 5 → ZMod 2, c i = 0 → c j = 0 → (∀ k, k ≠ s → k ≠ t → (c ᵥ* v) k = 0) →
        c = 0 := by
    rcases eq_zero_or_eq_one_zmod_two (v i s0) with h | h
    · refine ⟨s0, t0, h, ?_, hker0⟩
      rw [h, add_zero] at hst0
      exact hst0
    · refine ⟨t0, s0, ?_, h, fun c hci hcj hc => hker0 c hci hcj fun k h1 h2 => hc k h2 h1⟩
      rw [h] at hst0
      linear_combination hst0
  have hst : s ≠ t := fun h => by
    rw [h, hxt] at hxs
    exact one_ne_zero hxs
  obtain ⟨z, hz, hzs⟩ : ∃ z, v i z = 0 ∧ z ≠ s := by
    obtain ⟨z, hz, hzs⟩ := Finset.exists_mem_ne (by omega : 1 < (Finset.univ.filter fun l =>
      v i l = 0).card) s
    exact ⟨z, (Finset.mem_filter.mp hz).2, hzs⟩
  have hzt : z ≠ t := fun h => by
    rw [h, hxt] at hz
    exact one_ne_zero hz
  have hext : ∀ r k1 k2 k3 : Fin 5, k1 ≠ k2 → k1 ≠ k3 → k2 ≠ k3 → v r k1 = 0 → v r k2 = 0 →
      v r k3 = 0 → ∃ k, k ≠ s ∧ k ≠ z ∧ v i k = 0 := by
    intro r k1 k2 k3 h12 h13 h23 e1 e2 e3
    have hsub : ({k1, k2, k3} : Finset (Fin 5)) ⊆ Finset.univ.filter fun l => v r l = 0 := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl <;> simp [e1, e2, e3]
    have e := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23] at e
    have h3 : ({s, z} : Finset (Fin 5)).card < (Finset.univ.filter fun l => v i l = 0).card := by
      have := Finset.card_le_two (a := s) (b := z)
      have := e.trans (hi r (Finset.mem_univ _))
      omega
    obtain ⟨k, hk, hkn⟩ := Finset.exists_mem_notMem_of_card_lt_card h3
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hkn
    exact ⟨k, hkn.1, hkn.2, (Finset.mem_filter.mp hk).2⟩
  obtain ⟨a, b, c, hr⟩ := exists_injective_of_two (Ne.symm hij)
  have hYker : ∀ k1 k2 k3 : Fin 5, Function.Injective ![s, t, k1, k2, k3] →
      Ker3 v a b c k1 k2 k3 := by
    intro k1 k2 k3 hk x1 x2 x3 e1 e2 e3
    have hia : i ≠ a := hr.ne (by decide : (1 : Fin 5) ≠ 2)
    have hib : i ≠ b := hr.ne (by decide : (1 : Fin 5) ≠ 3)
    have hic : i ≠ c := hr.ne (by decide : (1 : Fin 5) ≠ 4)
    have hja : j ≠ a := hr.ne (by decide : (0 : Fin 5) ≠ 2)
    have hjb : j ≠ b := hr.ne (by decide : (0 : Fin 5) ≠ 3)
    have hjc : j ≠ c := hr.ne (by decide : (0 : Fin 5) ≠ 4)
    have hab : a ≠ b := hr.ne (by decide : (2 : Fin 5) ≠ 3)
    have hac : a ≠ c := hr.ne (by decide : (2 : Fin 5) ≠ 4)
    have hbc : b ≠ c := hr.ne (by decide : (3 : Fin 5) ≠ 4)
    have hvec : ∀ l, ((Pi.single a x1 + Pi.single b x2 + Pi.single c x3 : Fin 5 → ZMod 2) ᵥ* v) l =
        v a l * x1 + v b l * x2 + v c l * x3 := by
      intro l
      simp only [add_vecMul, single_vecMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, row_apply]
      ring
    have h0 := hker (Pi.single a x1 + Pi.single b x2 + Pi.single c x3) (by simp [hia, hib, hic])
      (by simp [hja, hjb, hjc]) fun l hls hlt => by
        rw [hvec l]
        revert hls hlt
        exact forall_of_injective_five hk
          (P := fun l => l ≠ s → l ≠ t → v a l * x1 + v b l * x2 + v c l * x3 = 0)
          (fun h _ => absurd rfl h) (fun _ h => absurd rfl h) (fun _ _ => e1) (fun _ _ => e2)
          (fun _ _ => e3) l
    have ya : x1 = 0 := by simpa [hab, hac] using congrFun h0 a
    have yb : x2 = 0 := by simpa [hab.symm, hbc] using congrFun h0 b
    have yc : x3 = 0 := by simpa [hac.symm, hbc.symm] using congrFun h0 c
    exact ⟨ya, yb, yc⟩
  by_cases hC : v i 0 = 0 ∧ 0 ≠ s
  · obtain ⟨d, e, hc⟩ := exists_injective_of_three hst (Ne.symm hC.2) (fun h => by
      rw [h, hC.1] at hxt
      exact zero_ne_one hxt)
    exact hasVOrUHead_of_allOnes_seed (o1 := t) (o2 := s) (o3 := d) (o4 := e)
      (r0 := i) (r1 := j) (r2 := a) (r3 := b) (r4 := c)
      (injective_vec_comp hc 2 1 0 3 4 (by decide)) (injective_vec_comp hr 1 0 2 3 4 (by decide))
      hj hxs (by rw [hC.1, hxt]; decide) (hYker 0 d e hc).rotate_cols
  have hz0 : z ≠ 0 := fun h => hC ⟨h ▸ hz, h ▸ hzs⟩
  have hs0 : s = 0 ∨ v i 0 = 1 := by
    rcases eq_zero_or_eq_one_zmod_two (v i 0) with h | h
    · exact Or.inl (by_contra fun hs => hC ⟨h, Ne.symm hs⟩)
    · exact Or.inr h
  obtain ⟨d, e, hc⟩ := exists_injective_of_three hst (Ne.symm hzs) (Ne.symm hzt)
  exact hasVOrUHead_of_dNode ⟨hv, hj, hxs, hxt, hz, hz0, hs0, hext⟩ hr hc (hYker z d e hc)

/-- **A head at every coordinate**, by the transposition `(0 s)` of the coordinates, which keeps
the all-ones row. -/
theorem hasVOrUHead_of_allOnes_row {v : Matrix (Fin 5) (Fin 5) (ZMod 2)} (hv : v.det ≠ 0)
    (h2 : HasTwoZeros v) (hJ : ∃ j, ∀ k, v j k = 1) (s : Fin 5) : HasVOrUHead s v := by
  have hdet : (v.submatrix id (Equiv.swap 0 s)).det ≠ 0 := by
    rw [det_permute']
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap 0 s)) with h | h <;> simp [h, hv]
  have htwo : HasTwoZeros (v.submatrix id (Equiv.swap 0 s)) := by
    obtain ⟨i, k, k', hk, hk1, hk2⟩ := h2
    exact ⟨i, Equiv.swap 0 s k, Equiv.swap 0 s k', (Equiv.swap 0 s).injective.ne hk,
      by simpa using hk1, by simpa using hk2⟩
  have hJ' : ∃ j, ∀ k, v.submatrix id (Equiv.swap 0 s) j k = 1 := by
    obtain ⟨j, hj⟩ := hJ
    exact ⟨j, fun k => hj _⟩
  have hvv : (v.submatrix id (Equiv.swap 0 s)).submatrix id (Equiv.swap 0 s) = v := by
    ext i k
    simp
  have h := hasVOrUHead_submatrix (Equiv.swap 0 s) (hasVOrUHead_zero_of_allOnes_row hdet htwo hJ')
  rwa [Equiv.symm_swap, Equiv.swap_apply_left, hvv] at h

/-- **A design for every pair** in which `u` has no vector with two zeros and `v` has one and
contains the all-ones vector, in both orders. -/
theorem twoFreeAt_of_allOnes_row {u v : Matrix (Fin 5) (Fin 5) (ZMod 2)} (hu : u.det ≠ 0)
    (hv : v.det ≠ 0) (h2u : ¬ HasTwoZeros u) (h2v : HasTwoZeros v) (hJ : ∃ j, ∀ k, v j k = 1) :
    TwoFreeAt u v ∧ TwoFreeAt v u :=
  twoFreeAt_of_hasVOrUHead hu h2u (hasVOrUHead_of_allOnes_row hv h2v hJ)

end RotaBinary
