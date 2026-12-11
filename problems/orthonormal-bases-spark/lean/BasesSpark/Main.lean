import BasesSpark.Rotate

set_option autoImplicit false

/-!
# Every number of bases
-/

namespace BasesSpark

open scoped InnerProductSpace

section Simplex

/-- The coordinates of a regular simplex with `L` vertices, of norm one. -/
noncomputable def coef (L : ℕ) (l i : Fin L) : ℝ :=
  √((L : ℝ) / (L - 1)) * ((if l = i then 1 else 0) - 1 / L)

variable {L : ℕ}

theorem sum_coef_mul (hL : 3 ≤ L) (l l' : Fin L) : ∑ i, coef L l i * coef L l' i =
    (L : ℝ) / (L - 1) * ((if l = l' then 1 else 0) - 1 / L) := by
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hK : √((L : ℝ) / (L - 1)) ^ 2 = (L : ℝ) / (L - 1) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have h1 : ∀ i, coef L l i * coef L l' i = (L : ℝ) / (L - 1) *
      ((if l = i then 1 else 0) * (if l' = i then 1 else 0) - 1 / L * (if l = i then 1 else 0) -
        1 / L * (if l' = i then 1 else 0) + 1 / L * (1 / L)) := fun i => by
    rw [coef, coef]
    linear_combination (((if l = i then (1 : ℝ) else 0) - 1 / L) *
      ((if l' = i then (1 : ℝ) else 0) - 1 / L)) * hK
  simp only [h1]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (L : ℝ) ≠ 0 := by linarith
  congr 1
  by_cases h : l = l'
  · subst h
    simp only [if_true]
    field_simp
    ring
  · rw [if_neg h]
    field_simp
    ring

theorem sum_coef (hL : 3 ≤ L) (i : Fin L) : ∑ l, coef L l i = 0 := by
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have : (L : ℝ) ≠ 0 := by linarith
  simp only [coef]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [this]

theorem sum_abs_coef (hL : 3 ≤ L) (l : Fin L) : ∑ i, |coef L l i| ≤ 2 := by
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have h0 : (0 : ℝ) < L := by linarith
  have h1 : (0 : ℝ) < L - 1 := by linarith
  have hK : √((L : ℝ) / (L - 1)) ^ 2 = (L : ℝ) / (L - 1) :=
    Real.sq_sqrt (div_nonneg h0.le h1.le)
  have hK0 : 0 ≤ √((L : ℝ) / (L - 1)) := Real.sqrt_nonneg _
  have hge : (1 : ℝ) ≤ (L : ℝ) / (L - 1) := by
    rw [le_div_iff₀ h1]; linarith
  have hKle : √((L : ℝ) / (L - 1)) ≤ (L : ℝ) / (L - 1) := by nlinarith
  have hterm : ∀ i, |coef L l i| ≤ (L : ℝ) / (L - 1) *
      ((if l = i then (1 - 1 / (L : ℝ)) - 1 / L else 0) + 1 / L) := fun i => by
    rw [coef, abs_mul, abs_of_nonneg hK0]
    refine mul_le_mul hKle ?_ (abs_nonneg _) (by positivity)
    have h2 : 1 / (L : ℝ) ≤ 1 := by rw [div_le_one h0]; linarith
    have h3 : 0 < 1 / (L : ℝ) := by positivity
    split_ifs
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [zero_sub, abs_neg, abs_of_pos h3, zero_add]
  refine (Finset.sum_le_sum fun i _ => hterm i).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end Simplex

section Transfer

variable {ι : Type} [Fintype ι]

/-- A real vector as a complex vector. -/
noncomputable def cvec (v : EuclideanSpace ℝ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => (v i : ℂ)

theorem inner_cvec (v w : EuclideanSpace ℝ ι) :
    ⟪cvec v, cvec w⟫_ℂ = ((⟪v, w⟫_ℝ : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [cvec]

theorem exists_complex_basis (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) :
    ∃ B : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι), ∀ i, B i = cvec (b i) := by
  classical
  have h1 : Orthonormal ℂ fun i => cvec (b i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_cvec, orthonormal_iff_ite.1 b.orthonormal]
    split_ifs <;> simp
  have hv : Orthonormal ℂ ((Set.univ : Set ι).domRestrict fun i => cvec (b i)) :=
    h1.comp (fun i : (Set.univ : Set ι) => (i : ι)) Subtype.val_injective
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨B, fun i => hB i (Set.mem_univ i)⟩

end Transfer

/-- A criterion: bases with coherence `1 / (L - 1)` and one column from each with zero sum. -/
theorem extremal_of_sum {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {L : ℕ} (hL : 3 ≤ L)
    (B : Fin L → OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) (i0 : ι)
    (hsum : ∑ l, B l i0 = 0)
    (heq : ∀ l l', l ≠ l' → ‖⟪B l i0, B l' i0⟫_𝕜‖ = 1 / ((L : ℝ) - 1))
    (hle : ∀ l l' i i', l ≠ l' → ‖⟪B l i, B l' i'⟫_𝕜‖ ≤ 1 / ((L : ℝ) - 1)) :
    Extremal 𝕜 L (Fintype.card ι) := by
  classical
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hm : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hpos : (0 : ℝ) < L - 1 := by linarith
  have hcoh : ∀ c c', c ≠ c' → ‖⟪union B c, union B c'⟫_𝕜‖ ≤ 1 / ((L : ℝ) - 1) := by
    rintro ⟨l, i⟩ ⟨l', i'⟩ hne
    by_cases hl : l = l'
    · subst hl
      have hi : i ≠ i' := fun h => hne (by rw [h])
      simp only [union]
      rw [(B l).orthonormal.2 hi, norm_zero]
      positivity
    · exact hle l l' i i' hl
  refine ⟨ι, inferInstance, B, L, 1 / ((L : ℝ) - 1), rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl, rfl, ?_⟩
  · let D : Fin L → Fin L × ι := fun l => (l, i0)
    have hD : Function.Injective D := fun l l' h => congrArg Prod.fst h
    refine ⟨Finset.univ.map ⟨D, hD⟩, ?_, fun hli => ?_⟩
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · have hmem : ∀ l, D l ∈ (Finset.univ.map ⟨D, hD⟩ : Finset (Fin L × ι)) := fun l => by simp
      have hli2 : LinearIndependent 𝕜 fun l : Fin L => B l i0 := by
        have hcomp := hli.comp (fun l : Fin L => (⟨D l, hmem l⟩ :
          (Finset.univ.map ⟨D, hD⟩ : Finset (Fin L × ι)))) fun l l' h =>
            hD (congrArg Subtype.val h)
        have hfun : (fun l : Fin L => B l i0) =
            (fun c : (Finset.univ.map ⟨D, hD⟩ : Finset (Fin L × ι)) => union B c) ∘
              fun l : Fin L => ⟨D l, hmem l⟩ := rfl
        rw [hfun]
        exact hcomp
      have hz : ∑ l, (fun _ : Fin L => (1 : 𝕜)) l • B l i0 = 0 := by
        simp only [one_smul]
        exact hsum
      exact one_ne_zero (Fintype.linearIndependent_iff.1 hli2 _ hz ⟨0, by omega⟩)
  · rintro k ⟨s, rfl, hdep⟩
    by_contra hlt
    push Not at hlt
    have hunit : ∀ c, ‖union B c‖ = 1 := fun c => (B c.1).orthonormal.1 c.2
    have hcoh' : ∀ c c', c ≠ c' → ‖⟪union B c, union B c'⟫_𝕜‖ ≤ 1 / ((L - 1 : ℕ) : ℝ) :=
      fun c c' h => by rw [hm]; exact hcoh c c' h
    have hcard : s.card ≤ L - 1 := by omega
    exact hdep (linearIndependent_of_coherence (D := union B) (q := L - 1) (by omega) hunit hcoh' s
      hcard)
  · have h01 : (⟨0, by omega⟩ : Fin L) ≠ ⟨1, by omega⟩ := by simp
    refine ⟨(⟨0, by omega⟩, i0), (⟨1, by omega⟩, i0), fun h => h01 (congrArg Prod.fst h), ?_⟩
    exact (heq _ _ h01).symm
  · rintro r ⟨c, c', hne, rfl⟩
    exact hcoh c c' hne
  · field_simp
    ring

/-- The real construction. -/
theorem exists_real {L : ℕ} (hL : 3 ≤ L) : ∃ (ι : Type) (_ : Fintype ι) (i0 : ι)
    (B : Fin L → OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)), ∑ l, B l i0 = 0 ∧
      (∀ l l', l ≠ l' → |⟪B l i0, B l' i0⟫_ℝ| = 1 / ((L : ℝ) - 1)) ∧
      ∀ l l' i i', l ≠ l' → |⟪B l i, B l' i'⟫_ℝ| ≤ 1 / ((L : ℝ) - 1) := by
  classical
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hpos : (0 : ℝ) < L - 1 := by linarith
  -- a large field of characteristic two
  let r := 81 * L
  have hr0 : r ≠ 0 := by omega
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 r) = 2 ^ r := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 r hr0]
  have hbig : 81 * L ≤ Fintype.card (GaloisField 2 r) := by
    rw [hcard]; exact Nat.lt_two_pow_self.le
  obtain ⟨χ, hχ⟩ := exists_real_char (GaloisField 2 r)
  obtain ⟨t, ht⟩ := exists_no_root (F := GaloisField 2 r)
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (α := Fin L) (β := GaloisField 2 r)
    (by rw [Fintype.card_fin]; omega)
  choose B0 hB0 using fun a : GaloisField 2 r => exists_basis hχ t a
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / Fintype.card (GaloisField 2 r) := ⟨_, rfl⟩
  have hq : (81 : ℝ) * L ≤ Fintype.card (GaloisField 2 r) := by exact_mod_cast hbig
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hεL : 81 * ε ≤ 1 / L := by
    rw [hε, mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hLm : 1 / (L : ℝ) ≤ 1 / ((L : ℝ) - 1) := one_div_le_one_div_of_le hpos (by linarith)
  have hL3 : 1 / (L : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hL'
  -- the simplex
  let e : Fin L → EuclideanSpace ℝ (GaloisField 2 r × GaloisField 2 r) := fun i =>
    EuclideanSpace.single (a i, 0) 1
  have he : Orthonormal ℝ e := by
    have h := (EuclideanSpace.basisFun (GaloisField 2 r × GaloisField 2 r) ℝ).orthonormal.comp
      (fun i : Fin L => (a i, (0 : GaloisField 2 r))) fun i j h =>
        a.injective (congrArg Prod.fst h)
    have h2 : e = (EuclideanSpace.basisFun (GaloisField 2 r × GaloisField 2 r) ℝ) ∘
        fun i : Fin L => (a i, (0 : GaloisField 2 r)) := by
      funext i
      simp [e]
    rw [h2]
    exact h
  let s : Fin L → EuclideanSpace ℝ (GaloisField 2 r × GaloisField 2 r) := fun l =>
    ∑ i, coef L l i • e i
  have hss : ∀ l l', ⟪s l, s l'⟫_ℝ = (L : ℝ) / (L - 1) * ((if l = l' then 1 else 0) - 1 / L) := by
    intro l l'
    rw [← sum_coef_mul hL l l']
    have := he.inner_sum (coef L l) (coef L l') Finset.univ
    simpa [s] using this
  have hs1 : ∀ l, ‖s l‖ = 1 := by
    intro l
    have h := hss l l
    rw [real_inner_self_eq_norm_sq, if_pos rfl] at h
    have h2 : (L : ℝ) / (L - 1) * (1 - 1 / L) = 1 := by
      have : (L : ℝ) - 1 ≠ 0 := hpos.ne'
      field_simp
    rw [h2] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have hvs : ∀ c b l, |⟪vec χ t c b, s l⟫_ℝ| ≤ 2 * ε := by
    intro c b l
    simp only [s]
    rw [inner_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ i, |⟪vec χ t c b, coef L l i • e i⟫_ℝ| = |coef L l i| * ε := fun i => by
      rw [real_inner_smul_right, abs_mul, hε]
      congr 1
      exact norm_inner_single χ t c b (a i, 0)
    simp only [h1]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_abs_coef hL l) hε0
  have hvs' : ∀ c b l, |⟪s l, vec χ t c b⟫_ℝ| ≤ 2 * ε := fun c b l => by
    rw [real_inner_comm]; exact hvs c b l
  have hv1 : ∀ c b, ‖vec χ t c b‖ = 1 := fun c b => (orthonormal_vec hχ t c).1 b
  have hne : ∀ l, vec χ t (a l) 0 ≠ s l := by
    intro l h
    have h1 := hvs (a l) 0 l
    rw [h, real_inner_self_eq_norm_sq, hs1] at h1
    norm_num at h1
    linarith
  have hcoef : ∀ l b, b ≠ 0 → |2 * (⟪vec χ t (a l) 0 - s l, vec χ t (a l) b⟫_ℝ /
      ‖vec χ t (a l) 0 - s l‖ ^ 2)| ≤ 4 * ε := fun l b hb =>
    abs_coeff_le (hv1 _ _) (hs1 l) (by linarith) (hvs _ _ _)
      ((orthonormal_vec hχ t (a l)).2 (Ne.symm hb)) (hvs' _ _ _)
  -- the bases
  let B : Fin L → OrthonormalBasis (GaloisField 2 r × GaloisField 2 r) ℝ
      (EuclideanSpace ℝ (GaloisField 2 r × GaloisField 2 r)) := fun l =>
    (B0 (a l)).map (ℝ ∙ (vec χ t (a l) 0 - s l))ᗮ.reflection
  have hB : ∀ l b, B l b = refl (vec χ t (a l) 0) (s l) (vec χ t (a l) b) := fun l b => by
    simp only [B]
    rw [OrthonormalBasis.map_apply, hB0, refl_eq]
  have hB0' : ∀ l, B l 0 = s l := fun l => by
    rw [hB, refl_self (hv1 _ _) (hs1 l) (hne l)]
  have hsimp : ∀ l l', l ≠ l' → |⟪s l, s l'⟫_ℝ| = 1 / ((L : ℝ) - 1) := by
    intro l l' h
    rw [hss, if_neg h]
    have h1 : (L : ℝ) / (L - 1) * (0 - 1 / L) = -(1 / ((L : ℝ) - 1)) := by
      have : (L : ℝ) - 1 ≠ 0 := hpos.ne'
      field_simp
      ring
    rw [h1, abs_neg, abs_of_pos (by positivity)]
  refine ⟨_, inferInstance, 0, B, ?_, fun l l' h => ?_, fun l l' i i' h => ?_⟩
  · simp only [hB0', s]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, sum_coef hL, zero_smul, Finset.sum_const_zero]
  · rw [hB0', hB0', hsimp l l' h]
  · have hvv : |⟪vec χ t (a l) i, vec χ t (a l') i'⟫_ℝ| ≤ ε := by
      rw [hε]
      exact (norm_inner_vec hχ ht (fun h' => h (a.injective h')) i i').le
    by_cases hi : i = 0 <;> by_cases hi' : i' = 0
    · rw [hi, hi', hB0', hB0', hsimp l l' h]
    · rw [hi, hB0', hB]
      have := abs_inner_simplex_le (hv1 (a l') 0) (hs1 l) (hs1 l') hε0 (hcoef l' i' hi')
        (hvs' (a l') i' l)
      linarith
    · rw [hi', hB0', hB, real_inner_comm]
      have := abs_inner_simplex_le (hv1 (a l) 0) (hs1 l') (hs1 l) hε0 (hcoef l i hi)
        (hvs' (a l) i l')
      linarith
    · rw [hB, hB]
      have := abs_inner_refl_le (hv1 (a l) 0) (hv1 (a l') 0) (hs1 l) (hs1 l') (hv1 _ i) (hv1 _ i')
        hε0 (by linarith) (hcoef l i hi) (hcoef l' i' hi') hvv
      linarith

/-- Equality in the bound for unions of orthonormal bases. -/
theorem main : Statement := by
  refine ⟨fun L hL => ?_, fun L hL hpp => extremal_complex_primePow hL hpp,
    fun L hL ⟨r, hr⟩ => extremal_real_twoPow hL hr⟩
  obtain ⟨ι, hι, i0, B, hsum, heq, hle⟩ := exists_real hL
  refine ⟨⟨_, extremal_of_sum hL B i0 hsum heq hle⟩, ?_⟩
  choose C hC using fun l => exists_complex_basis (B l)
  have hn : ∀ l l' i i', ‖⟪C l i, C l' i'⟫_ℂ‖ = |⟪B l i, B l' i'⟫_ℝ| := fun l l' i i' => by
    rw [hC, hC, inner_cvec, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨_, extremal_of_sum hL C i0 ?_ (fun l l' h => ?_) fun l l' i i' h => ?_⟩
  · have h1 : ∀ i, ∑ l, B l i0 i = 0 := fun i => by
      have := congrArg (fun v : EuclideanSpace ℝ ι => v i) hsum
      simpa using this
    ext i
    have h2 := h1 i
    simp only [hC]
    have h3 : (∑ l, cvec (B l i0)) i = ((∑ l, B l i0 i : ℝ) : ℂ) := by
      simp [cvec]
    rw [h3, h2]
    simp
  · rw [hn, heq l l' h]
  · rw [hn]
    exact hle l l' i i' h

end BasesSpark
