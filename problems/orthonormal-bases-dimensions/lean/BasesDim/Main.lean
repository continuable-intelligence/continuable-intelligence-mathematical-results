import BasesDim.Good

set_option autoImplicit false

/-!
# Extremal spark in all large dimensions
-/

namespace BasesDim

open scoped InnerProductSpace

section Coefficients

variable {d m e : ℕ}

/-- The coordinates of the prescribed vectors: the block vectors, and `e` vectors of a standard
basis for each basis. -/
noncomputable def pcoef (d m e : ℕ) (l : Fin d) (j : Fin (m + e)) :
    (Fin d × Fin m) ⊕ (Fin d × Fin e) → ℝ :=
  Fin.addCases (fun j => Sum.elim (bcoef d m (l, j)) 0)
    (fun y => Sum.elim 0 fun q => if q = (l, y) then 1 else 0) j

theorem sum_pcoef_left (hd : 2 ≤ d) (hm : 0 < m) (l l' : Fin d) (j j' : Fin m) :
    ∑ q, pcoef d m e l (Fin.castAdd e j) q * pcoef d m e l' (Fin.castAdd e j') q =
      if l = l' then (if j = j' then 1 else 0) else -(1 / (((d : ℝ) - 1) * m)) := by
  rw [Fintype.sum_sum_type]
  simp only [pcoef, Fin.addCases_left, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  exact sum_bcoef_mul hd hm (l, j) (l', j')

theorem sum_pcoef_mixed (l l' : Fin d) (j : Fin m) (y : Fin e) :
    ∑ q, pcoef d m e l (Fin.castAdd e j) q * pcoef d m e l' (Fin.natAdd m y) q = 0 := by
  rw [Fintype.sum_sum_type]
  simp [pcoef]

theorem sum_pcoef_right (l l' : Fin d) (y y' : Fin e) :
    ∑ q, pcoef d m e l (Fin.natAdd m y) q * pcoef d m e l' (Fin.natAdd m y') q =
      if l = l' then (if y = y' then 1 else 0) else 0 := by
  rw [Fintype.sum_sum_type]
  simp only [pcoef, Fin.addCases_right, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Prod.mk.injEq]
  by_cases h : l = l' <;> by_cases h' : y = y' <;> simp [h, h']

theorem sum_abs_pcoef (hd : 2 ≤ d) (hm : 0 < m) (l : Fin d) (j : Fin (m + e)) :
    ∑ q, |pcoef d m e l j q| ≤ 4 := by
  rw [Fintype.sum_sum_type]
  refine Fin.addCases (fun j => ?_) (fun y => ?_) j
  · simp only [pcoef, Fin.addCases_left, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, abs_zero,
      Finset.sum_const_zero, add_zero]
    exact sum_abs_bcoef hd hm (l, j)
  · simp only [pcoef, Fin.addCases_right, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, abs_zero,
      Finset.sum_const_zero, zero_add, apply_ite abs, abs_one, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    norm_num

theorem sum_pcoef (hd : 2 ≤ d) (hm : 0 < m) (q : (Fin d × Fin m) ⊕ (Fin d × Fin e)) :
    ∑ p : Fin d × Fin m, pcoef d m e p.1 (Fin.castAdd e p.2) q = 0 := by
  simp only [pcoef, Fin.addCases_left]
  rcases q with q | q
  · simpa using sum_bcoef hd hm q
  · simp

end Coefficients

/-- Flat bases of small coherence in dimension `N` give extremal dictionaries in dimension
`N + e`. -/
theorem attains_of_good {d m e N : ℕ} (hd : 2 ≤ d) (hm : 0 < m) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : 8 * 81 ^ (m + e) * δ * (d * m) ≤ 1) (hN : d * (m + e) ≤ N) (h : Good d δ (Fin N)) :
    Attains (N + e) d (1 / (((d : ℝ) - 1) * m)) := by
  classical
  obtain ⟨V, hV1, hV2, hV3⟩ := h
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < (d - 1) * m := mul_pos (by linarith) (by linarith)
  have hdm2 : (2 : ℝ) ≤ d * m := by nlinarith
  -- the sizes
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 2 * δ := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hε]; linarith
  have hsize : 2 * (81 ^ (m + e) * ε) ≤ 1 / (d * m) := by
    rw [le_div_iff₀ (by linarith), hε]
    have h1 : 0 ≤ (81 : ℝ) ^ (m + e) * δ * (d * m) := by positivity
    linarith [show 2 * ((81 : ℝ) ^ (m + e) * (2 * δ)) * (d * m) =
      4 * (81 ^ (m + e) * δ * (d * m)) by ring,
      show 8 * (81 : ℝ) ^ (m + e) * δ * (d * m) = 8 * (81 ^ (m + e) * δ * (d * m)) by ring]
  have hle : 1 / ((d : ℝ) * m) ≤ 1 / (((d : ℝ) - 1) * m) :=
    one_div_le_one_div_of_le hpos (by nlinarith)
  have hhalf : 1 / ((d : ℝ) * m) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hdm2
  -- the initial bases
  let W : Fin d → Fin N ⊕ Fin e → Fin N ⊕ Fin e → ℝ := fun l =>
    Sum.elim (fun i => Sum.elim (V l i) 0) fun y => Sum.elim 0 fun y' => if y = y' then 1 else 0
  let v : Fin d → Fin N ⊕ Fin e → EuclideanSpace ℝ (Fin N ⊕ Fin e) := fun l i =>
    WithLp.toLp 2 (W l i)
  have hvv : ∀ l l' i i', ⟪v l i, v l' i'⟫_ℝ = ∑ x, W l i x * W l' i' x := fun l l' i i' => by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun x _ => by simp [v, mul_comm]
  have hvo : ∀ l, Orthonormal ℝ (v l) := by
    intro l
    rw [orthonormal_iff_ite]
    intro i i'
    rw [hvv, Fintype.sum_sum_type]
    rcases i with i | i <;> rcases i' with i' | i'
    · simp [W, hV1]
    · simp [W]
    · simp [W]
    · simp [W]
  have hB0 : ∀ l, ∃ B : OrthonormalBasis (Fin N ⊕ Fin e) ℝ (EuclideanSpace ℝ (Fin N ⊕ Fin e)),
      ∀ i, B i = v l i := by
    intro l
    have h1 : Orthonormal ℝ ((Set.univ : Set (Fin N ⊕ Fin e)).domRestrict (v l)) :=
      (hvo l).comp (fun i : (Set.univ : Set (Fin N ⊕ Fin e)) => (i : Fin N ⊕ Fin e))
        Subtype.val_injective
    obtain ⟨B, hB⟩ := h1.exists_orthonormalBasis_extension_of_card_eq (by simp)
    exact ⟨B, fun i => hB i (Set.mem_univ i)⟩
  choose B0 hB0 using hB0
  -- the prescribed vectors
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le
    (α := (Fin d × Fin m) ⊕ (Fin d × Fin e)) (β := Fin N) (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← mul_add]
      exact hN)
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := Fin N) (by
    rw [Fintype.card_fin, Fintype.card_fin]
    nlinarith)
  let E : (Fin d × Fin m) ⊕ (Fin d × Fin e) → EuclideanSpace ℝ (Fin N ⊕ Fin e) := fun q =>
    EuclideanSpace.single (Sum.inl (x q)) 1
  have hE : Orthonormal ℝ E := by
    have h := (EuclideanSpace.basisFun (Fin N ⊕ Fin e) ℝ).orthonormal.comp
      (fun q => Sum.inl (x q)) fun i j h => x.injective (Sum.inl_injective h)
    have h2 : E = (EuclideanSpace.basisFun (Fin N ⊕ Fin e) ℝ) ∘ fun q => Sum.inl (x q) := by
      funext q
      simp [E]
    rw [h2]
    exact h
  let s : Fin d → Fin (m + e) → EuclideanSpace ℝ (Fin N ⊕ Fin e) := fun l j =>
    ∑ q, pcoef d m e l j q • E q
  have hss : ∀ l l' j j', ⟪s l j, s l' j'⟫_ℝ =
      ∑ q, pcoef d m e l j q * pcoef d m e l' j' q := by
    intro l l' j j'
    have := hE.inner_sum (pcoef d m e l j) (pcoef d m e l' j') Finset.univ
    simpa [s] using this
  have hso : ∀ l, Orthonormal ℝ (s l) := by
    intro l
    rw [orthonormal_iff_ite]
    intro j j'
    rw [hss]
    refine Fin.addCases (fun j => ?_) (fun y => ?_) j <;>
      refine Fin.addCases (fun j' => ?_) (fun y' => ?_) j'
    · rw [sum_pcoef_left hd hm, if_pos rfl]
      simp
    · rw [sum_pcoef_mixed, if_neg]
      simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
      omega
    · simp only [mul_comm (pcoef d m e l (Fin.natAdd m y) _)]
      rw [sum_pcoef_mixed, if_neg]
      simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
      omega
    · rw [sum_pcoef_right, if_pos rfl]
      simp
  have hcross : ∀ l l' j j', l ≠ l' → |⟪s l j, s l' j'⟫_ℝ| ≤ 1 / (((d : ℝ) - 1) * m) := by
    intro l l' j j' hl
    rw [hss]
    refine Fin.addCases (fun j => ?_) (fun y => ?_) j <;>
      refine Fin.addCases (fun j' => ?_) (fun y' => ?_) j'
    · rw [sum_pcoef_left hd hm, if_neg hl, abs_neg, abs_of_pos (by positivity)]
    · rw [sum_pcoef_mixed, abs_zero]
      positivity
    · simp only [mul_comm (pcoef d m e l (Fin.natAdd m y) _)]
      rw [sum_pcoef_mixed, abs_zero]
      positivity
    · rw [sum_pcoef_right, if_neg hl, abs_zero]
      positivity
  have hEv : ∀ q l i, |⟪E q, v l i⟫_ℝ| ≤ δ := by
    intro q l i
    have h1 : ⟪E q, v l i⟫_ℝ = W l i (Sum.inl (x q)) := by
      simp [E, v, EuclideanSpace.inner_single_left]
    rw [h1]
    rcases i with i | i
    · exact hV3 l i (x q)
    · simpa [W] using hδ0
  have hsv : ∀ l l' j i, |⟪s l' j, v l i⟫_ℝ| ≤ 2 * ε := by
    intro l l' j i
    simp only [s]
    rw [sum_inner]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ q, |⟪pcoef d m e l' j q • E q, v l i⟫_ℝ| ≤ |pcoef d m e l' j q| * δ := fun q => by
      rw [real_inner_smul_left, abs_mul]
      exact mul_le_mul_of_nonneg_left (hEv q l i) (abs_nonneg _)
    refine (Finset.sum_le_sum fun q _ => h1 q).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (sum_abs_pcoef hd hm l' j) hδ0).trans (le_of_eq ?_)
    rw [hε]
    ring
  let idx : Fin (m + e) → Fin N ⊕ Fin e :=
    Fin.addCases (fun j => Sum.inl (b j)) fun y => Sum.inr y
  have hidxl : ∀ j, idx (Fin.castAdd e j) = Sum.inl (b j) := fun j => Fin.addCases_left j
  have hidxr : ∀ y, idx (Fin.natAdd m y) = Sum.inr y := fun y => Fin.addCases_right y
  have hidx : Function.Injective idx := by
    intro j j'
    refine Fin.addCases (fun j => ?_) (fun y => ?_) j <;>
      refine Fin.addCases (fun j' => ?_) (fun y' => ?_) j'
    · rw [hidxl, hidxl]
      intro h
      rw [b.injective (Sum.inl_injective h)]
    · rw [hidxl, hidxr]
      intro h
      exact absurd h Sum.inl_ne_inr
    · rw [hidxl, hidxr]
      intro h
      exact absurd h Sum.inr_ne_inl
    · rw [hidxr, hidxr]
      intro h
      rw [Sum.inr_injective h]
  have hstage : Stage s B0 idx 0 ε := by
    refine ⟨fun l j hj => absurd hj (Nat.not_lt_zero _), fun l l' j i _ => ?_,
      fun l l' i i' hl hi hi' => ?_⟩
    · rw [hB0]
      exact hsv l l' j i
    · rcases i with i | i
      swap
      · exact absurd (hidxr i).symm (hi _)
      rcases i' with i' | i'
      swap
      · exact absurd (hidxr i').symm (hi' _)
      rw [hB0, hB0, hvv, Fintype.sum_sum_type]
      have h1 := hV2 l l' i i' hl
      simp only [W, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        add_zero]
      rw [hε]
      linarith
  obtain ⟨B, hB1, hB2, hB3⟩ := hstage.iterate hso hidx hε0 (by linarith) (m + e) le_rfl
  have hBs : ∀ l j, B l (idx j) = s l j := fun l j => hB1 l j j.2
  have hpm : 0 ≤ 81 ^ (m + e) * ε := by positivity
  have hbound : ∀ l l' i i', l ≠ l' → |⟪B l i, B l' i'⟫_ℝ| ≤ 1 / (((d : ℝ) - 1) * m) := by
    intro l l' i i' hl
    by_cases hi : ∃ j, i = idx j <;> by_cases hi' : ∃ j, i' = idx j
    · obtain ⟨j, rfl⟩ := hi
      obtain ⟨j', rfl⟩ := hi'
      rw [hBs, hBs]
      exact hcross _ _ _ _ hl
    · obtain ⟨j, rfl⟩ := hi
      rw [hBs]
      have := hB2 l' l j i' fun j' _ h => hi' ⟨j', h⟩
      linarith
    · obtain ⟨j', rfl⟩ := hi'
      rw [hBs, real_inner_comm]
      have := hB2 l l' j' i fun j _ h => hi ⟨j, h⟩
      linarith
    · have := hB3 l l' i i' hl (fun j h => hi ⟨j, h⟩) fun j h => hi' ⟨j, h⟩
      linarith
  -- the coordinates
  let T : EuclideanSpace ℝ (Fin N ⊕ Fin e) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N + e)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv
  let C : Fin d → OrthonormalBasis (Fin (N + e)) ℝ (EuclideanSpace ℝ (Fin (N + e))) := fun l =>
    ((B l).map T).reindex finSumFinEquiv
  have hC : ∀ l i, C l (finSumFinEquiv i) = T (B l i) := fun l i => by
    simp [C]
  have hCC : ∀ l l' i i', ⟪C l (finSumFinEquiv i), C l' (finSumFinEquiv i')⟫_ℝ =
      ⟪B l i, B l' i'⟫_ℝ := fun l l' i i' => by
    rw [hC, hC, LinearIsometryEquiv.inner_map_map]
  refine attains_of_blocks hd hm C (fun j => finSumFinEquiv (idx (Fin.castAdd e j)))
    (fun j j' h => Fin.castAdd_injective m e (hidx (finSumFinEquiv.injective h))) ?_ ?_
    fun l l' i i' hl => ?_
  · simp only [hC]
    have h1 : ∑ l, ∑ j : Fin m, B l (idx (Fin.castAdd e j)) = 0 := by
      simp only [hBs, s]
      rw [← Fintype.sum_prod_type' (f := fun l (j : Fin m) =>
        ∑ q, pcoef d m e l (Fin.castAdd e j) q • E q), Finset.sum_comm]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [← Finset.sum_smul, sum_pcoef hd hm, zero_smul]
    have h2 := congrArg T h1
    simpa only [map_sum, map_zero] using h2
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, finSumFinEquiv (idx (Fin.castAdd e ⟨0, hm⟩)),
      finSumFinEquiv (idx (Fin.castAdd e ⟨0, hm⟩)), by simp, ?_⟩
    rw [hCC, hBs, hBs, hss, sum_pcoef_left hd hm, if_neg (by simp), Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity)]
  · have := hbound l l' (finSumFinEquiv.symm i) (finSumFinEquiv.symm i') hl
    rw [← hCC] at this
    simpa using this

/-- Equality forces the coherence `1 / ((d - 1) m)` and the dimension at least `((d - 1) m) ^ 2`. -/
theorem sq_le_of_attains {n d : ℕ} (hd : 2 ≤ d) {μ : ℝ} (h : Attains n d μ) :
    ∃ m : ℕ, 0 < m ∧ μ = 1 / (((d : ℝ) - 1) * m) ∧ ((d - 1) * m) ^ 2 ≤ n := by
  obtain ⟨B, z, hz, hμ, heq⟩ := h
  obtain ⟨m, hm, -, hμm⟩ := exists_of_attains hd B hz hμ heq
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨c, -⟩ := hμ.1
  have hsum := (B ⟨0, by omega⟩).sum_sq_norm_inner_right (B ⟨1, by omega⟩ c.2)
  rw [(B ⟨1, by omega⟩).orthonormal.1, one_pow] at hsum
  have hle : ∀ i, ‖⟪B ⟨0, by omega⟩ i, B ⟨1, by omega⟩ c.2⟫_ℝ‖ ^ 2 ≤ μ ^ 2 := fun i =>
    pow_le_pow_left₀ (norm_nonneg _)
      (hμ.2 ⟨(⟨0, by omega⟩, i), (⟨1, by omega⟩, c.2), by simp, rfl⟩) 2
  have h1 : (1 : ℝ) ≤ n * μ ^ 2 := by
    rw [← hsum]
    refine (Finset.sum_le_sum fun i _ => hle i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (d - 1) * m := mul_pos (by linarith) (by linarith)
  rw [hμm, div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity), one_mul] at h1
  refine ⟨m, hm, hμm, ?_⟩
  have h3 : (((d - 1 : ℕ) : ℝ)) = d - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h4 : ((((d - 1) * m) ^ 2 : ℕ) : ℝ) ≤ n := by
    rw [Nat.cast_pow, Nat.cast_mul, h3]
    exact h1
  exact_mod_cast h4

/-- Extremal spark in all large dimensions. -/
theorem main : Statement := by
  intro d hd
  refine ⟨fun m hm => ?_, fun n μ h => sq_le_of_attains hd h⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (8 * 81 ^ (m + 1) * (d * m)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_good d hδ0
  refine ⟨2 * (N₀ + d * (m + 1)) + 2, fun n hn => ?_⟩
  have hn2 : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  have hgood := hN₀ (n / 2) (by omega)
  have he : n % 2 ≤ 1 := by omega
  rw [hn2]
  refine attains_of_good hd hm hδ0.le ?_ ?_ hgood
  · have h1 : 8 * 81 ^ (m + 1) * δ * (d * m) = 1 := by
      rw [hδ]
      field_simp
    rw [← h1]
    have h2 : (81 : ℝ) ^ (m + n % 2) ≤ 81 ^ (m + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 0 ≤ 8 * δ * (d * m) := by positivity
    nlinarith
  · have h1 : d * (m + n % 2) ≤ d * (m + 1) := Nat.mul_le_mul_left _ (by omega)
    omega

end BasesDim
