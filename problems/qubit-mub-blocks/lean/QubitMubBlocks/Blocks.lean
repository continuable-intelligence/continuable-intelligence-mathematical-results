import QubitMubBlocks.Correction

/-!
# Block-diagonal pairs

If the overlap matrix of a pair is block diagonal, the corrections of the blocks, carried to the
subspaces of the blocks by the isometries `V = (a_i)_{i ∈ block}`, assemble to a correction of the
pair. A block of size at most three has a correction by `hasCorrection_of_le_three`.
-/

set_option autoImplicit false

open Matrix Complex ComplexConjugate QubitMub
open scoped ComplexOrder InnerProductSpace

namespace QubitMubBlocks

variable {d : ℕ}

theorem coord_basisFun {m : ℕ} (x : Fin m → ℂ) (p : Fin m) :
    coord (EuclideanSpace.basisFun (Fin m) ℂ) x p = x p := by
  have h : coord (EuclideanSpace.basisFun (Fin m) ℂ) x p =
      ⟪EuclideanSpace.basisFun (Fin m) ℂ p, WithLp.toLp 2 x⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [h, EuclideanSpace.basisFun_inner]

/-- The columns of the overlap matrix are orthonormal. -/
theorem sum_conj_overlap_mul (a b : Bases d) (j j' : Fin d) :
    ∑ i, conj (overlap a b i j) * overlap a b i j' = if j = j' then 1 else 0 := by
  rw [← coord_self b j j', coord_change a b]
  rfl

/-- The block of the overlap matrix on the indices `e p` is the overlap matrix of the standard
basis of `ℂ^m` and another basis, when the columns `e q` vanish outside the block. -/
theorem exists_block_pair {m : ℕ} (a b : Bases d) (e : Fin m → Fin d)
    (he : Function.Injective e) (hz : ∀ i q, i ∉ Set.range e → overlap a b i (e q) = 0) :
    ∃ b' : Bases m, ∀ p q,
      overlap (EuclideanSpace.basisFun (Fin m) ℂ) b' p q = overlap a b (e p) (e q) := by
  set v : Fin m → EuclideanSpace ℂ (Fin m) :=
    fun q => WithLp.toLp 2 fun p => overlap a b (e p) (e q) with hv
  have hsum : ∀ q q', ∑ p, conj (overlap a b (e p) (e q)) * overlap a b (e p) (e q') =
      if q = q' then 1 else 0 := by
    intro q q'
    rw [Fintype.sum_of_injective e he _ (fun i => conj (overlap a b i (e q)) * overlap a b i (e q'))
      (fun i hi => by rw [hz i q' hi, mul_zero]) (fun p => rfl), sum_conj_overlap_mul]
    simp [he.eq_iff]
  have ho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro q q'
    rw [hv, EuclideanSpace.inner_toLp_toLp, ← hsum q q']
    simp only [dotProduct, Pi.star_apply, star_def]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  obtain ⟨b', hb'⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin m)) (ι := Fin m) (by simp) (v := v) (s := Set.univ)
    (ho.comp _ Subtype.val_injective)
  refine ⟨b', fun p q => ?_⟩
  rw [overlap_eq_inner, hb' q (Set.mem_univ q), EuclideanSpace.basisFun_inner]

/-- The form of `V K Vᴴ` at `x` is the form of `K` at `Vᴴ x`. -/
theorem form_conj {m : ℕ} (V : Matrix (Fin d) (Fin m) ℂ) (K : Matrix (Fin m) (Fin m) ℂ)
    (x : Fin d → ℂ) :
    star x ⬝ᵥ ((V * K * Vᴴ) *ᵥ x) = star (Vᴴ *ᵥ x) ⬝ᵥ (K *ᵥ (Vᴴ *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec,
    conjTranspose_conjTranspose]

/-- A block of at most three indices, closed for the overlaps, has a correction supported on it. -/
theorem block_correction (a b : Bases d) (F : Finset (Fin d)) (hF : F.card ≤ 3)
    (hz : ∀ i j, i ∉ F → j ∈ F → overlap a b i j = 0) :
    ∃ M : Fin d → Fin d → Matrix (Fin d) (Fin d) ℂ, (∀ i j, (M i j).IsHermitian) ∧
      (∀ i ∈ F, ∑ j, M i j = 0) ∧ (∀ j ∈ F, ∑ i, M i j = 0) ∧
      (∀ i j, ¬(i ∈ F ∧ j ∈ F) → M i j = 0) ∧
      ∀ i ∈ F, ∀ j ∈ F, ∀ x, 0 ≤ normSq (coord a x i) + normSq (coord b x j) +
        2 * √2 * (conj (coord a x i) * overlap a b i j * coord b x j).re +
        (star x ⬝ᵥ (M i j *ᵥ x)).re := by
  classical
  set e := F.orderEmbOfFin rfl with he_def
  have he : Function.Injective e := e.injective
  have hmem : ∀ i, i ∈ Set.range e ↔ i ∈ F := fun i => by
    rw [he_def, F.range_orderEmbOfFin rfl]
    rfl
  have heF : ∀ p, e p ∈ F := F.orderEmbOfFin_mem rfl
  obtain ⟨b', hb'⟩ := exists_block_pair a b e he fun i q hi =>
    hz i (e q) (fun h => hi ((hmem i).2 h)) (heF q)
  obtain ⟨N, hN, hr, hc, hpos⟩ :=
    hasCorrection_of_le_three hF (EuclideanSpace.basisFun (Fin F.card) ℂ) b'
  set V : Matrix (Fin d) (Fin F.card) ℂ := fun k p => (a (e p)).ofLp k with hV
  have hVx : ∀ x : Fin d → ℂ, Vᴴ *ᵥ x = fun p => coord a x (e p) := by
    intro x
    ext p
    simp only [mulVec, dotProduct, hV, coord, Pi.star_apply]
    rfl
  set M : Fin d → Fin d → Matrix (Fin d) (Fin d) ℂ := fun i j =>
    if h : i ∈ Set.range e ∧ j ∈ Set.range e then V * N h.1.choose h.2.choose * Vᴴ else 0
    with hMdef
  have hch : ∀ p (h : e p ∈ Set.range e), h.choose = p := fun p h => he h.choose_spec
  have hM : ∀ p q, M (e p) (e q) = V * N p q * Vᴴ := by
    intro p q
    rw [hMdef]
    dsimp only
    rw [dif_pos ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩, hch, hch]
  have hM0 : ∀ i j, ¬(i ∈ F ∧ j ∈ F) → M i j = 0 := by
    intro i j h
    rw [hMdef]
    dsimp only
    rw [dif_neg]
    rwa [hmem, hmem]
  have hcoord : ∀ x q, coord b x (e q) =
      coord b' (fun p => coord a x (e p)) q := by
    intro x q
    rw [coord_change a b x (e q), coord_change (EuclideanSpace.basisFun (Fin F.card) ℂ) b']
    refine (Fintype.sum_of_injective e he _ _ (fun i hi => ?_) (fun p => ?_)).symm
    · rw [hz i (e q) (fun h => hi ((hmem i).2 h)) (heF q), map_zero, zero_mul]
    · rw [hb', coord_basisFun]
  refine ⟨M, fun i j => ?_, fun i hi => ?_, fun j hj => ?_, hM0, fun i hi j hj x => ?_⟩
  · rw [hMdef]
    dsimp only
    split_ifs
    · exact isHermitian_mul_mul_conjTranspose V (hN _ _)
    · exact isHermitian_zero
  · obtain ⟨p, rfl⟩ := (hmem i).2 hi
    rw [← Fintype.sum_of_injective e he (fun q => M (e p) (e q)) (fun j => M (e p) j)
      (fun j hj => hM0 _ _ fun h => hj ((hmem j).2 h.2)) (fun q => rfl)]
    simp_rw [hM]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hr, Matrix.mul_zero, Matrix.zero_mul]
  · obtain ⟨q, rfl⟩ := (hmem j).2 hj
    rw [← Fintype.sum_of_injective e he (fun p => M (e p) (e q)) (fun i => M i (e q))
      (fun i hi => hM0 _ _ fun h => hi ((hmem i).2 h.1)) (fun p => rfl)]
    simp_rw [hM]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hc, Matrix.mul_zero, Matrix.zero_mul]
  · obtain ⟨p, rfl⟩ := (hmem i).2 hi
    obtain ⟨q, rfl⟩ := (hmem j).2 hj
    have h := hpos p q (fun p => coord a x (e p))
    rw [coord_basisFun, hb', ← hcoord] at h
    rw [hM, form_conj, hVx]
    exact h

/-- Every dimension: a pair whose overlap matrix is block diagonal for a labelling `blk` of the
indices, with at most three indices per block, is jointly measurable at the number of Eq. (80). -/
theorem jointlyMeasurable_of_blocks (hd : 0 < d) (a b : Bases d) (blk : Fin d → ℕ)
    (hcard : ∀ k, (Finset.univ.filter fun i => blk i = k).card ≤ 3)
    (hz : ∀ i j, blk i ≠ blk j → overlap a b i j = 0) :
    JointlyMeasurable (depolarise (qMUBValue d) (measurement a))
      (depolarise (qMUBValue d) (measurement b)) := by
  classical
  have hloc := fun k => block_correction a b (Finset.univ.filter fun i => blk i = k) (hcard k)
    fun i j hi hj => hz i j (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      rw [hj]
      exact hi)
  choose M hH hr hc hzero hpos using hloc
  have hin : ∀ i k, i ∈ Finset.univ.filter (fun i => blk i = k) ↔ blk i = k := fun i k => by
    simp
  have hsame : ∀ i j, M (blk i) i j = M (blk j) i j := by
    intro i j
    by_cases h : blk i = blk j
    · rw [h]
    · rw [hzero (blk i) i j (by rw [hin, hin]; exact fun h' => h h'.2.symm),
        hzero (blk j) i j (by rw [hin, hin]; exact fun h' => h h'.1)]
  refine jointlyMeasurable_of_correction hd a b (fun i j => M (blk i) i j) (fun i j => hH _ i j)
    (fun i => hr (blk i) i ((hin i _).2 rfl)) (fun j => ?_) (fun i j x => ?_)
  · simp_rw [hsame _ j]
    exact hc (blk j) j ((hin j _).2 rfl)
  · by_cases h : blk i = blk j
    · exact hpos (blk i) i ((hin i _).2 rfl) j ((hin j _).2 h.symm) x
    · rw [hz i j h, hzero (blk i) i j (by rw [hin, hin]; exact fun h' => h h'.2.symm),
        zero_mulVec]
      simp only [mul_zero, zero_mul, zero_re, dotProduct_zero, add_zero]
      linarith [normSq_nonneg (coord a x i), normSq_nonneg (coord b x j)]

end QubitMubBlocks
