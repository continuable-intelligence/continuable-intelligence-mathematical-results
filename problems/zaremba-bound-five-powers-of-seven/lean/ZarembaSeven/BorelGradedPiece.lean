import ZarembaSeven.CongruenceGradedPieces

set_option autoImplicit false

namespace ZarembaSeven

open scoped MatrixGroups Matrix

/-! Two-dimensional graded pieces closed under the bracket are Borel subalgebras.

For a field F with 2 ≠ 0, let W be a two-dimensional space of traceless 2 × 2 matrices closed
under X Y - Y X. For a basis X, Y of W the bracket Z = X Y - Y X lies in W and is nonzero, since
commuting traceless matrices are proportional (exists_smul_add_smul_eq_zero_of_commute). The trace
form vanishes on W × Z by cyclicity (trace_mul_commutator_left, trace_mul_commutator_right), so
Z Z = 0 and det Z = 0. A nonzero column ξ of Z spans the kernel of Z; every V in W maps ξ to a
multiple of ξ, because det [Z e_j, V Z e_j] is a combination of tr (V Z) and det Z
(cross_column_mulVec); some element of W has a nonzero eigenvalue on ξ, and every traceless matrix
with eigenvector ξ lies in W (exists_borel_line_of_finrank_two): W is the stabiliser of the line
of ξ.

For a subgroup H of SL(2, ℤ / 7 ^ (a + 1)) whose graded pieces equal one set W of 49 elements on
the levels p ≤ j ≤ q with 2 p ≤ q, the bracket of the levels p and p lands in the level 2 p, so W
is such a space; W is the stabiliser of a line ξ of (ℤ / 7) ², it contains an element with a
nonzero eigenvalue on ξ, and the reduction of H modulo 7 fixes the line of ξ
(exists_borel_line_of_gradedPiece_window). -/

section BorelGradedPiece

variable {F : Type*} [Field F]

/-- tr (X (X Y - Y X)) = 0. -/
theorem trace_mul_commutator_left (X Y : Matrix (Fin 2) (Fin 2) F) :
    (X * (X * Y - Y * X)).trace = 0 := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply]
  ring

/-- tr (Y (X Y - Y X)) = 0. -/
theorem trace_mul_commutator_right (X Y : Matrix (Fin 2) (Fin 2) F) :
    (Y * (X * Y - Y * X)).trace = 0 := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply]
  ring

/-- A traceless 2 × 2 matrix has X 1 1 = - X 0 0. -/
theorem entry_one_one_of_trace_eq_zero (X : Matrix (Fin 2) (Fin 2) F) (h : X.trace = 0) :
    X 1 1 = -X 0 0 := by
  rw [Matrix.trace_fin_two] at h
  linear_combination h

/-- If v ≠ 0 and v₀ w₁ - v₁ w₀ = 0, then w is a multiple of v. -/
theorem exists_eq_smul_of_cross_eq_zero (v w : Fin 2 → F) (hv : v ≠ 0)
    (h : v 0 * w 1 - v 1 * w 0 = 0) : ∃ μ : F, w = μ • v := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1
      apply hv
      funext i
      fin_cases i
      · exact h0
      · exact h1
    have hw0 : w 0 = 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h1
    refine ⟨w 1 / v 1, ?_⟩
    funext i
    fin_cases i
    · simp [hw0, h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
  · refine ⟨w 0 / v 0, ?_⟩
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
      field_simp
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h

/-- Commuting traceless matrices are proportional: if X ≠ 0, X Y = Y X and X, Y are traceless,
then s X + t Y = 0 for some s and some t ≠ 0. -/
theorem exists_smul_add_smul_eq_zero_of_commute (h2 : (2 : F) ≠ 0)
    (X Y : Matrix (Fin 2) (Fin 2) F) (hX : X.trace = 0) (hY : Y.trace = 0) (hX0 : X ≠ 0)
    (hXY : X * Y - Y * X = 0) : ∃ s t : F, t ≠ 0 ∧ s • X + t • Y = 0 := by
  have hx := entry_one_one_of_trace_eq_zero X hX
  have hy := entry_one_one_of_trace_eq_zero Y hY
  have e00 := congrFun (congrFun hXY 0) 0
  have e01 := congrFun (congrFun hXY 0) 1
  have e10 := congrFun (congrFun hXY 1) 0
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply, hx,
    hy] at e00 e01 e10
  have m01 : X 0 0 * Y 0 1 - X 0 1 * Y 0 0 = 0 := by
    have h : (2 : F) * (X 0 0 * Y 0 1 - X 0 1 * Y 0 0) = 0 := by linear_combination e01
    exact (mul_eq_zero.mp h).resolve_left h2
  have m10 : X 1 0 * Y 0 0 - X 0 0 * Y 1 0 = 0 := by
    have h : (2 : F) * (X 1 0 * Y 0 0 - X 0 0 * Y 1 0) = 0 := by linear_combination e10
    exact (mul_eq_zero.mp h).resolve_left h2
  have m11 : X 0 1 * Y 1 0 - X 1 0 * Y 0 1 = 0 := by linear_combination e00
  have ent : ∀ s t : F, s * X 0 0 + t * Y 0 0 = 0 → s * X 0 1 + t * Y 0 1 = 0 →
      s * X 1 0 + t * Y 1 0 = 0 → s • X + t • Y = 0 := by
    intro s t h00 h01 h10
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using h00
    · simpa using h01
    · simpa using h10
    · simp only [Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply, hx, hy]
      linear_combination -h00
  by_cases a0 : X 0 0 = 0
  · by_cases a1 : X 0 1 = 0
    · by_cases a2 : X 1 0 = 0
      · exfalso
        apply hX0
        ext i j
        fin_cases i <;> fin_cases j
        · simpa using a0
        · simpa using a1
        · simpa using a2
        · simp [hx, a0]
      · exact ⟨Y 1 0, -X 1 0, neg_ne_zero.mpr a2,
          ent _ _ (by linear_combination -m10) (by linear_combination m11)
            (by ring)⟩
    · exact ⟨Y 0 1, -X 0 1, neg_ne_zero.mpr a1,
        ent _ _ (by linear_combination m01) (by ring) (by linear_combination -m11)⟩
  · exact ⟨Y 0 0, -X 0 0, neg_ne_zero.mpr a0,
      ent _ _ (by ring) (by linear_combination -m01) (by linear_combination m10)⟩

/-- For a traceless Z, tr (Z Z) = 0 and 2 ≠ 0 give Z Z = 0 and det Z = 0. -/
theorem mul_self_eq_zero_of_trace_mul_self (h2 : (2 : F) ≠ 0) (Z : Matrix (Fin 2) (Fin 2) F)
    (hZ : Z.trace = 0) (hZZ : (Z * Z).trace = 0) : Z * Z = 0 ∧ Z.det = 0 := by
  have hz := entry_one_one_of_trace_eq_zero Z hZ
  have e : Z 0 0 * Z 0 0 + Z 0 1 * Z 1 0 = 0 := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hz] at hZZ
    have h : (2 : F) * (Z 0 0 * Z 0 0 + Z 0 1 * Z 1 0) = 0 := by linear_combination hZZ
    exact (mul_eq_zero.mp h).resolve_left h2
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
      linear_combination e
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.zero_apply, hz]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.zero_apply, hz]
      ring
    · simp only [Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply, hz]
      linear_combination e
  · rw [Matrix.det_fin_two, hz]
    linear_combination -e

/-- For traceless V and Z, det [Z e_j, V Z e_j] is a combination of tr (V Z) and det Z. -/
theorem cross_column_mulVec (V Z : Matrix (Fin 2) (Fin 2) F) (hV : V.trace = 0)
    (hZ : Z.trace = 0) (j : Fin 2) : ∃ α β : F,
      Z 0 j * (V *ᵥ fun i => Z i j) 1 - Z 1 j * (V *ᵥ fun i => Z i j) 0 =
        α * (V * Z).trace + β * Z.det := by
  have hv := entry_one_one_of_trace_eq_zero V hV
  have hz := entry_one_one_of_trace_eq_zero Z hZ
  fin_cases j
  · refine ⟨-Z 1 0, -V 1 0, ?_⟩
    simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.det_fin_two, Matrix.mul_apply, hv, hz]
    ring
  · refine ⟨Z 0 1, V 0 1, ?_⟩
    simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.det_fin_two, Matrix.mul_apply, hv, hz]
    ring

/-- For a traceless Z, det [Z e_j, w] is ± one coordinate of Z w. -/
theorem cross_column_eq_mulVec (Z : Matrix (Fin 2) (Fin 2) F) (hZ : Z.trace = 0) (j : Fin 2)
    (w : Fin 2 → F) : ∃ k : Fin 2, ∃ ε : F, Z 0 j * w 1 - Z 1 j * w 0 = ε * (Z *ᵥ w) k := by
  have hz := entry_one_one_of_trace_eq_zero Z hZ
  fin_cases j
  · refine ⟨1, -1, ?_⟩
    simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz]
    ring
  · refine ⟨0, 1, ?_⟩
    simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz]
    ring

/-- The nilpotent matrix with kernel and image the line of v. -/
def lineNilpotent (v : Fin 2 → F) : Matrix (Fin 2) (Fin 2) F :=
  !![v 0 * v 1, -(v 0 ^ 2); v 1 ^ 2, -(v 0 * v 1)]

/-- A traceless matrix killing v ≠ 0 is a multiple of lineNilpotent v. -/
theorem eq_smul_lineNilpotent (v : Fin 2 → F) (hv : v ≠ 0) (N : Matrix (Fin 2) (Fin 2) F)
    (hN : N.trace = 0) (h : N *ᵥ v = 0) : ∃ κ : F, N = κ • lineNilpotent v := by
  have hn := entry_one_one_of_trace_eq_zero N hN
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply, hn] at h0 h1
  by_cases a0 : v 0 = 0
  · have b1 : v 1 ≠ 0 := by
      intro b1
      apply hv
      funext i
      fin_cases i
      · exact a0
      · exact b1
    rw [a0, mul_zero, zero_add] at h0
    rw [a0, mul_zero, zero_add] at h1
    have n01 : N 0 1 = 0 := (mul_eq_zero.mp h0).resolve_right b1
    have n00 : N 0 0 = 0 := by
      have h1' : N 0 0 * v 1 = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp h1').resolve_right b1
    refine ⟨N 1 0 / v 1 ^ 2, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp [lineNilpotent, n00, a0]
    · simp [lineNilpotent, n01, a0]
    · simp only [lineNilpotent, Fin.mk_one, Fin.zero_eta, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      field_simp
    · simp [lineNilpotent, hn, n00, a0]
  · refine ⟨-N 0 1 / v 0 ^ 2, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [lineNilpotent, Fin.zero_eta, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one]
      field_simp
      linear_combination h0
    · simp only [lineNilpotent, Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      field_simp
    · simp only [lineNilpotent, Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      field_simp
      linear_combination v 0 * h1 + v 1 * h0
    · simp only [lineNilpotent, Fin.mk_one, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, hn]
      field_simp
      linear_combination -h0

/-- The conclusions of exists_borel_line_of_finrank_two for a nonzero column of the bracket. -/
theorem borel_line_of_column (W : Submodule F (Matrix (Fin 2) (Fin 2) F))
    (htr : ∀ X ∈ W, X.trace = 0) (X Y Z : Matrix (Fin 2) (Fin 2) F) (hXW : X ∈ W) (hYW : Y ∈ W)
    (hZ : X * Y - Y * X = Z) (hZ0 : Z ≠ 0) (hZZ : Z * Z = 0) (hdet : Z.det = 0)
    (horth : ∀ V ∈ W, (V * Z).trace = 0) (hZW : Z ∈ W) (j : Fin 2)
    (hv : (fun i => Z i j) ≠ 0) :
    ∃ v : Fin 2 → F, v ≠ 0 ∧ (∃ Z' ∈ W, Z' * Z' = 0 ∧ ∀ w, Z' *ᵥ w = 0 ↔ ∃ μ : F, w = μ • v) ∧
      (∃ X₀ ∈ W, ∃ c : F, c ≠ 0 ∧ X₀ *ᵥ v = c • v) ∧
      ∀ X', X' ∈ W ↔ X'.trace = 0 ∧ ∃ c : F, X' *ᵥ v = c • v := by
  have hZtr : Z.trace = 0 := htr Z hZW
  have hZv : Z *ᵥ (fun i => Z i j) = 0 := by
    funext k
    have h := congrFun (congrFun hZZ k) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  have hker : ∀ w, Z *ᵥ w = 0 ↔ ∃ μ : F, w = μ • (fun i => Z i j) := by
    intro w
    constructor
    · intro hw
      obtain ⟨k, ε, hk⟩ := cross_column_eq_mulVec Z hZtr j w
      apply exists_eq_smul_of_cross_eq_zero _ w hv
      show Z 0 j * w 1 - Z 1 j * w 0 = 0
      rw [hk, hw, Pi.zero_apply, mul_zero]
    · rintro ⟨μ, rfl⟩
      rw [Matrix.mulVec_smul, hZv, smul_zero]
  have hstab : ∀ V ∈ W, ∃ c : F, V *ᵥ (fun i => Z i j) = c • (fun i => Z i j) := by
    intro V hV
    obtain ⟨α, β, hαβ⟩ := cross_column_mulVec V Z (htr V hV) hZtr j
    apply exists_eq_smul_of_cross_eq_zero _ _ hv
    show Z 0 j * (V *ᵥ fun i => Z i j) 1 - Z 1 j * (V *ᵥ fun i => Z i j) 0 = 0
    rw [hαβ, horth V hV, hdet, mul_zero, mul_zero, add_zero]
  generalize hvdef : (fun i => Z i j) = v at hv hZv hker hstab
  have hN : ∀ V ∈ W, V *ᵥ v = 0 → ∃ κ : F, V = κ • lineNilpotent v :=
    fun V hV h => eq_smul_lineNilpotent v hv V (htr V hV) h
  obtain ⟨cX, hcX⟩ := hstab X hXW
  obtain ⟨cY, hcY⟩ := hstab Y hYW
  have htoral : ∃ X₀ ∈ W, ∃ c : F, c ≠ 0 ∧ X₀ *ᵥ v = c • v := by
    by_cases hx : cX = 0
    · by_cases hy : cY = 0
      · exfalso
        obtain ⟨κ₁, h₁⟩ := hN X hXW (by rw [hcX, hx, zero_smul])
        obtain ⟨κ₂, h₂⟩ := hN Y hYW (by rw [hcY, hy, zero_smul])
        apply hZ0
        rw [← hZ, h₁, h₂]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm κ₁ κ₂, sub_self]
      · exact ⟨Y, hYW, cY, hy, hcY⟩
    · exact ⟨X, hXW, cX, hx, hcX⟩
  obtain ⟨X₀, hX₀W, c₀, hc₀, hX₀v⟩ := htoral
  obtain ⟨κZ, hκZ⟩ := hN Z hZW hZv
  have hκZ0 : κZ ≠ 0 := by
    intro h0
    apply hZ0
    rw [hκZ, h0, zero_smul]
  have hNW : lineNilpotent v ∈ W := by
    have h : κZ⁻¹ • Z = lineNilpotent v :=
      (congrArg (κZ⁻¹ • ·) hκZ).trans (by rw [smul_smul, inv_mul_cancel₀ hκZ0, one_smul])
    rw [← h]
    exact W.smul_mem _ hZW
  refine ⟨v, hv, ⟨Z, hZW, hZZ, hker⟩, ⟨X₀, hX₀W, c₀, hc₀, hX₀v⟩, ?_⟩
  intro X'
  constructor
  · intro hX'
    exact ⟨htr X' hX', hstab X' hX'⟩
  · rintro ⟨htr', c, hc⟩
    obtain ⟨κ, hκ⟩ := eq_smul_lineNilpotent v hv (X' - (c / c₀) • X₀)
      (by rw [Matrix.trace_sub, Matrix.trace_smul, htr', htr X₀ hX₀W, smul_zero, sub_zero])
      (by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hX₀v, hc, smul_smul,
        div_mul_cancel₀ c hc₀, sub_self])
    have hX' : X' = (c / c₀) • X₀ + κ • lineNilpotent v := by
      rw [← hκ]
      abel
    rw [hX']
    exact W.add_mem (W.smul_mem _ hX₀W) (W.smul_mem _ hNW)

/-- A two-dimensional space W of traceless 2 × 2 matrices over a field with 2 ≠ 0, closed under
X Y - Y X, is the stabiliser of a line: there is v ≠ 0 such that W is the set of traceless
matrices with eigenvector v. W contains a nilpotent Z with kernel the line of v and an element
with a nonzero eigenvalue on v. -/
theorem exists_borel_line_of_finrank_two (h2 : (2 : F) ≠ 0)
    (W : Submodule F (Matrix (Fin 2) (Fin 2) F)) (hW : Module.finrank F W = 2)
    (htr : ∀ X ∈ W, X.trace = 0) (hbr : ∀ X ∈ W, ∀ Y ∈ W, X * Y - Y * X ∈ W) :
    ∃ v : Fin 2 → F, v ≠ 0 ∧ (∃ Z ∈ W, Z * Z = 0 ∧ ∀ w, Z *ᵥ w = 0 ↔ ∃ μ : F, w = μ • v) ∧
      (∃ X₀ ∈ W, ∃ c : F, c ≠ 0 ∧ X₀ *ᵥ v = c • v) ∧
      ∀ X', X' ∈ W ↔ X'.trace = 0 ∧ ∃ c : F, X' *ᵥ v = c • v := by
  have : Module.Finite F W := Module.finite_of_finrank_pos (by rw [hW]; norm_num)
  let b := Module.finBasisOfFinrankEq F W hW
  have hXW : ((b 0 : W) : Matrix (Fin 2) (Fin 2) F) ∈ W := (b 0).2
  have hYW : ((b 1 : W) : Matrix (Fin 2) (Fin 2) F) ∈ W := (b 1).2
  have hspan : ∀ V ∈ W, ∃ s t : F, V = s • ((b 0 : W) : Matrix (Fin 2) (Fin 2) F) +
      t • ((b 1 : W) : Matrix (Fin 2) (Fin 2) F) := by
    intro V hV
    refine ⟨b.repr ⟨V, hV⟩ 0, b.repr ⟨V, hV⟩ 1, ?_⟩
    have h := b.sum_repr ⟨V, hV⟩
    rw [Fin.sum_univ_two] at h
    have h' := congrArg Subtype.val h
    simp only [Submodule.coe_add, Submodule.coe_smul] at h'
    exact h'.symm
  have hindep : ∀ s t : F, s • ((b 0 : W) : Matrix (Fin 2) (Fin 2) F) +
      t • ((b 1 : W) : Matrix (Fin 2) (Fin 2) F) = 0 → s = 0 ∧ t = 0 := by
    intro s t hst
    have h := Fintype.linearIndependent_iff.mp b.linearIndependent ![s, t] (by
      apply Subtype.ext
      simpa [Fin.sum_univ_two] using hst)
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  generalize ((b 0 : W) : Matrix (Fin 2) (Fin 2) F) = X at hXW hspan hindep
  generalize ((b 1 : W) : Matrix (Fin 2) (Fin 2) F) = Y at hYW hspan hindep
  have hX0 : X ≠ 0 := by
    intro h
    have h1 := (hindep 1 0 (by rw [h, smul_zero, zero_smul, add_zero])).1
    exact one_ne_zero h1
  have hZW := hbr X hXW Y hYW
  have hZ0 : X * Y - Y * X ≠ 0 := by
    intro h
    obtain ⟨s, t, ht, hst⟩ :=
      exists_smul_add_smul_eq_zero_of_commute h2 X Y (htr X hXW) (htr Y hYW) hX0 h
    exact ht (hindep s t hst).2
  have horth : ∀ V ∈ W, (V * (X * Y - Y * X)).trace = 0 := by
    intro V hV
    obtain ⟨s, t, rfl⟩ := hspan V hV
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, trace_mul_commutator_left, trace_mul_commutator_right, smul_zero,
      smul_zero, add_zero]
  obtain ⟨hZZ, hdet⟩ :=
    mul_self_eq_zero_of_trace_mul_self h2 _ (htr _ hZW) (horth _ hZW)
  by_cases hc : (fun i => (X * Y - Y * X) i 0) = 0
  · refine borel_line_of_column W htr X Y _ hXW hYW rfl hZ0 hZZ hdet horth hZW 1 ?_
    intro h1
    apply hZ0
    ext i k
    fin_cases k
    · exact congrFun hc i
    · exact congrFun h1 i
  · exact borel_line_of_column W htr X Y _ hXW hYW rfl hZ0 hZZ hdet horth hZW 0 hc

/-- A window of graded pieces of one size 49 with 2 p ≤ q is a Borel subalgebra fixed modulo 7.
If gradedPiece a j H = W for p ≤ j ≤ q with 1 ≤ p, 2 p ≤ q < a + 1 and W has 49 elements, then
W is the set of traceless matrices over ℤ / 7 with eigenvector v for some v ≠ 0, some element of
W has a nonzero eigenvalue on v, and the reduction modulo 7 of every element of H maps v to a
multiple of v. -/
theorem exists_borel_line_of_gradedPiece_window (a p q : ℕ) (hp : 1 ≤ p) (hpq : 2 * p ≤ q)
    (hqa : q < a + 1) (H : Subgroup SL(2, ZMod (7 ^ (a + 1))))
    (W : Set (Matrix (Fin 2) (Fin 2) (ZMod 7)))
    (hW : ∀ j, p ≤ j → j ≤ q → gradedPiece a j H = W) (hcard : Nat.card W = 49) :
    ∃ v : Fin 2 → ZMod 7, v ≠ 0 ∧
      (∀ X, X ∈ W ↔ X.trace = 0 ∧ ∃ c : ZMod 7, X *ᵥ v = c • v) ∧
      (∃ X ∈ W, ∃ c : ZMod 7, c ≠ 0 ∧ X *ᵥ v = c • v) ∧
      ∀ h ∈ H, ∃ μ : ZMod 7,
        (Matrix.SpecialLinearGroup.map (residueSeven a) h :
          Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ v = μ • v := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hpa : p < a + 1 := by omega
  have hWp : gradedPiece a p H = W := hW p le_rfl (by omega)
  have hW2 : gradedPiece a (p + p) H = W := hW (p + p) (by omega) (by omega)
  have hmem : ∀ X, X ∈ AddSubgroup.toZModSubmodule 7 (gradedAddSubgroup a p hp hpa H) ↔
      X ∈ W := by
    intro X
    rw [AddSubgroup.mem_toZModSubmodule, ← hWp]
    exact Iff.rfl
  have hrank : Module.finrank (ZMod 7)
      (AddSubgroup.toZModSubmodule 7 (gradedAddSubgroup a p hp hpa H)) = 2 := by
    have h := card_gradedPiece_eq_pow_finrank a p hp hpa H
    rw [hWp, hcard] at h
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 7)
      (h.symm.trans (by norm_num : (49 : ℕ) = 7 ^ 2))
  have htr : ∀ X ∈ AddSubgroup.toZModSubmodule 7 (gradedAddSubgroup a p hp hpa H),
      X.trace = 0 := by
    intro X hX
    rw [hmem, ← hWp] at hX
    exact trace_eq_zero_of_mem_gradedPiece a p hp hpa H X hX
  have hbr : ∀ X ∈ AddSubgroup.toZModSubmodule 7 (gradedAddSubgroup a p hp hpa H),
      ∀ Y ∈ AddSubgroup.toZModSubmodule 7 (gradedAddSubgroup a p hp hpa H),
      X * Y - Y * X ∈ AddSubgroup.toZModSubmodule 7 (gradedAddSubgroup a p hp hpa H) := by
    intro X hX Y hY
    rw [hmem, ← hWp] at hX hY
    rw [hmem, ← hW2]
    exact commutator_mem_gradedPiece a p p hp hp (by omega) H X Y hX hY
  have h2 : (2 : ZMod 7) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod 7) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    norm_num at h'
  obtain ⟨v, hv0, ⟨Z, hZS, hZZ, hker⟩, ⟨X₀, hX₀S, c₀, hc₀, hX₀v⟩, hiff⟩ :=
    exists_borel_line_of_finrank_two h2 _ hrank htr hbr
  refine ⟨v, hv0, fun X => (hmem X).symm.trans (hiff X), ⟨X₀, (hmem X₀).mp hX₀S, c₀, hc₀, hX₀v⟩,
    ?_⟩
  intro h hh
  have hZp : Z ∈ gradedPiece a p H := by
    rw [hWp]
    exact (hmem Z).mp hZS
  have hconj := conj_mem_gradedPiece a p hpa H h⁻¹ (H.inv_mem hh) Z hZp
  rw [inv_inv, hWp] at hconj
  set g : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
    (Matrix.SpecialLinearGroup.map (residueSeven a) h : Matrix (Fin 2) (Fin 2) (ZMod 7)) with hg
  set g' : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
    (Matrix.SpecialLinearGroup.map (residueSeven a) h⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod 7))
    with hg'
  have hgg : g * g' = 1 := by
    rw [hg, hg', ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one,
      Matrix.SpecialLinearGroup.coe_one]
  obtain ⟨-, c, hc⟩ := (hiff (g' * Z * g)).mp ((hmem _).mpr hconj)
  have hsq : (g' * Z * g) * (g' * Z * g) = 0 := by
    calc (g' * Z * g) * (g' * Z * g) = g' * Z * (g * g') * Z * g := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [hgg, Matrix.mul_one, Matrix.mul_assoc g' Z Z, hZZ, Matrix.mul_zero,
            Matrix.zero_mul]
  have hc0 : c = 0 := by
    have h1 : ((g' * Z * g) * (g' * Z * g)) *ᵥ v = (c * c) • v := by
      rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, hc, smul_smul]
    rw [hsq, Matrix.zero_mulVec] at h1
    have h3 := (smul_eq_zero.mp h1.symm).resolve_right hv0
    exact mul_self_eq_zero.mp h3
  have hZgv : Z *ᵥ (g *ᵥ v) = 0 := by
    have h1 : g' *ᵥ (Z *ᵥ (g *ᵥ v)) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc, hc0, zero_smul]
    calc Z *ᵥ (g *ᵥ v) = (g * g') *ᵥ (Z *ᵥ (g *ᵥ v)) := by rw [hgg, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
  exact (hker _).mp hZgv

end BorelGradedPiece

end ZarembaSeven
