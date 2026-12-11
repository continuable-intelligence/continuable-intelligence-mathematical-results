import SeidelVolumeSampling.Spectra

/-!
# The theorem for `k = n - 2`
-/

set_option autoImplicit false

namespace SeidelVolumeSampling

open Matrix Finset

/-- The direct sum of `a I + T` and the number `d`. -/
def enlarge {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) (a d : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j => Fin.lastCases (Fin.lastCases d (fun _ => 0) j)
    (fun i' => Fin.lastCases 0 (fun j' => (a • (1 : Matrix (Fin m) (Fin m) ℝ) + T) i' j') j) i

section

variable {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) (a d : ℝ)

@[simp] theorem enlarge_last_last : enlarge T a d (Fin.last m) (Fin.last m) = d := by
  simp [enlarge]

@[simp] theorem enlarge_last_castSucc (j : Fin m) :
    enlarge T a d (Fin.last m) j.castSucc = 0 := by
  simp [enlarge]

@[simp] theorem enlarge_castSucc_last (i : Fin m) :
    enlarge T a d i.castSucc (Fin.last m) = 0 := by
  simp [enlarge]

@[simp] theorem enlarge_castSucc_castSucc (i j : Fin m) :
    enlarge T a d i.castSucc j.castSucc = (a • (1 : Matrix (Fin m) (Fin m) ℝ) + T) i j := by
  simp [enlarge]

theorem enlarge_isSymm (hT : T.IsSymm) : (enlarge T a d).IsSymm := by
  ext i j
  rw [transpose_apply]
  induction i using Fin.lastCases with
  | last => induction j using Fin.lastCases with
    | last => rfl
    | cast j => simp
  | cast i => induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      rw [enlarge_castSucc_castSucc, enlarge_castSucc_castSucc, Matrix.add_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.smul_apply, hT.apply i j, one_apply, one_apply]
      simp only [eq_comm]

theorem enlarge_mulVec_last (v : Fin (m + 1) → ℝ) :
    (enlarge T a d *ᵥ v) (Fin.last m) = d * v (Fin.last m) := by
  change ∑ j, enlarge T a d (Fin.last m) j * v j = _
  rw [Fin.sum_univ_castSucc]
  simp

theorem enlarge_mulVec_castSucc (v : Fin (m + 1) → ℝ) (i : Fin m) :
    (enlarge T a d *ᵥ v) i.castSucc =
      a * v i.castSucc + (T *ᵥ fun j => v j.castSucc) i := by
  change ∑ j, enlarge T a d i.castSucc j * v j = _
  rw [Fin.sum_univ_castSucc, enlarge_castSucc_last, zero_mul, add_zero]
  have : ∀ j, enlarge T a d i.castSucc j.castSucc * v j.castSucc =
      (if i = j then a * v j.castSucc else 0) + T i j * v j.castSucc := by
    intro j
    rw [enlarge_castSucc_castSucc, Matrix.add_apply, Matrix.smul_apply, one_apply]
    split_ifs <;> simp [add_mul]
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_ite_eq,
    if_pos (mem_univ i)]
  rfl

theorem enlarge_balanced (hT : IsSeidel T) (ha : 1 < a) :
    IsBalanced (enlarge T a (a * (a ^ 2 - 1) / (a ^ 2 + 1))) (2 * a / (a ^ 2 - 1)) := by
  have h1 : a ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : a ^ 2 + 1 ≠ 0 := by positivity
  have hb := isBalanced_seidel hT (a := a) (b := 1) (by simpa using h1)
  rw [one_smul, one_pow] at hb
  have hd : ∀ i : Fin m, (a • (1 : Matrix (Fin m) (Fin m) ℝ) + T) i i = a := by
    intro i
    rw [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, hT.2.1]
    simp
  intro i j hij
  induction i using Fin.lastCases with
  | last => induction j using Fin.lastCases with
    | last => exact absurd rfl hij
    | cast j =>
      rw [enlarge_last_last, enlarge_castSucc_castSucc, enlarge_last_castSucc, hd]
      field_simp
      ring
  | cast i => induction j using Fin.lastCases with
    | last =>
      rw [enlarge_last_last, enlarge_castSucc_castSucc, enlarge_last_castSucc, hd]
      field_simp
      ring
    | cast j =>
      simp only [enlarge_castSucc_castSucc]
      exact hb i j fun h => hij (congrArg Fin.castSucc h)

end

theorem eq_zero_of_not_mem {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ orthogonalGroup (Fin n) ℝ) {mu : Fin n → ℝ} {θ : ℝ} (hθ : ∀ i, mu i ≠ θ)
    {v : Fin n → ℝ} (h : conj V mu *ᵥ v = θ • v) : v = 0 := by
  have h1 : diagonal mu *ᵥ (V *ᵥ v) = θ • (V *ᵥ v) := by
    have := congrArg (V *ᵥ ·) h
    simp only [conj, mulVec_mulVec, mulVec_smul, ← Matrix.mul_assoc] at this
    rw [mul_transpose_of_mem hV, Matrix.one_mul] at this
    rw [mulVec_mulVec]
    exact this
  have h2 : V *ᵥ v = 0 := by
    ext i
    have := congrFun h1 i
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
    exact (mul_eq_zero.mp (show (mu i - θ) * (V *ᵥ v) i = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr (hθ i))
  have := congrArg (Vᵀ *ᵥ ·) h2
  simpa only [mulVec_mulVec, transpose_mul_of_mem hV, one_mulVec, mulVec_zero] using this

theorem exists_parameter {n : ℕ} (mu : Fin n → ℝ) (A : ℝ) :
    ∃ a, A < a ∧ 1 < a ∧ ∀ i, mu i ≠ a * (a ^ 2 - 1) / (a ^ 2 + 1) - a := by
  have hinj : Set.InjOn (fun a : ℝ => a * (a ^ 2 - 1) / (a ^ 2 + 1) - a) (Set.Ioi (max A 1)) := by
    intro s hs t ht hst
    have hs1 : 1 < s := (le_max_right _ _).trans_lt hs
    have ht1 : 1 < t := (le_max_right _ _).trans_lt ht
    have hs2 : s ^ 2 + 1 ≠ 0 := by positivity
    have ht2 : t ^ 2 + 1 ≠ 0 := by positivity
    simp only at hst
    field_simp at hst
    have : (s - t) * (s * t - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · nlinarith
  have hinf := (Set.Ioi_infinite (max A 1)).image hinj
  obtain ⟨b, ⟨a, ha, rfl⟩, hb⟩ := hinf.exists_notMem_finite (Set.finite_range mu)
  exact ⟨a, (le_max_left _ _).trans_lt ha, (le_max_right _ _).trans_lt ha,
    fun i hi => hb ⟨i, hi⟩⟩

theorem simple_odd (p : ℕ) : ∃ lam : Fin (2 * p + 2 + 1) → ℝ, (∀ i, 0 < lam i) ∧
    Function.Injective lam ∧ x (2 * p + 2 + 1 - 2) lam = y (2 * p + 2 + 1 - 2) lam := by
  obtain ⟨V, hV, mu, hmu, -⟩ := threshold_spectrum p
  obtain ⟨a, hA, ha, hne⟩ := exists_parameter mu (∑ i, |mu i|)
  set d := a * (a ^ 2 - 1) / (a ^ 2 + 1) with hd
  have hd0 : 0 < d := by
    have : 0 < a ^ 2 - 1 := by nlinarith
    rw [hd]
    positivity
  have hpos : ∀ i, 0 < a + mu i := by
    intro i
    have := Finset.single_le_sum (f := fun i => |mu i|) (fun i _ => abs_nonneg _) (mem_univ i)
    have := neg_abs_le (mu i)
    linarith
  let T := threshold (2 * p + 2)
  obtain ⟨W, hW, nu, hnu⟩ := exists_conj (enlarge_isSymm T a d (isSeidel_threshold _).1)
  -- the two parts of the eigenvector equations
  have hsplit : ∀ (θ : ℝ) (v : Fin (2 * p + 2 + 1) → ℝ), conj W nu *ᵥ v = θ • v →
      (d - θ) * v (Fin.last _) = 0 ∧
        (T *ᵥ fun j => v j.castSucc) = (θ - a) • fun j => v j.castSucc := by
    intro θ v hv
    rw [hnu] at hv
    constructor
    · have := congrFun hv (Fin.last _)
      rw [enlarge_mulVec_last, Pi.smul_apply, smul_eq_mul] at this
      linarith
    · ext i
      have := congrFun hv i.castSucc
      rw [enlarge_mulVec_castSucc, Pi.smul_apply, smul_eq_mul] at this
      rw [Pi.smul_apply, smul_eq_mul]
      linarith
  have hzero : ∀ v : Fin (2 * p + 2 + 1) → ℝ, (fun j : Fin (2 * p + 2) => v j.castSucc) = 0 →
      v (Fin.last _) = 0 → v = 0 := by
    intro v h1 h2
    ext i
    induction i using Fin.lastCases with
    | last => exact h2
    | cast i => exact congrFun h1 i
  have hinj : Function.Injective nu := by
    refine injective_of_coordinate hW fun θ => ?_
    by_cases hθ : θ = d
    · refine ⟨Fin.last _, fun v hv hl => hzero v ?_ hl⟩
      have := (hsplit θ v hv).2
      rw [hθ, show T = conj V mu from hmu.symm] at this
      exact eq_zero_of_not_mem hV hne this
    · obtain ⟨r, hr⟩ := threshold_coordinate (p := p) (θ - a)
      refine ⟨r.castSucc, fun v hv hl => ?_⟩
      obtain ⟨h1, h2⟩ := hsplit θ v hv
      exact hzero v (hr _ h2 hl)
        ((mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr fun h => hθ h.symm))
  have hnupos : ∀ i, 0 < nu i := by
    intro i
    obtain ⟨h1, h2⟩ := hsplit (nu i) (W i) (conj_mulVec_row hW nu i)
    by_cases hl : W i (Fin.last _) = 0
    · by_contra hn
      refine row_ne_zero hW i (hzero _ ?_ hl)
      rw [show T = conj V mu from hmu.symm] at h2
      refine eq_zero_of_not_mem hV (fun j hj => ?_) h2
      have := hpos j
      linarith
    · have := (mul_eq_zero.mp h1).resolve_right hl
      linarith
  refine ⟨fun i => (nu i)⁻¹, fun i => inv_pos.mpr (hnupos i), fun i j hij => hinj
    (inv_injective hij), ?_⟩
  refine (equalityCase _ (by omega) _ fun i => inv_pos.mpr (hnupos i)).mpr
    ⟨W, hW, 2 * a / (a ^ 2 - 1), ?_⟩
  rw [conj_inv hW fun i => (inv_pos.mpr (hnupos i)).ne']
  simp only [inv_inv]
  rw [hnu]
  exact enlarge_balanced T a (isSeidel_threshold _) ha

theorem simpleSpectra : SimpleSpectra := by
  intro n hn
  rcases Nat.even_or_odd n with he | ⟨q, rfl⟩
  · obtain ⟨S, a, b, V, lam, hS, hL, hV, hc, hi⟩ :=
      seidelSimpleSpectra n (by obtain ⟨q, rfl⟩ := he; omega) he
    exact ⟨lam, conj_pos_of_posDef hV (hc ▸ hL.inv), hi,
      (seidelCase n (by omega) S a b hS hL).2 V hV lam hc⟩
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    exact simple_odd p

/-- The hypotheses of the five parts of `Statement` are satisfiable. -/
theorem statement_witness :
    (∃ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) (_ : K.PosDef) (_ : ℝ), True) ∧
    (∃ (n : ℕ) (_ : 2 ≤ n) (lam : Fin n → ℝ) (_ : ∀ i, 0 < lam i), True) ∧
    (∃ (n : ℕ) (_ : 2 ≤ n) (S : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) (_ : IsSeidel S)
      (_ : (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • S).PosDef),
        (∃ (I : Finset (Fin n)) (_ : I.card + 2 = n), True) ∧
        ∃ (V : Matrix (Fin n) (Fin n) ℝ) (_ : V ∈ orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ)
          (_ : conj V lam = (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • S)⁻¹), True) ∧
    (∃ (n : ℕ) (_ : 3 ≤ n), True) ∧
    ∃ (n : ℕ) (_ : 4 ≤ n) (_ : Even n), True := by
  refine ⟨⟨0, 1, PosDef.one, 0, trivial⟩, ⟨2, le_rfl, 1, fun _ => one_pos, trivial⟩, ?_,
    ⟨3, le_rfl, trivial⟩, ⟨4, le_rfl, ⟨2, rfl⟩, trivial⟩⟩
  obtain ⟨S, a, b, V, lam, hS, hL, hV, hc, -⟩ := seidelSimpleSpectra 4 le_rfl ⟨2, rfl⟩
  exact ⟨4, by norm_num, S, a, b, hS, hL, ⟨{0, 1}, rfl, trivial⟩, V, hV, lam, hc, trivial⟩

/-- The theorem for `k = n - 2`. -/
theorem main : Statement :=
  ⟨equalErrors, equalityCase, seidelCase, simpleSpectra, seidelSimpleSpectra⟩

end SeidelVolumeSampling
