import CrossRank.Solvable

/-! # Positive definite data, and two instances of degree two -/

set_option autoImplicit false

namespace CrossRank

open Matrix Module
open scoped ComplexOrder

/-! ### Positive definite data -/

section

variable {q k : ℕ} {S₀ : Matrix (Fin q) (Fin q) ℂ} {a b : ℕ → Matrix (Fin q) (Fin q) ℂ}

theorem finrank_ker_matrix {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    finrank ℂ (LinearMap.ker A.mulVecLin) = Fintype.card n - A.rank := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card] at h
  change A.rank + _ = _ at h
  omega

theorem polyX_eq_zero {g : Fin k × Fin q → ℂ} (h : polyX g = 0) : g = 0 := by
  funext ⟨i, p⟩
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero =>
    have h1 := congrFun h (Sum.inl (), p)
    simp only [polyX] at h1
    rw [dif_pos hi] at h1
    exact h1
  | succ i =>
    have h1 := congrFun h (Sum.inr (Sum.inl ⟨i, by omega⟩), p)
    simp only [polyX] at h1
    rw [dif_pos hi] at h1
    exact h1

theorem polyY_eq_zero {g : Fin k × Fin q → ℂ} (h : polyY g = 0) : g = 0 := by
  funext ⟨i, p⟩
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero =>
    have h1 := congrFun h (Sum.inl (), p)
    simp only [polyY] at h1
    rw [dif_pos hi] at h1
    exact h1
  | succ i =>
    have h1 := congrFun h (Sum.inr (Sum.inr ⟨i, by omega⟩), p)
    simp only [polyY] at h1
    rw [dif_pos hi] at h1
    exact h1

theorem rho_bot_left (U : Submodule ℂ (Fin k × Fin q → ℂ)) : rho k S₀ a b ⊥ U = 0 := by
  rw [rho, finrank_bot, Nat.zero_sub]

theorem rho_bot_right (U : Submodule ℂ (Fin k × Fin q → ℂ)) : rho k S₀ a b U ⊥ = 0 := by
  have h : perpPart k S₀ a b U ⊥ = U := by
    ext g
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    intro g' hg'
    rw [(Submodule.mem_bot ℂ).1 hg', pairing, show polyY (0 : Fin k × Fin q → ℂ) = 0 by
      simpa using polyY_smul (0 : ℂ) (0 : Fin k × Fin q → ℂ), mulVec_zero, dotProduct_zero]
  rw [rho, h, Nat.sub_self]

theorem posDef_ker (hM : (momentMatrix k S₀ a b).PosDef) {f : Mon k × Fin q → ℂ}
    (hf : momentMatrix k S₀ a b *ᵥ f = 0) : f = 0 := by
  by_contra hne
  have h4 := hM.dotProduct_mulVec_pos hne
  rw [hf, dotProduct_zero] at h4
  exact lt_irrefl _ h4

theorem posDef_recursive (hM : (momentMatrix k S₀ a b).PosDef) :
    RecursiveX k S₀ a b ∧ RecursiveY k S₀ a b := by
  constructor
  · intro f hf _
    rw [posDef_ker hM hf, show mulX (0 : Mon k × Fin q → ℂ) = 0 by
      funext ⟨s, p⟩
      rcases s with _ | i | i <;> simp [mulX], mulVec_zero]
  · intro f hf _
    rw [posDef_ker hM hf, show mulY (0 : Mon k × Fin q → ℂ) = 0 by
      funext ⟨s, p⟩
      rcases s with _ | i | i <;> simp [mulY], mulVec_zero]

/-- The theorem for positive definite data. -/
theorem least_of_posDef (hM : (momentMatrix k S₀ a b).PosDef) :
    IsLeast {N | HasTotalRank k S₀ a b N}
      ((2 * k + 1) * q +
        ((k * q - (shifted k a).rank) + (k * q - (shifted k b).rank) - q)) := by
  have hker : ∀ (ι : Fin k × Fin q → Mon k × Fin q), Function.Injective ι →
      ((momentMatrix k S₀ a b).submatrix ι ι).PosDef := fun ι hι => hM.submatrix hι
  have hPa : (core k a).PosDef := hker (fun s => (Sum.inr (Sum.inl s.1), s.2)) (by
    rintro ⟨i, p⟩ ⟨j, p'⟩ h
    simpa using h)
  have hPb : (core k b).PosDef := hker (fun s => (Sum.inr (Sum.inr s.1), s.2)) (by
    rintro ⟨i, p⟩ ⟨j, p'⟩ h
    simpa using h)
  have hbot : ∀ {c : ℕ → Matrix (Fin q) (Fin q) ℂ}, (core k c).PosDef → kerBoth k c = ⊥ := by
    intro c hc
    refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
    have h1 : core k c *ᵥ f = 0 := (Submodule.mem_inf.1 hf).2
    by_contra hne
    have h4 := hc.dotProduct_mulVec_pos hne
    rw [h1, dotProduct_zero] at h4
    exact lt_irrefl _ h4
  have hnX : nullX k S₀ a b = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 ?_
    rintro g ⟨-, w, w0, w1, h⟩
    have h1 := posDef_ker hM h
    refine polyX_eq_zero (funext ?_)
    rintro ⟨s, p⟩
    rcases s with ⟨⟩ | i | i
    · simpa [w0] using congrFun h1 (Sum.inl (), p)
    · simpa [w1] using congrFun h1 (Sum.inr (Sum.inl i), p)
    · rfl
  have hnY : nullY k S₀ a b = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 ?_
    rintro g ⟨-, w, w0, w1, h⟩
    have h1 := posDef_ker hM h
    refine polyY_eq_zero (funext ?_)
    rintro ⟨s, p⟩
    rcases s with ⟨⟩ | i | i
    · simpa [w0] using congrFun h1 (Sum.inl (), p)
    · rfl
    · simpa [w1] using congrFun h1 (Sum.inr (Sum.inr i), p)
  have hr := main q k S₀ a b hM.posSemidef (posDef_recursive hM).1 (posDef_recursive hM).2
  have e1 : (momentMatrix k S₀ a b).rank = k * q + k * q + q := by
    rw [Matrix.rank_of_isUnit _ hM.isUnit, Fintype.card_prod, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_unit, Fintype.card_fin, Fintype.card_fin]
    ring
  have e2 : (core k a).rank = k * q := by
    rw [Matrix.rank_of_isUnit _ hPa.isUnit, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have e3 : (core k b).rank = k * q := by
    rw [Matrix.rank_of_isUnit _ hPb.isUnit, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have e4 : ∀ c : ℕ → Matrix (Fin q) (Fin q) ℂ, finrank ℂ (kerShifted k c) =
      k * q - (shifted k c).rank := fun c => by
    rw [kerShifted, finrank_ker_matrix, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have e5 : (2 * k + 1) * q = k * q + k * q + q := by ring
  rw [excess, hbot hPa, hbot hPb, rho_bot_left, rho_bot_left, rho_bot_right, dimX, dimY, hnX, hnY,
    finrank_bot, e1, e2, e3, e4, e4] at hr
  rw [e5]
  convert hr using 2
  omega

end

/-! ### A singular instance with equality -/

/-- The mass of the singular instance: `2 e₁ e₁* + 3 f f*`, `f = e₁ + e₂`. -/
def massS : Matrix (Fin 2) (Fin 2) ℂ := !![5, 3; 3, 3]

/-- The moments along the `x`-axis: `a₁ = 0`, `a₂ = 2 e₁ e₁*`. -/
def momA (j : ℕ) : Matrix (Fin 2) (Fin 2) ℂ := if j = 2 then !![2, 0; 0, 0] else 0

/-- The moments along the `y`-axis: `b₁ = 0`, `b₂ = 2 f f*`. -/
def momB (j : ℕ) : Matrix (Fin 2) (Fin 2) ℂ := if j = 2 then !![2, 2; 2, 2] else 0

theorem momA_one : momA 1 = 0 := rfl

theorem momA_two : momA 2 = !![2, 0; 0, 0] := rfl

theorem momB_one : momB 1 = 0 := rfl

theorem momB_two : momB 2 = !![2, 2; 2, 2] := rfl

/-- Four masses of rank at most one. -/
theorem exists_four : ∃ N, HasTotalRank 1 massS momA momB N ∧ N ≤ 4 := by
  let u : Fin 2 → ℂ := ![1, 0]
  let v : Fin 2 → ℂ := ![1, 1]
  let A : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec u (star u)
  let B : Matrix (Fin 2) (Fin 2) ℂ := (3 / 2 : ℂ) • vecMulVec v (star v)
  have hA : A = !![1, 0; 0, 0] := by
    ext i j
    simp only [A]
    rw [vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> simp [u]
  have hB : B = !![3 / 2, 3 / 2; 3 / 2, 3 / 2] := by
    ext i j
    simp only [B]
    rw [Matrix.smul_apply, vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> simp [v]
  let s : ℝ := Real.sqrt (2 / 3)
  have hs : ((s : ℂ)) ^ 2 = 2 / 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨_, ⟨2, 2, ![1, -1], fun _ => A, ![s, -s], fun _ => B, fun _ => ?_, fun _ => ?_, ?_, ?_,
    rfl⟩, ?_⟩
  · exact posSemidef_vecMulVec_self_star u
  · exact (posSemidef_vecMulVec_self_star v).smul (by
      rw [Complex.le_def]
      norm_num)
  · simp only [Fin.sum_univ_two, hA, hB, massS]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro j h1 h2
    obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    · simp [Fin.sum_univ_two, momA_one, momB_one]
    · simp only [Fin.sum_univ_two, hA, hB, momA_two, momB_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.ofReal_neg, neg_sq, hs, Complex.ofReal_one]
      constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num
  · have h1 : A.rank ≤ 1 := rank_vecMulVec_le _ _
    have h2 : B.rank ≤ 1 := by
      simp only [B]
      rw [← smul_vecMulVec]
      exact rank_vecMulVec_le _ _
    simp only [Fin.sum_univ_two]
    omega

theorem sum_mon_two (g : Mon 1 × Fin 2 → ℂ) : ∑ s, g s =
    g (Sum.inl (), 0) + g (Sum.inl (), 1) + (g (Sum.inr (Sum.inl 0), 0) +
      g (Sum.inr (Sum.inl 0), 1) + (g (Sum.inr (Sum.inr 0), 0) + g (Sum.inr (Sum.inr 0), 1))) := by
  rw [sum_mon]
  simp

theorem four_le_rank : 4 ≤ (momentMatrix 1 massS momA momB).rank := by
  have h := (momentMatrix 1 massS momA momB).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_unit, Fintype.card_fin, Fintype.card_fin] at h
  change (momentMatrix 1 massS momA momB).rank + _ = _ at h
  let φ : (Mon 1 × Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun f => ![f (Sum.inr (Sum.inl 0), 1), f (Sum.inr (Sum.inr 0), 1)]
      map_add' := fun f g => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun z f => by
        ext i
        fin_cases i <;> simp }
  have hinj : Function.Injective
      (φ.domRestrict (LinearMap.ker (momentMatrix 1 massS momA momB).mulVecLin)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, hf⟩ h0
    have hf' : momentMatrix 1 massS momA momB *ᵥ f = 0 := hf
    have h0' : ![f (Sum.inr (Sum.inl 0), 1), f (Sum.inr (Sum.inr 0), 1)] = 0 := h0
    have x1 : f (Sum.inr (Sum.inl 0), 1) = 0 := congrFun h0' 0
    have y1 : f (Sum.inr (Sum.inr 0), 1) = 0 := congrFun h0' 1
    have hrow : ∀ s, ∑ s', momentMatrix 1 massS momA momB s s' * f s' = 0 := fun s =>
      congrFun hf' s
    have r0 := hrow (Sum.inl (), 0)
    have r1 := hrow (Sum.inl (), 1)
    have rx := hrow (Sum.inr (Sum.inl 0), 0)
    have ry := hrow (Sum.inr (Sum.inr 0), 0)
    rw [sum_mon_two] at r0 r1 rx ry
    have r0' : (5 : ℂ) * f (Sum.inl (), 0) + 3 * f (Sum.inl (), 1) +
        (0 * f (Sum.inr (Sum.inl 0), 0) + 0 * f (Sum.inr (Sum.inl 0), 1) +
          (0 * f (Sum.inr (Sum.inr 0), 0) + 0 * f (Sum.inr (Sum.inr 0), 1))) = 0 := r0
    have r1' : (3 : ℂ) * f (Sum.inl (), 0) + 3 * f (Sum.inl (), 1) +
        (0 * f (Sum.inr (Sum.inl 0), 0) + 0 * f (Sum.inr (Sum.inl 0), 1) +
          (0 * f (Sum.inr (Sum.inr 0), 0) + 0 * f (Sum.inr (Sum.inr 0), 1))) = 0 := r1
    have rx' : (0 : ℂ) * f (Sum.inl (), 0) + 0 * f (Sum.inl (), 1) +
        (2 * f (Sum.inr (Sum.inl 0), 0) + 0 * f (Sum.inr (Sum.inl 0), 1) +
          (0 * f (Sum.inr (Sum.inr 0), 0) + 0 * f (Sum.inr (Sum.inr 0), 1))) = 0 := rx
    have ry' : (0 : ℂ) * f (Sum.inl (), 0) + 0 * f (Sum.inl (), 1) +
        (0 * f (Sum.inr (Sum.inl 0), 0) + 0 * f (Sum.inr (Sum.inl 0), 1) +
          (2 * f (Sum.inr (Sum.inr 0), 0) + 2 * f (Sum.inr (Sum.inr 0), 1))) = 0 := ry
    have f0 : f (Sum.inl (), 0) = 0 := by linear_combination (r0' - r1') / 2
    have f1 : f (Sum.inl (), 1) = 0 := by linear_combination r1' / 3 - f0
    have x0 : f (Sum.inr (Sum.inl 0), 0) = 0 := by linear_combination rx' / 2
    have y0 : f (Sum.inr (Sum.inr 0), 0) = 0 := by linear_combination ry' / 2 - y1
    refine Subtype.ext (funext ?_)
    rintro ⟨s, p⟩
    rcases s with ⟨⟩ | i | i
    · fin_cases p
      · exact f0
      · exact f1
    · obtain rfl := Subsingleton.elim i 0
      fin_cases p
      · exact x0
      · exact x1
    · obtain rfl := Subsingleton.elim i 0
      fin_cases p
      · exact y0
      · exact y1
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  omega

/-- The least total rank of the singular instance is four, the rank of its moment matrix. -/
theorem least_singular : (momentMatrix 1 massS momA momB).rank = 4 ∧
    excess 1 massS momA momB = 0 ∧ IsLeast {N | HasTotalRank 1 massS momA momB N} 4 := by
  obtain ⟨N, hN, hle⟩ := exists_four
  obtain ⟨h1, h2, h3⟩ := necessity hN
  have hl := main 2 1 massS momA momB h1 h2 h3
  have h4 := hl.2 hN
  have h5 := four_le_rank
  have e1 : (momentMatrix 1 massS momA momB).rank = 4 := by omega
  have e2 : excess 1 massS momA momB = 0 := by omega
  refine ⟨e1, e2, ?_⟩
  rw [e1, e2] at hl
  exact hl

/-- A witness for the hypotheses of the theorem. -/
theorem main_witness : ∃ (q k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ)
    (a b : ℕ → Matrix (Fin q) (Fin q) ℂ) (_ : (momentMatrix k S₀ a b).PosSemidef)
    (_ : RecursiveX k S₀ a b) (_ : RecursiveY k S₀ a b), True := by
  obtain ⟨N, hN, -⟩ := exists_four
  obtain ⟨h1, h2, h3⟩ := necessity hN
  exact ⟨2, 1, massS, momA, momB, h1, h2, h3, trivial⟩

end CrossRank
