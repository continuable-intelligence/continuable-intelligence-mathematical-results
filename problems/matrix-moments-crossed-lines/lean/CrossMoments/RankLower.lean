import CrossMoments.Main

/-! # The lower bound for the total rank -/

set_option autoImplicit false

namespace CrossMoments

open Matrix Module
open scoped ComplexOrder

variable {q k : ℕ}

theorem rank_add_le' {m n : Type*} [Finite m] [Fintype n] (A B : Matrix m n ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have h : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_sum_le' {m n ι : Type*} [Finite m] [Fintype n] (s : Finset ι)
    (A : ι → Matrix m n ℂ) : (∑ l ∈ s, A l).rank ≤ ∑ l ∈ s, (A l).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rank_add_le' _ _).trans (Nat.add_le_add_left ih _)

theorem rank_sandwich_le {m n : Type*} [Fintype m] [Fintype n] (V : Matrix m n ℂ)
    (A : Matrix m m ℂ) : (Vᴴ * A * V).rank ≤ A.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem rank_sum_sandwich_le {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    (V : ι → Matrix m n ℂ) (A : ι → Matrix m m ℂ) :
    (∑ l, (V l)ᴴ * A l * V l).rank ≤ ∑ l, (A l).rank :=
  (rank_sum_le' _ _).trans (Finset.sum_le_sum fun _ _ => rank_sandwich_le _ _)

/-- A kernel vector of a sum of sandwiches is annihilated by every term. -/
theorem sandwich_kernel {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    (V : ι → Matrix m n ℂ) (A : ι → Matrix m m ℂ) (hA : ∀ l, (A l).PosSemidef) (f : n → ℂ)
    (hf : (∑ l, (V l)ᴴ * A l * V l) *ᵥ f = 0) (l : ι) : A l *ᵥ (V l *ᵥ f) = 0 := by
  have h1 : star f ⬝ᵥ ((∑ l, (V l)ᴴ * A l * V l) *ᵥ f) = 0 := by rw [hf, dotProduct_zero]
  have h3 := sum_mulVec_eq_zero Finset.univ _
    (fun l _ => (hA l).conjTranspose_mul_mul_same (V l)) f h1 l (Finset.mem_univ l)
  refine ((hA l).dotProduct_mulVec_zero_iff _).1 ?_
  have h4 : star f ⬝ᵥ (((V l)ᴴ * A l * V l) *ᵥ f) = 0 := by rw [h3, dotProduct_zero]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec] at h4
  exact h4

/-- Evaluation at `t` of vector polynomials of degree at most `k`. -/
noncomputable def lineMat (k q : ℕ) (t : ℝ) : Matrix (Fin q) (Fin (k + 1) × Fin q) ℂ :=
  Matrix.of fun p s => if s.2 = p then (t : ℂ) ^ s.1.1 else 0

theorem lineMat_sandwich (t : ℝ) (A : Matrix (Fin q) (Fin q) ℂ) (s s' : Fin (k + 1) × Fin q) :
    ((lineMat k q t)ᴴ * A * lineMat k q t) s s' = (t : ℂ) ^ (s.1.1 + s'.1.1) * A s.2 s'.2 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, lineMat, Matrix.of_apply]
  rw [Finset.sum_eq_single s'.2]
  · rw [Finset.sum_eq_single s.2]
    · simp only [if_true, RCLike.star_def, map_pow, Complex.conj_ofReal]
      ring
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- A polynomial of degree less than `k` as one of degree at most `k`. -/
noncomputable def embLow : (Fin k × Fin q → ℂ) →ₗ[ℂ] (Fin (k + 1) × Fin q → ℂ) where
  toFun f s := if h : s.1.1 < k then f (⟨s.1.1, h⟩, s.2) else 0
  map_add' f g := by
    funext s
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' z f := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- A polynomial of degree less than `k` times the variable. -/
noncomputable def embHigh : (Fin k × Fin q → ℂ) →ₗ[ℂ] (Fin (k + 1) × Fin q → ℂ) where
  toFun f s := if h : 0 < s.1.1 then f (⟨s.1.1 - 1, by omega⟩, s.2) else 0
  map_add' f g := by
    funext s
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' z f := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem embLow_castSucc (f : Fin k × Fin q → ℂ) (j : Fin k) (p : Fin q) :
    embLow f (j.castSucc, p) = f (j, p) := dif_pos j.2

theorem embLow_last (f : Fin k × Fin q → ℂ) (p : Fin q) : embLow f (Fin.last k, p) = 0 :=
  dif_neg (by simp)

theorem embHigh_succ (f : Fin k × Fin q → ℂ) (j : Fin k) (p : Fin q) :
    embHigh f (j.succ, p) = f (j, p) := by
  change (if h : 0 < j.succ.1 then f (⟨j.succ.1 - 1, _⟩, p) else 0) = _
  rw [dif_pos (by simp)]
  rfl

theorem embHigh_zero (f : Fin k × Fin q → ℂ) (p : Fin q) : embHigh f (0, p) = 0 := by
  simp [embHigh]

theorem sum_embLow (g : Fin (k + 1) × Fin q → ℂ) (f : Fin k × Fin q → ℂ) :
    ∑ s, g s * embLow f s = ∑ s : Fin k × Fin q, g (s.1.castSucc, s.2) * f s := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp only [embLow_castSucc, embLow_last, mul_zero, Finset.sum_const_zero, add_zero]

theorem sum_embHigh (g : Fin (k + 1) × Fin q → ℂ) (f : Fin k × Fin q → ℂ) :
    ∑ s, g s * embHigh f s = ∑ s : Fin k × Fin q, g (s.1.succ, s.2) * f s := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp only [embHigh_succ, embHigh_zero, mul_zero, Finset.sum_const_zero, zero_add]

theorem lineMat_embHigh (t : ℝ) (f : Fin k × Fin q → ℂ) :
    lineMat k q t *ᵥ embHigh f = (t : ℂ) • (lineMat k q t *ᵥ embLow f) := by
  funext p
  rw [Pi.smul_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, sum_embHigh, sum_embLow,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [lineMat, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · ring
  · ring

/-- **One axis.** The masses on an axis have the total rank at least `k q` plus the dimension of the
kernel of the shifted block Hankel matrix. -/
theorem axis_rank_ge {n : ℕ} (t : Fin n → ℝ) (A : Fin n → Matrix (Fin q) (Fin q) ℂ)
    (a : ℕ → Matrix (Fin q) (Fin q) ℂ) (hA : ∀ l, (A l).PosSemidef)
    (hm : ∀ j, 1 ≤ j → j ≤ 2 * k → ∑ l, ((t l : ℂ) ^ j) • A l = a j)
    (hP : ∀ f : Fin k × Fin q → ℂ,
      (Matrix.of fun s s' : Fin k × Fin q => a (s.1.1 + 1 + (s'.1.1 + 1)) s.2 s'.2) *ᵥ f = 0 →
        f = 0) :
    k * q + (k * q - (shifted k a).rank) ≤ ∑ l, (A l).rank := by
  classical
  let H : Matrix (Fin (k + 1) × Fin q) (Fin (k + 1) × Fin q) ℂ :=
    ∑ l, (lineMat k q (t l))ᴴ * A l * lineMat k q (t l)
  have hHa : ∀ s s' : Fin (k + 1) × Fin q, 1 ≤ s.1.1 + s'.1.1 →
      H s s' = a (s.1.1 + s'.1.1) s.2 s'.2 := by
    intro s s' h
    change (∑ l, (lineMat k q (t l))ᴴ * A l * lineMat k q (t l)) s s' = _
    rw [← hm _ h (by omega), Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [lineMat_sandwich]
    rfl
  have hlow : ∀ (f : Fin k × Fin q → ℂ) (i : Fin k) (p : Fin q),
      (H *ᵥ embLow f) (i.succ, p) = (shifted k a *ᵥ f) (i, p) := by
    intro f i p
    rw [Matrix.mulVec, dotProduct, sum_embLow, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hHa _ _ (by simp only [Fin.val_succ]; omega)]
    simp only [Fin.val_succ, Fin.val_castSucc, shifted, Matrix.of_apply]
    rw [show i.1 + 1 + s.1.1 = i.1 + s.1.1 + 1 by omega]
  have hhigh : ∀ (f : Fin k × Fin q → ℂ) (i : Fin k) (p : Fin q),
      (H *ᵥ embHigh f) (i.succ, p) = ((Matrix.of fun s s' : Fin k × Fin q =>
        a (s.1.1 + 1 + (s'.1.1 + 1)) s.2 s'.2) *ᵥ f) (i, p) := by
    intro f i p
    rw [Matrix.mulVec, dotProduct, sum_embHigh, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hHa _ _ (by simp only [Fin.val_succ]; omega)]
    simp only [Fin.val_succ, Matrix.of_apply]
  let K := LinearMap.ker (shifted k a).mulVecLin
  let Φ : (K × (Fin k × Fin q → ℂ)) →ₗ[ℂ] (Fin (k + 1) × Fin q → ℂ) :=
    H.mulVecLin ∘ₗ (embLow ∘ₗ K.subtype).coprod embHigh
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨f, hf⟩, g⟩ hΦ
    have hf' : shifted k a *ᵥ f = 0 := hf
    have h0 : H *ᵥ (embLow f + embHigh g) = 0 := hΦ
    rw [Matrix.mulVec_add] at h0
    have hg : g = 0 := by
      refine hP g (funext fun s => ?_)
      obtain ⟨i, p⟩ := s
      have h1 := congrFun h0 (i.succ, p)
      rw [Pi.add_apply, hlow, hhigh, hf', Pi.zero_apply, zero_add] at h1
      exact h1
    rw [hg, map_zero, Matrix.mulVec_zero, add_zero] at h0
    have h2 := sandwich_kernel (fun l => lineMat k q (t l)) A hA _ h0
    have h3 : H *ᵥ embHigh f = 0 := by
      change (∑ l, (lineMat k q (t l))ᴴ * A l * lineMat k q (t l)) *ᵥ embHigh f = 0
      rw [Matrix.sum_mulVec]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, lineMat_embHigh, Matrix.mulVec_smul, h2,
        smul_zero, Matrix.mulVec_zero]
    have hf0 : f = 0 := by
      refine hP f (funext fun s => ?_)
      obtain ⟨i, p⟩ := s
      rw [← hhigh, h3]
      rfl
    subst hf0 hg
    rfl
  have h1 : finrank ℂ (K × (Fin k × Fin q → ℂ)) ≤ H.rank := by
    rw [← LinearMap.finrank_range_of_inj hinj]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  have h2 : H.rank ≤ ∑ l, (A l).rank := rank_sum_sandwich_le _ _
  have h3 := (shifted k a).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h3
  change (shifted k a).rank + finrank ℂ K = _ at h3
  rw [finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h1
  omega

/-- The lower bound. -/
theorem totalRank_ge {S₀ : Matrix (Fin q) (Fin q) ℂ} {a b : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hM : (momentMatrix k S₀ a b).PosDef) {N : ℕ} (hN : HasTotalRank k S₀ a b N) :
    (2 * k + 1) * q + ((k * q - (shifted k a).rank) + (k * q - (shifted k b).rank) - q) ≤ N := by
  classical
  obtain ⟨n, m, t, A, r, B, hA, hB, h0, hm, rfl⟩ := hN
  have hker : ∀ (ι : Fin k × Fin q → Mon k × Fin q), Function.Injective ι →
      ∀ f : Fin k × Fin q → ℂ, (momentMatrix k S₀ a b).submatrix ι ι *ᵥ f = 0 → f = 0 := by
    intro ι hι f hf
    by_contra hne
    have h4 := (hM.submatrix hι).dotProduct_mulVec_pos hne
    rw [hf, dotProduct_zero] at h4
    exact lt_irrefl _ h4
  have h1 := axis_rank_ge t A a hA (fun j h1 h2 => (hm j h1 h2).1)
    (hker (fun s => (Sum.inr (Sum.inl s.1), s.2)) (by
      rintro ⟨i, p⟩ ⟨j, p'⟩ h
      simpa using h))
  have h2 := axis_rank_ge r B b hB (fun j h1 h2 => (hm j h1 h2).2)
    (hker (fun s => (Sum.inr (Sum.inr s.1), s.2)) (by
      rintro ⟨i, p⟩ ⟨j, p'⟩ h
      simpa using h))
  have h3 : (momentMatrix k S₀ a b).rank ≤ ∑ l, (A l).rank + ∑ l, (B l).rank := by
    rw [moment_decomposition h0 hm]
    exact (rank_add_le' _ _).trans
      (Nat.add_le_add (rank_sum_sandwich_le _ _) (rank_sum_sandwich_le _ _))
  rw [Matrix.rank_of_isUnit _ hM.isUnit, Fintype.card_prod, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_unit, Fintype.card_fin, Fintype.card_fin] at h3
  have h4 : (1 + (k + k)) * q = k * q + k * q + q := by ring
  have h5 : (2 * k + 1) * q = k * q + k * q + q := by ring
  omega

end CrossMoments
