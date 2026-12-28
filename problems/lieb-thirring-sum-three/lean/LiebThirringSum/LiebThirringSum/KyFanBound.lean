import LiebThirringSum.EulerLagrange

set_option autoImplicit false

/-!
# The Ky Fan lower bound for the sum of the negative eigenvalues

For `V` measurable with `0 ≤ V ≤ M`, `V = 0` outside the ball `‖x‖ ≤ R`, and orthonormal
`u₁, …, u_N ∈ H¹(ℝ³)` with weak gradients `G_j`:
`Σ_j (∫ V |u_j|² - ∫ |∇u_j|²) ≤ Σ|λ_j|`, the sum of the negative eigenvalues of `-Δ - V`
counted with multiplicity (`ofReal_sum_neg_formValue_le_negEigenvalueSum`).

The law.
* The form pairing `B((φ, H), (u, G)) = Σ_i ∫ conj(H_i) G_i - ∫ V conj(φ) u` is Hermitian
  (`formPairing_conj_symm`), linear in its second argument (`formPairing_add_sum`), and
  `B(p, p) = q(p)` (`formPairing_self`).
* An eigenchain is an orthonormal family `f_1, …, f_m` of `H¹` functions with negative numbers
  `λ_k`, `B(·, f_k) = λ_k ⟨·, f_k⟩` on `H¹`, each `λ_k` at most the infimum `μ` of `q`
  over the unit `H¹` functions orthogonal to the family. A constrained minimiser orthogonal to an
  eigenchain satisfies the Euler–Lagrange equation against every `H¹` function
  (`formPairing_eq_of_orthogonal`), so for `μ < 0` it extends the chain
  (`isEigenChain_snoc`); iterating gives an eigenchain of length `m ≤ n` with `m = n` or
  `μ ≥ 0` (`exists_isEigenChain`).
* For `v ∈ H¹`, `c_k = ⟨f_k, v⟩` and `v = w + Σ_k c_k f_k` with `w ⊥ f`:
  `q(v) = q(w) + Σ_k λ_k |c_k|²` and `∫ |v|² = ∫ |w|² + Σ_k |c_k|²`
  (`formValue_eq_add_sum`). With `ν = min(μ, 0)`, `q(w) ≥ ν ∫ |w|²` and Bessel's inequality
  (`sum_norm_l2Inner_sq_le`) give `Σ_k λ_k ≤ Σ_j q(u_j)` (`sum_le_sum_formValue`).
* Orthonormal eigenfunctions of one eigenvalue `E` number at most the multiplicity of `E`
  (`card_le_eigenMultiplicity`), so `Σ_k |λ_k| ≤ Σ|λ_j|`
  (`sum_ofReal_neg_le_negEigenvalueSum`).
-/

open MeasureTheory Filter

namespace LiebThirringSum

/-- The form pairing of `-Δ - V`: `B((φ, H), (u, G)) = Σ_i ∫ conj(H_i) G_i - ∫ V conj(φ) u`. -/
noncomputable def formPairing (V : E3 → ℝ) (p q : (E3 → ℂ) × (Fin 3 → E3 → ℂ)) : ℂ :=
  (∑ i : Fin 3, ∫ x, starRingEnd ℂ (p.2 i x) * q.2 i x) -
    ∫ x, (V x : ℂ) * (starRingEnd ℂ (p.1 x) * q.1 x)

/-- `⟨a, b⟩ = conj ⟨b, a⟩`. -/
theorem l2Inner_conj_symm (a b : E3 → ℂ) : l2Inner a b = starRingEnd ℂ (l2Inner b a) := by
  unfold l2Inner
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [map_mul, Complex.conj_conj]
  ring

/-- `⟨a, a⟩ = ∫ |a|²`. -/
theorem l2Inner_self (a : E3 → ℂ) : l2Inner a a = ((∫ x, ‖a x‖ ^ 2 : ℝ) : ℂ) := by
  unfold l2Inner
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [Complex.conj_mul', Complex.ofReal_pow]

/-- `B(p, p) = q(p)`. -/
theorem formPairing_self (V : E3 → ℝ) (p : (E3 → ℂ) × (Fin 3 → E3 → ℂ)) :
    formPairing V p p = (formValue V p : ℂ) := by
  unfold formPairing formValue
  rw [Complex.ofReal_sub, Complex.ofReal_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Complex.conj_mul', Complex.ofReal_pow]
  · rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]

/-- `B(p, q) = conj B(q, p)`. -/
theorem formPairing_conj_symm (V : E3 → ℝ) (p q : (E3 → ℂ) × (Fin 3 → E3 → ℂ)) :
    formPairing V p q = starRingEnd ℂ (formPairing V q p) := by
  unfold formPairing
  rw [map_sub, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [map_mul, Complex.conj_conj]
    ring
  · rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring

/-- `∫ F (b + Σ_k c_k e_k) = ∫ F b + Σ_k c_k ∫ F e_k` for integrable `F b` and `F e_k`. -/
theorem integral_mul_add_sum {m : ℕ} {F b : E3 → ℂ} {e : Fin m → E3 → ℂ}
    (hb : Integrable (fun x ↦ F x * b x)) (he : ∀ k, Integrable (fun x ↦ F x * e k x))
    (c : Fin m → ℂ) :
    ∫ x, F x * (b x + ∑ k, c k * e k x) =
      (∫ x, F x * b x) + ∑ k, c k * ∫ x, F x * e k x := by
  have hpt : (fun x ↦ F x * (b x + ∑ k, c k * e k x)) =
      fun x ↦ F x * b x + ∑ k, c k * (F x * e k x) := by
    funext x
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hs : ∀ k ∈ Finset.univ, Integrable (fun x ↦ c k * (F x * e k x)) :=
    fun k _ ↦ (he k).const_mul (c k)
  rw [hpt, integral_add hb (integrable_finsetSum _ hs), integral_finsetSum _ hs]
  simp only [integral_const_mul]

/-- `⟨a, b + Σ_k c_k e_k⟩ = ⟨a, b⟩ + Σ_k c_k ⟨a, e_k⟩` on `L²(ℝ³)`. -/
theorem l2Inner_add_sum_right {m : ℕ} {a b : E3 → ℂ} {e : Fin m → E3 → ℂ} (ha : MemLp a 2)
    (hb : MemLp b 2) (he : ∀ k, MemLp (e k) 2) (c : Fin m → ℂ) :
    l2Inner a (fun x ↦ b x + ∑ k, c k * e k x) = l2Inner a b + ∑ k, c k * l2Inner a (e k) :=
  integral_mul_add_sum (integrable_conj_mul ha hb) (fun k ↦ integrable_conj_mul ha (he k)) c

/-- `V conj(f) g` is integrable for a measurable `0 ≤ V ≤ M` and `f, g ∈ L²(ℝ³)`. -/
theorem integrable_potential_conj_mul {V : E3 → ℝ} {M : ℝ} (hVm : AEStronglyMeasurable V volume)
    (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M) {f g : E3 → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (fun x ↦ (V x : ℂ) * starRingEnd ℂ (f x) * g x) := by
  have hcm : AEStronglyMeasurable (fun x ↦ (V x : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hVm
  have h := (integrable_conj_mul hf hg).bdd_mul hcm (c := M)
    (Eventually.of_forall fun x ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (hV0 x)]
      exact hVM x)
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [mul_assoc]

/-- The zero function lies in `H¹(ℝ³)` with zero weak gradient. -/
theorem isH1_zero : IsH1WithGradient (fun _ ↦ (0 : ℂ)) (fun _ _ ↦ (0 : ℂ)) := by
  refine ⟨MemLp.zero', fun _ ↦ ⟨MemLp.zero', fun _ _ _ ↦ ?_⟩⟩
  simp only [zero_mul, integral_zero, neg_zero]

/-- A finite combination `Σ_k c_k f_k` of `H¹` functions lies in `H¹(ℝ³)` with weak gradient
`Σ_k c_k g_k`. -/
theorem isH1_sum {m : ℕ} {f : Fin m → E3 → ℂ} {g : Fin m → Fin 3 → E3 → ℂ}
    (hf : ∀ k, IsH1WithGradient (f k) (g k)) (c : Fin m → ℂ) :
    IsH1WithGradient (fun x ↦ ∑ k, c k * f k x) (fun i x ↦ ∑ k, c k * g k i x) := by
  have key : ∀ s : Finset (Fin m),
      IsH1WithGradient (fun x ↦ ∑ k ∈ s, c k * f k x) (fun i x ↦ ∑ k ∈ s, c k * g k i x) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp only [Finset.sum_empty]
      exact isH1_zero
    · intro a t ha ih
      simp only [Finset.sum_insert ha]
      exact isH1_add (isH1_const_mul (c a) (hf a)) ih
  exact key Finset.univ

/-- The orthogonal decomposition against an orthonormal `H¹` family: every `H¹` pair `(φ, H)`
is `(φ', H') + Σ_k ⟨f_k, φ⟩ (f_k, g_k)` with `(φ', H')` in `H¹` and `φ' ⊥ f_k` for every
`k`. -/
theorem exists_orthogonal_decomposition {m : ℕ} {f : Fin m → E3 → ℂ}
    {g : Fin m → Fin 3 → E3 → ℂ} (hf : ∀ k, IsH1WithGradient (f k) (g k))
    (ho : IsOrthonormalFamily f) {φ : E3 → ℂ} {H : Fin 3 → E3 → ℂ}
    (hφ : IsH1WithGradient φ H) :
    ∃ (φ' : E3 → ℂ) (H' : Fin 3 → E3 → ℂ), IsH1WithGradient φ' H' ∧
      (∀ k, l2Inner (f k) φ' = 0) ∧
      (φ, H) = (fun x ↦ φ' x + ∑ k, l2Inner (f k) φ * f k x,
        fun i x ↦ H' i x + ∑ k, l2Inner (f k) φ * g k i x) := by
  refine ⟨fun x ↦ φ x + ∑ k, -l2Inner (f k) φ * f k x,
    fun i x ↦ H i x + ∑ k, -l2Inner (f k) φ * g k i x,
    isH1_add hφ (isH1_sum hf fun k ↦ -l2Inner (f k) φ), fun l ↦ ?_, ?_⟩
  · rw [l2Inner_add_sum_right (hf l).1 hφ.1 (fun k ↦ (hf k).1)]
    simp only [ho l, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      add_neg_cancel]
  · refine Prod.ext (funext fun x ↦ ?_) (funext fun i ↦ funext fun x ↦ ?_)
    · simp only [neg_mul, Finset.sum_neg_distrib]
      ring
    · simp only [neg_mul, Finset.sum_neg_distrib]
      ring

/-- The form pairing is linear in its second argument:
`B(p, (a + Σ_k c_k b_k, A + Σ_k c_k B_k)) = B(p, (a, A)) + Σ_k c_k B(p, (b_k, B_k))`. -/
theorem formPairing_add_sum {V : E3 → ℝ} {M : ℝ} (hVm : AEStronglyMeasurable V volume)
    (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M) {φ : E3 → ℂ} {H : Fin 3 → E3 → ℂ}
    (hφ : IsH1WithGradient φ H) {a : E3 → ℂ} {A : Fin 3 → E3 → ℂ} (ha : IsH1WithGradient a A)
    {m : ℕ} {b : Fin m → E3 → ℂ} {B : Fin m → Fin 3 → E3 → ℂ}
    (hb : ∀ k, IsH1WithGradient (b k) (B k)) (c : Fin m → ℂ) :
    formPairing V (φ, H) (fun x ↦ a x + ∑ k, c k * b k x, fun i x ↦ A i x + ∑ k, c k * B k i x) =
      formPairing V (φ, H) (a, A) + ∑ k, c k * formPairing V (φ, H) (b k, B k) := by
  have hg : ∀ i : Fin 3, ∫ x, starRingEnd ℂ (H i x) * (A i x + ∑ k, c k * B k i x) =
      (∫ x, starRingEnd ℂ (H i x) * A i x) +
        ∑ k, c k * ∫ x, starRingEnd ℂ (H i x) * B k i x := fun i ↦
    integral_mul_add_sum (integrable_conj_mul (hφ.2 i).1 (ha.2 i).1)
      (fun k ↦ integrable_conj_mul (hφ.2 i).1 ((hb k).2 i).1) c
  have hp := integral_mul_add_sum (F := fun x ↦ (V x : ℂ) * starRingEnd ℂ (φ x)) (b := a)
    (e := b) (integrable_potential_conj_mul hVm hV0 hVM hφ.1 ha.1)
    (fun k ↦ integrable_potential_conj_mul hVm hV0 hVM hφ.1 (hb k).1) c
  simp only [mul_assoc] at hp
  have e1 : ∑ i : Fin 3, ∑ k, c k * ∫ x, starRingEnd ℂ (H i x) * B k i x =
      ∑ k, c k * ∑ i : Fin 3, ∫ x, starRingEnd ℂ (H i x) * B k i x := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  unfold formPairing
  simp only [hg, Finset.sum_add_distrib, e1, hp, mul_sub, Finset.sum_sub_distrib]
  ring

/-- **The Euler–Lagrange equation against the whole of `H¹`.** Let `f_1, …, f_m` be an
orthonormal `H¹` family with `B(·, f_k) = λ_k ⟨·, f_k⟩` on `H¹`, and let `u ∈ H¹` be orthogonal
to the family with `B((φ, H), (u, G)) = μ ⟨φ, u⟩` for every `H¹` pair orthogonal to the family.
Then this holds for every `H¹` pair. -/
theorem formPairing_eq_of_orthogonal {V : E3 → ℝ} {M : ℝ} (hVm : AEStronglyMeasurable V volume)
    (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M) {m : ℕ} {f : Fin m → E3 → ℂ}
    {g : Fin m → Fin 3 → E3 → ℂ} {ev : Fin m → ℝ} (hf : ∀ k, IsH1WithGradient (f k) (g k))
    (ho : IsOrthonormalFamily f)
    (heig : ∀ k (φ : E3 → ℂ) (H : Fin 3 → E3 → ℂ), IsH1WithGradient φ H →
      formPairing V (φ, H) (f k, g k) = (ev k : ℂ) * l2Inner φ (f k))
    {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (hu : IsH1WithGradient u G)
    (huf : ∀ k, l2Inner (f k) u = 0) {μ : ℝ}
    (hEL : ∀ (φ : E3 → ℂ) (H : Fin 3 → E3 → ℂ), IsH1WithGradient φ H →
      (∀ k, l2Inner (f k) φ = 0) → formPairing V (φ, H) (u, G) = (μ : ℂ) * l2Inner φ u)
    {φ : E3 → ℂ} {H : Fin 3 → E3 → ℂ} (hφ : IsH1WithGradient φ H) :
    formPairing V (φ, H) (u, G) = (μ : ℂ) * l2Inner φ u := by
  obtain ⟨φ', H', hφ', hφ'f, hpair⟩ := exists_orthogonal_decomposition hf ho hφ
  have h0 : ∀ k, l2Inner u (f k) = 0 := fun k ↦ by
    rw [l2Inner_conj_symm, huf k, map_zero]
  have h1 := (congrArg (formPairing V (u, G)) hpair).trans
    (formPairing_add_sum hVm hV0 hVM hu hφ' hf fun k ↦ l2Inner (f k) φ)
  have h2 : ∀ k, formPairing V (u, G) (f k, g k) = 0 := fun k ↦ by
    rw [heig k u G hu, h0 k, mul_zero]
  have hφ1 : φ = fun x ↦ φ' x + ∑ k, l2Inner (f k) φ * f k x := congrArg Prod.fst hpair
  have h3 := (congrArg (l2Inner u) hφ1).trans
    (l2Inner_add_sum_right hu.1 hφ'.1 (fun k ↦ (hf k).1) fun k ↦ l2Inner (f k) φ)
  simp only [h2, h0, mul_zero, Finset.sum_const_zero, add_zero] at h1 h3
  rw [formPairing_conj_symm, h1, formPairing_conj_symm, hEL φ' H' hφ' hφ'f, Complex.conj_conj,
    l2Inner_conj_symm φ u, h3, ← l2Inner_conj_symm]

/-- An eigenchain of `-Δ - V`: an orthonormal family `f_1, …, f_m ∈ H¹(ℝ³)` with weak gradients
`g_k` and negative numbers `λ_k`, with `B(·, f_k) = λ_k ⟨·, f_k⟩` on `H¹` and each `λ_k` at
most the infimum of `q` over the unit `H¹` functions orthogonal to the family. -/
structure IsEigenChain (V : E3 → ℝ) {m : ℕ} (f : Fin m → E3 → ℂ) (g : Fin m → Fin 3 → E3 → ℂ)
    (ev : Fin m → ℝ) : Prop where
  /-- Each member lies in `H¹(ℝ³)`. -/
  isH1 : ∀ k, IsH1WithGradient (f k) (g k)
  /-- The family is orthonormal. -/
  orthonormal : IsOrthonormalFamily f
  /-- The numbers are negative. -/
  neg : ∀ k, ev k < 0
  /-- The weak eigenvalue equation against every `H¹` pair. -/
  eigen : ∀ k (φ : E3 → ℂ) (H : Fin 3 → E3 → ℂ), IsH1WithGradient φ H →
    formPairing V (φ, H) (f k, g k) = (ev k : ℂ) * l2Inner φ (f k)
  /-- Each number is at most the infimum of `q` over the orthogonal complement. -/
  le_sInf : ∀ k, ev k ≤ sInf (formValue V '' unitConstraintSet f)

/-- Adding a function to the family shrinks the constraint set, so a negative infimum does not
decrease. -/
theorem sInf_le_sInf_snoc {V : E3 → ℝ} {M : ℝ} (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M)
    {m : ℕ} (f : Fin m → E3 → ℂ) (u : E3 → ℂ)
    (hμ : sInf (formValue V '' unitConstraintSet f) < 0) :
    sInf (formValue V '' unitConstraintSet f) ≤
      sInf (formValue V '' unitConstraintSet (Fin.snoc f u : Fin (m + 1) → E3 → ℂ)) := by
  have hsub : formValue V '' unitConstraintSet (Fin.snoc f u : Fin (m + 1) → E3 → ℂ) ⊆
      formValue V '' unitConstraintSet f := by
    refine Set.image_mono fun p hp ↦ ⟨hp.1, hp.2.1, fun j ↦ ?_⟩
    have h := hp.2.2 j.castSucc
    rwa [Fin.snoc_castSucc] at h
  rcases Set.eq_empty_or_nonempty
      (formValue V '' unitConstraintSet (Fin.snoc f u : Fin (m + 1) → E3 → ℂ)) with he | hne
  · rw [he, Real.sInf_empty]
    exact hμ.le
  · exact csInf_le_csInf (bddBelow_formValue hV0 hVM f) hne hsub

/-- A constrained minimiser orthogonal to an eigenchain extends it when the infimum is
negative. -/
theorem isEigenChain_snoc {V : E3 → ℝ} {M : ℝ} (hVm : AEStronglyMeasurable V volume)
    (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M) {m : ℕ} {f : Fin m → E3 → ℂ}
    {g : Fin m → Fin 3 → E3 → ℂ} {ev : Fin m → ℝ} (hc : IsEigenChain V f g ev) {u : E3 → ℂ}
    {G : Fin 3 → E3 → ℂ} (hp : (u, G) ∈ unitConstraintSet f)
    (hμ : sInf (formValue V '' unitConstraintSet f) < 0)
    (hEL : ∀ (φ : E3 → ℂ) (H : Fin 3 → E3 → ℂ), IsH1WithGradient φ H →
      (∀ k, l2Inner (f k) φ = 0) →
        formPairing V (φ, H) (u, G) =
          ((sInf (formValue V '' unitConstraintSet f) : ℝ) : ℂ) * l2Inner φ u) :
    IsEigenChain V (Fin.snoc f u : Fin (m + 1) → E3 → ℂ)
      (Fin.snoc g G : Fin (m + 1) → Fin 3 → E3 → ℂ)
      (Fin.snoc ev (sInf (formValue V '' unitConstraintSet f)) : Fin (m + 1) → ℝ) := by
  have hu : IsH1WithGradient u G := hp.1
  have hu1 : ∫ x, ‖u x‖ ^ 2 = 1 := hp.2.1
  have huf : ∀ k, l2Inner (f k) u = 0 := hp.2.2
  have hmono := sInf_le_sInf_snoc hV0 hVM f u hμ
  refine ⟨fun k ↦ ?_, fun j k ↦ ?_, fun k ↦ ?_, fun k φ H hφ ↦ ?_, fun k ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp only [Fin.snoc_last]
      exact hu
    · simp only [Fin.snoc_castSucc]
      exact hc.isH1 j
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · rw [Fin.snoc_last, if_pos rfl, l2Inner_self, hu1, Complex.ofReal_one]
    · rw [Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_lt_last k').ne',
        l2Inner_conj_symm, huf k', map_zero]
    · rw [Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_lt_last j').ne, huf j']
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hc.orthonormal j' k']
      exact if_congr Fin.castSucc_inj.symm rfl rfl
  · refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [Fin.snoc_last]
      exact hμ
    · rw [Fin.snoc_castSucc]
      exact hc.neg j
  · refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp only [Fin.snoc_last]
      exact formPairing_eq_of_orthogonal hVm hV0 hVM hc.isH1 hc.orthonormal hc.eigen hu huf hEL hφ
    · simp only [Fin.snoc_castSucc]
      exact hc.eigen j φ H hφ
  · refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [Fin.snoc_last]
      exact hmono
    · rw [Fin.snoc_castSucc]
      exact (hc.le_sInf j).trans hmono

/-- **Iterated minimisation.** For `V` measurable with `0 ≤ V ≤ M` and `V = 0` outside the
ball `‖x‖ ≤ R`, and every `n`: there is an eigenchain of length `m ≤ n` with `m = n` or with a
nonnegative infimum of `q` over the unit `H¹` functions orthogonal to it. -/
theorem exists_isEigenChain {V : E3 → ℝ} {M R : ℝ} (hVm : AEStronglyMeasurable V volume)
    (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M) (hVR : ∀ x, R < ‖x‖ → V x = 0) (n : ℕ) :
    ∃ (m : ℕ) (f : Fin m → E3 → ℂ) (g : Fin m → Fin 3 → E3 → ℂ) (ev : Fin m → ℝ),
      IsEigenChain V f g ev ∧ m ≤ n ∧
        (m = n ∨ 0 ≤ sInf (formValue V '' unitConstraintSet f)) := by
  induction n with
  | zero =>
    exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0,
      ⟨fun k ↦ k.elim0, fun j ↦ j.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0⟩,
      le_rfl, Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨m, f, g, ev, hc, hmn, hor⟩ := ih
    by_cases h0 : 0 ≤ sInf (formValue V '' unitConstraintSet f)
    · exact ⟨m, f, g, ev, hc, hmn.trans n.le_succ, Or.inr h0⟩
    · have hμ : sInf (formValue V '' unitConstraintSet f) < 0 := not_le.mp h0
      obtain rfl : m = n := hor.resolve_right h0
      obtain ⟨u, G, hp, -, hEL⟩ :=
        exists_formValue_eq_sInf_and_euler_lagrange hVm hV0 hVM hVR f (fun k ↦ (hc.isH1 k).1) hμ
      exact ⟨_, _, _, _, isEigenChain_snoc hVm hV0 hVM hc hp hμ hEL, le_rfl, Or.inl rfl⟩

/-- The algebra of an orthogonal expansion: from `a = b + Σ c_k x_k`, `b' = d + Σ c_k y_k`,
`b = conj b'`, `d = conj d`, `x_k = λ_k conj(c_k)` and `y_k = 0`: `a = d + Σ λ_k |c_k|²`. -/
theorem eq_add_sum_of_conj_symm {m : ℕ} {a b b' d : ℂ} {x y c : Fin m → ℂ} {ev : Fin m → ℝ}
    (h1 : a = b + ∑ k, c k * x k) (h2 : b' = d + ∑ k, c k * y k)
    (h3 : b = starRingEnd ℂ b') (h4 : d = starRingEnd ℂ d)
    (hx : ∀ k, x k = (ev k : ℂ) * starRingEnd ℂ (c k)) (hy : ∀ k, y k = 0) :
    a = d + ∑ k, ((ev k * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
  have hs : ∑ k, c k * x k = ∑ k, ((ev k * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hx k, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
    ring
  have hz : ∑ k, c k * y k = 0 := Finset.sum_eq_zero fun k _ ↦ by rw [hy k, mul_zero]
  rw [h1, hs, h3, h2, hz, add_zero, ← h4]

/-- **The orthogonal expansion of `q` and of `∫ |·|²`.** For an eigenchain `f` and `v ∈ H¹`
with `v = w + Σ_k c_k f_k`, `c_k = ⟨f_k, v⟩`, `w ∈ H¹`, `w ⊥ f`:
`q(v) = q(w) + Σ_k λ_k |c_k|²` and `∫ |v|² = ∫ |w|² + Σ_k |c_k|²`. -/
theorem formValue_eq_add_sum {V : E3 → ℝ} {M : ℝ} (hVm : AEStronglyMeasurable V volume)
    (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M) {m : ℕ} {f : Fin m → E3 → ℂ}
    {g : Fin m → Fin 3 → E3 → ℂ} {ev : Fin m → ℝ} (hc : IsEigenChain V f g ev) {v : E3 → ℂ}
    {Hv : Fin 3 → E3 → ℂ} (hv : IsH1WithGradient v Hv) {w : E3 → ℂ} {Hw : Fin 3 → E3 → ℂ}
    (hw : IsH1WithGradient w Hw) (hwf : ∀ k, l2Inner (f k) w = 0)
    (hpair : (v, Hv) = (fun x ↦ w x + ∑ k, l2Inner (f k) v * f k x,
      fun i x ↦ Hw i x + ∑ k, l2Inner (f k) v * g k i x)) :
    formValue V (v, Hv) = formValue V (w, Hw) + ∑ k, ev k * ‖l2Inner (f k) v‖ ^ 2 ∧
      ∫ x, ‖v x‖ ^ 2 = (∫ x, ‖w x‖ ^ 2) + ∑ k, ‖l2Inner (f k) v‖ ^ 2 := by
  have h0 : ∀ k, l2Inner w (f k) = 0 := fun k ↦ by rw [l2Inner_conj_symm, hwf k, map_zero]
  have hv1 : v = fun x ↦ w x + ∑ k, l2Inner (f k) v * f k x := congrArg Prod.fst hpair
  constructor
  · have hC := eq_add_sum_of_conj_symm (ev := ev)
      ((congrArg (formPairing V (v, Hv)) hpair).trans
        (formPairing_add_sum hVm hV0 hVM hv hw hc.isH1 fun k ↦ l2Inner (f k) v))
      ((congrArg (formPairing V (w, Hw)) hpair).trans
        (formPairing_add_sum hVm hV0 hVM hw hw hc.isH1 fun k ↦ l2Inner (f k) v))
      (formPairing_conj_symm V _ _) (formPairing_conj_symm V _ _)
      (fun k ↦ by rw [hc.eigen k v Hv hv, l2Inner_conj_symm v (f k)])
      (fun k ↦ by rw [hc.eigen k w Hw hw, h0 k, mul_zero])
    rw [formPairing_self, formPairing_self] at hC
    exact_mod_cast hC
  · have hC := eq_add_sum_of_conj_symm (ev := fun _ ↦ (1 : ℝ))
      ((congrArg (l2Inner v) hv1).trans
        (l2Inner_add_sum_right hv.1 hw.1 (fun k ↦ (hc.isH1 k).1) fun k ↦ l2Inner (f k) v))
      ((congrArg (l2Inner w) hv1).trans
        (l2Inner_add_sum_right hw.1 hw.1 (fun k ↦ (hc.isH1 k).1) fun k ↦ l2Inner (f k) v))
      (l2Inner_conj_symm _ _) (l2Inner_conj_symm _ _)
      (fun k ↦ by simp only [l2Inner_conj_symm v (f k), Complex.ofReal_one, one_mul])
      (fun k ↦ h0 k)
    rw [l2Inner_self, l2Inner_self] at hC
    simp only [one_mul] at hC
    exact_mod_cast hC

/-- `⟨[a], [b]⟩ = ⟨a, b⟩` for the classes in `L²(ℝ³)`. -/
theorem inner_toLp_eq_l2Inner {a b : E3 → ℂ} (ha : MemLp a 2) (hb : MemLp b 2) :
    inner ℂ (ha.toLp a) (hb.toLp b) = l2Inner a b := by
  rw [inner_eq_l2Inner]
  unfold l2Inner
  refine integral_congr_ae ?_
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- **Bessel's inequality.** For orthonormal `u_1, …, u_N ∈ L²(ℝ³)` and `a ∈ L²(ℝ³)`:
`Σ_j |⟨a, u_j⟩|² ≤ ∫ |a|²`. -/
theorem sum_norm_l2Inner_sq_le {N : ℕ} {u : Fin N → E3 → ℂ} (hu : ∀ j, MemLp (u j) 2)
    (ho : IsOrthonormalFamily u) {a : E3 → ℂ} (ha : MemLp a 2) :
    ∑ j, ‖l2Inner a (u j)‖ ^ 2 ≤ ∫ x, ‖a x‖ ^ 2 := by
  have hon : Orthonormal ℂ (fun j ↦ (hu j).toLp (u j)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_toLp_eq_l2Inner]
    exact ho i j
  have h := hon.sum_inner_products_le (x := ha.toLp a) (s := Finset.univ)
  rw [norm_toLp_sq] at h
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans_le h
  rw [inner_toLp_eq_l2Inner, l2Inner_conj_symm a (u j), Complex.norm_conj]

/-- The arithmetic of the Ky Fan bound: from `ν nw_j + Σ_k λ_k s_jk ≤ q_j`,
`nw_j + Σ_k s_jk = 1`, `Σ_j s_jk ≤ 1`, `λ_k ≤ ν` and `m ν ≤ N ν`: `Σ_k λ_k ≤ Σ_j q_j`. -/
theorem sum_le_of_weighted_bessel {N m : ℕ} {q nw : Fin N → ℝ} {s : Fin N → Fin m → ℝ}
    {ev : Fin m → ℝ} {ν : ℝ} (hq : ∀ j, ν * nw j + ∑ k, ev k * s j k ≤ q j)
    (hn : ∀ j, nw j + ∑ k, s j k = 1) (hs : ∀ k, ∑ j, s j k ≤ 1) (hev : ∀ k, ev k ≤ ν)
    (hν : (m : ℝ) * ν ≤ N * ν) :
    ∑ k, ev k ≤ ∑ j, q j := by
  have h1 : ∀ j, ν + ∑ k, (ev k - ν) * s j k ≤ q j := fun j ↦ by
    have e : ∑ k, (ev k - ν) * s j k = ∑ k, ev k * s j k - ν * ∑ k, s j k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have e2 : ν * nw j = ν - ν * ∑ k, s j k := by
      rw [show nw j = 1 - ∑ k, s j k by linarith [hn j]]
      ring
    linarith [hq j]
  have h2 : ∀ k, ev k - ν ≤ ∑ j, (ev k - ν) * s j k := fun k ↦ by
    rw [← Finset.mul_sum]
    nlinarith [mul_nonneg (sub_nonneg.2 (hev k)) (sub_nonneg.2 (hs k))]
  have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h1 j
  have h4 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ h2 k
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_comm] at h3
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h4
  linarith

/-- **The Ky Fan bound.** For an eigenchain `f_1, …, f_m`, `μ` the infimum of `q` over the unit
`H¹` functions orthogonal to it and `ν = min(μ, 0)` with `m ν ≤ N ν`: every orthonormal
`u_1, …, u_N ∈ H¹(ℝ³)` has `Σ_k λ_k ≤ Σ_j q(u_j)`. -/
theorem sum_le_sum_formValue {V : E3 → ℝ} {M : ℝ} (hVm : AEStronglyMeasurable V volume)
    (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M) {m : ℕ} {f : Fin m → E3 → ℂ}
    {g : Fin m → Fin 3 → E3 → ℂ} {ev : Fin m → ℝ} (hc : IsEigenChain V f g ev) {N : ℕ}
    {u : Fin N → E3 → ℂ} {G : Fin N → Fin 3 → E3 → ℂ} (hu : ∀ j, IsH1WithGradient (u j) (G j))
    (ho : IsOrthonormalFamily u)
    (hmN : (m : ℝ) * min (sInf (formValue V '' unitConstraintSet f)) 0 ≤
      N * min (sInf (formValue V '' unitConstraintSet f)) 0) :
    ∑ k, ev k ≤ ∑ j, formValue V (u j, G j) := by
  choose w Hw hw hwf hpair using fun j ↦
    exists_orthogonal_decomposition hc.isH1 hc.orthonormal (hu j)
  have hexp := fun j ↦ formValue_eq_add_sum hVm hV0 hVM hc (hu j) (hw j) (hwf j) (hpair j)
  have hν : min (sInf (formValue V '' unitConstraintSet f)) 0 ≤
      sInf (formValue V '' unitConstraintSet f) := min_le_left _ _
  refine sum_le_of_weighted_bessel (nw := fun j ↦ ∫ x, ‖w j x‖ ^ 2)
    (s := fun j k ↦ ‖l2Inner (f k) (u j)‖ ^ 2) (fun j ↦ ?_) (fun j ↦ ?_) (fun k ↦ ?_)
    (fun k ↦ le_min (hc.le_sInf k) (hc.neg k).le) hmN
  · rw [(hexp j).1]
    have h1 := sInf_mul_le_formValue hV0 hVM f (hw j) (hwf j)
    have h2 := mul_le_mul_of_nonneg_right hν
      (integral_nonneg (μ := volume) fun x ↦ sq_nonneg ‖w j x‖)
    linarith
  · have h1 : l2Inner (u j) (u j) = 1 := by rw [ho j j, if_pos rfl]
    rw [l2Inner_self] at h1
    have h2 : ∫ x, ‖u j x‖ ^ 2 = 1 := by exact_mod_cast h1
    linarith [(hexp j).2]
  · have h1 : l2Inner (f k) (f k) = 1 := by rw [hc.orthonormal k k, if_pos rfl]
    rw [l2Inner_self] at h1
    have h2 : ∫ x, ‖f k x‖ ^ 2 = 1 := by exact_mod_cast h1
    have h := sum_norm_l2Inner_sq_le (fun j ↦ (hu j).1) ho (hc.isH1 k).1
    rw [h2] at h
    exact h

/-- A weak eigenfunction stays one after a change on a null set. -/
theorem isWeakEigenfunction_of_ae_eq {V : E3 → ℝ} {E : ℝ} {u v : E3 → ℂ}
    (h : IsWeakEigenfunction V E u) (huv : u =ᵐ[volume] v) : IsWeakEigenfunction V E v := by
  obtain ⟨G, ⟨⟨hu2, hG⟩, hVi⟩, hEq⟩ := h
  refine ⟨G, ⟨⟨MemLp.ae_eq huv hu2, fun i ↦ ⟨(hG i).1, fun ψ hψ hψc ↦ ?_⟩⟩, ?_⟩,
    fun φ H hφ ↦ ?_⟩
  · rw [← (hG i).2 ψ hψ hψc]
    refine integral_congr_ae ?_
    filter_upwards [huv] with x hx
    rw [hx]
  · refine hVi.congr ?_
    filter_upwards [huv] with x hx
    rw [hx]
  · have e1 : ∫ x, (V x : ℂ) * (starRingEnd ℂ (φ x) * v x) =
        ∫ x, (V x : ℂ) * (starRingEnd ℂ (φ x) * u x) := by
      refine integral_congr_ae ?_
      filter_upwards [huv] with x hx
      rw [hx]
    have e2 : ∫ x, starRingEnd ℂ (φ x) * v x = ∫ x, starRingEnd ℂ (φ x) * u x := by
      refine integral_congr_ae ?_
      filter_upwards [huv] with x hx
      rw [hx]
    rw [e1, e2]
    exact hEq φ H hφ

/-- Orthonormal vectors of the eigenspace of `E` number at most the multiplicity of `E`. -/
theorem card_le_eigenMultiplicity {V : E3 → ℝ} {E : ℝ} {ι : Type} (s : Finset ι)
    (v : ι → Lp ℂ 2 (volume : Measure E3)) (hv : Orthonormal ℂ (fun k : s ↦ v k))
    (hE : ∀ k ∈ s, v k ∈ eigenspace V E) : (s.card : ENNReal) ≤ eigenMultiplicity V E := by
  let w : s → eigenspace V E := fun k ↦ ⟨v k, hE k k.2⟩
  have hw : LinearIndependent ℂ w :=
    LinearIndependent.of_comp (eigenspace V E).subtype hv.linearIndependent
  have h1 := OrderHomClass.mono Cardinal.toENat hw.cardinal_le_rank
  rw [Cardinal.mk_coe_finset, Cardinal.toENat_nat] at h1
  unfold eigenMultiplicity
  rw [← ENat.toENNReal_coe]
  exact ENat.toENNReal_le.mpr h1

/-- **COUNT.** Orthonormal weak eigenfunctions `f_1, …, f_m` with negative eigenvalues `λ_k`
satisfy `Σ_k |λ_k| ≤ Σ|λ_j|`, the sum of the negative eigenvalues counted with multiplicity. -/
theorem sum_ofReal_neg_le_negEigenvalueSum {V : E3 → ℝ} {m : ℕ} {f : Fin m → E3 → ℂ}
    (hf : ∀ k, MemLp (f k) 2) (ho : IsOrthonormalFamily f) {ev : Fin m → ℝ}
    (hev : ∀ k, ev k < 0) (heig : ∀ k, IsWeakEigenfunction V (ev k) (f k)) :
    ∑ k, ENNReal.ofReal (-ev k) ≤ negEigenvalueSum V := by
  classical
  have hon : Orthonormal ℂ (fun k ↦ (hf k).toLp (f k)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_toLp_eq_l2Inner]
    exact ho i j
  let e : Fin m → Set.Iio (0 : ℝ) := fun k ↦ ⟨ev k, hev k⟩
  have h1 : ∑ k, ENNReal.ofReal (-ev k) = ∑ k, ENNReal.ofReal |((e k : Set.Iio (0 : ℝ)) : ℝ)| :=
    Finset.sum_congr rfl fun k _ ↦ by
      change ENNReal.ofReal (-ev k) = ENNReal.ofReal |ev k|
      rw [abs_of_neg (hev k)]
  rw [h1, Finset.sum_comp (fun b : Set.Iio (0 : ℝ) ↦ ENNReal.ofReal |(b : ℝ)|) e]
  refine le_trans (Finset.sum_le_sum fun b _ ↦ ?_) (ENNReal.sum_le_tsum _)
  rw [nsmul_eq_mul, mul_comm]
  gcongr
  refine card_le_eigenMultiplicity _ (fun k ↦ (hf k).toLp (f k))
    (hon.comp _ Subtype.val_injective) fun k hk ↦ Submodule.subset_span ?_
  have hk' : ev k = b := congrArg Subtype.val (Finset.mem_filter.mp hk).2
  exact isWeakEigenfunction_of_ae_eq (by rw [← hk']; exact heig k) (hf k).coeFn_toLp.symm

/-- **The Ky Fan lower bound.** For `V` measurable with `0 ≤ V ≤ M` and `V = 0` outside the ball
`‖x‖ ≤ R`, and orthonormal `u_1, …, u_N ∈ H¹(ℝ³)` with weak gradients `G_j`:
`Σ_j (∫ V |u_j|² - ∫ |∇u_j|²) ≤ Σ|λ_j|`, the sum of the negative eigenvalues of `-Δ - V` counted
with multiplicity. -/
theorem ofReal_sum_neg_formValue_le_negEigenvalueSum {V : E3 → ℝ} {M R : ℝ}
    (hVm : AEStronglyMeasurable V volume) (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M)
    (hVR : ∀ x, R < ‖x‖ → V x = 0) {N : ℕ} (u : Fin N → E3 → ℂ) (G : Fin N → Fin 3 → E3 → ℂ)
    (hu : ∀ j, IsH1WithGradient (u j) (G j)) (ho : IsOrthonormalFamily u) :
    ENNReal.ofReal (∑ j, ((∫ x, V x * ‖u j x‖ ^ 2) - ∑ i : Fin 3, ∫ x, ‖G j i x‖ ^ 2)) ≤
      negEigenvalueSum V := by
  obtain ⟨m, f, g, ev, hc, -, hstop⟩ := exists_isEigenChain hVm hV0 hVM hVR N
  have hν : (m : ℝ) * min (sInf (formValue V '' unitConstraintSet f)) 0 ≤
      N * min (sInf (formValue V '' unitConstraintSet f)) 0 := by
    rcases hstop with h | h
    · subst h
      exact le_rfl
    · simp [min_eq_right h]
  have hKF := sum_le_sum_formValue hVm hV0 hVM hc hu ho hν
  have heig : ∀ k, IsWeakEigenfunction V (ev k) (f k) := fun k ↦
    ⟨g k, ⟨hc.isH1 k, integrable_potential_mul_sq hVm hV0 hVM (hc.isH1 k).1⟩,
      fun φ H hφ ↦ hc.eigen k φ H hφ.1⟩
  have hsum : ∑ j, ((∫ x, V x * ‖u j x‖ ^ 2) - ∑ i : Fin 3, ∫ x, ‖G j i x‖ ^ 2) =
      -∑ j, formValue V (u j, G j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      change _ = -((∑ i : Fin 3, ∫ x, ‖G j i x‖ ^ 2) - ∫ x, V x * ‖u j x‖ ^ 2)
      ring
  calc ENNReal.ofReal (∑ j, ((∫ x, V x * ‖u j x‖ ^ 2) - ∑ i : Fin 3, ∫ x, ‖G j i x‖ ^ 2))
      ≤ ENNReal.ofReal (∑ k, -ev k) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hsum, Finset.sum_neg_distrib]
        linarith
    _ = ∑ k, ENNReal.ofReal (-ev k) :=
        ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by linarith [hc.neg k]
    _ ≤ negEigenvalueSum V :=
        sum_ofReal_neg_le_negEigenvalueSum (fun k ↦ (hc.isH1 k).1) hc.orthonormal hc.neg heig

end LiebThirringSum
