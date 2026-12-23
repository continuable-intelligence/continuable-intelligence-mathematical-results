import DepolarizingThreshold.ConeLaw

/-! The cloner point as a factor of every tensor power below it.

For `k : ℝ` the weight scale `M_k` is the linear map on one qubit with site kernel
`χ_k(y, y', a, b) = k [y = a][y' = b] + ((1 - k)/2) [y = y'][a = b]`, that is
`M_k(X) = k X + ((1 - k)/2) (tr X) 1`: it fixes `1` and multiplies `X, Y, Z` by `k`. For `k > 1`
it is not completely positive. Its `m`-site power `weightScale k m` (kernel `∏_i χ_k`) multiplies
a Pauli string of weight `w` by `k^w` (`weightScale_pauliStr`). The Heisenberg kernel of `D_p` is
`χ_η` with `η = 1 - 4p/3` (`heisKernel_depolarizing`), and site kernels contract multiplicatively
(`scaleKernel_contract`). Hence `Φ_p^{⊗m} = Φ_q^{⊗m} ∘ M_k^{⊗m}` whenever `η_p = η_q k`, for every
`m` (`adjointMap_krausPow_depol_weightScale`), and at the cloner point `q = 1/4`, `k = 3 η_{p₀}/2`
(`krausPow_depol_eq_quarter_comp`).

The absence of a parity cone reduces to the cloner point: `HasParityCone` fails on all of
`[0, 1/4)` exactly when it fails arbitrarily close below `1/4`
(`forall_not_hasParityCone_iff_near_quarter`), since `HasParityCone p₀` is the Schwarz test of
every tensor power (`hasParityCone_iff_schwarzTest`) and the test is monotone in the noise.

In multiplier form (`schwarzMultiplier_weightScale`):
`T_m(η k) = D_k T_m[A_η ∘ B_k, c_η] D_k`, `D_k = diag(c_k^{⊗m})`, `B_k(a, b) = k^{-ν(a, b)}`.
So the Schwarz test of `D_{p₀}^{⊗m}` follows from positivity of
`T_m[A_{2/3} ∘ B_k, c_{2/3}] ∘ G_ρ` with `k = 3 η_{p₀}/2` (`schwarzTest_of_weightSlack`): the
cloner multiplier `T_m(2/3)` minus a deficit that grows with the overlap weight of two strings. -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

/-! ### The weight scale -/

/-- The site kernel `χ_k(y, y', a, b) = k [y = a][y' = b] + ((1 - k)/2) [y = y'][a = b]`. -/
noncomputable def scaleKernel (k : ℝ) (y y' a b : Fin 2) : ℂ :=
  (if y = a ∧ y' = b then (k : ℂ) else 0) +
    (if y = y' ∧ a = b then (((1 - k) / 2 : ℝ) : ℂ) else 0)

/-- The weight scale on `m` qubits: the linear map with kernel `∏_i χ_k`. -/
noncomputable def weightScale (k : ℝ) (m : ℕ) (X : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  of fun a b => ∑ y, ∑ y', X y y' * ∏ i, scaleKernel k (y i) (y' i) (a i) (b i)

/-- Site kernels contract multiplicatively:
`∑_{u u'} χ_k(y, y', u, u') χ_l(u, u', a, b) = χ_{k l}(y, y', a, b)`. -/
theorem scaleKernel_contract (k l : ℝ) (y y' a b : Fin 2) :
    ∑ u, ∑ u', scaleKernel k y y' u u' * scaleKernel l u u' a b = scaleKernel (k * l) y y' a b := by
  fin_cases y <;> fin_cases y' <;> fin_cases a <;> fin_cases b <;>
    simp [scaleKernel, Fin.sum_univ_two] <;> ring

/-- The Heisenberg kernel of `D_p` is the weight-scale kernel at `η = 1 - 4p/3`. -/
theorem heisKernel_depolarizing {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (y y' a b : Fin 2) :
    heisKernel (depolarizing p) y y' a b = scaleKernel (1 - 4 * p / 3) y y' a b := by
  have e := congrFun (congrFun (adjointMap_depolarizing h0 h1 (Matrix.single y y' 1)) a) b
  have hl : ∑ x, ∑ x', Matrix.single y y' (1 : ℂ) x x' * heisKernel (depolarizing p) x x' a b =
      heisKernel (depolarizing p) y y' a b := by
    rw [Finset.sum_eq_single y, Finset.sum_eq_single y']
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
    · intro x _ hx
      exact Finset.sum_eq_zero fun x' _ => by simp [Ne.symm hx]
    · simp
  rw [adjointMap_apply, hl] at e
  rw [e]
  fin_cases y <;> fin_cases y' <;> fin_cases a <;> fin_cases b <;>
    simp [scaleKernel, trace]

/-- The product of site kernels at `k l` is the contraction of the products at `k` and at `l`. -/
theorem prod_scaleKernel_mul {m : ℕ} (k l : ℝ) (y y' a b : Fin m → Fin 2) :
    ∏ i, scaleKernel (k * l) (y i) (y' i) (a i) (b i) =
      ∑ u : Fin m → Fin 2, ∑ u' : Fin m → Fin 2, (∏ i, scaleKernel k (y i) (y' i) (u i) (u' i)) *
        ∏ i, scaleKernel l (u i) (u' i) (a i) (b i) := by
  simp_rw [← scaleKernel_contract k l]
  rw [Fintype.prod_sum (fun (i : Fin m) (c : Fin 2) =>
    ∑ c', scaleKernel k (y i) (y' i) c c' * scaleKernel l c c' (a i) (b i))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.prod_sum (fun (i : Fin m) (c' : Fin 2) =>
    scaleKernel k (y i) (y' i) (u i) c' * scaleKernel l (u i) c' (a i) (b i))]
  simp only [Finset.prod_mul_distrib]

/-- `Φ_p^{⊗m} = Φ_q^{⊗m} ∘ M_k^{⊗m}` in the Heisenberg picture when `η_p = η_q k`, for every `m`. -/
theorem adjointMap_krausPow_depol_weightScale {p q k : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h : 1 - 4 * p / 3 = (1 - 4 * q / 3) * k) (m : ℕ)
    (X : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    adjointMap (krausPow (depolarizing p) m) X =
      adjointMap (krausPow (depolarizing q) m) (weightScale k m X) := by
  ext a b
  rw [adjointMap_krausPow_apply, adjointMap_krausPow_apply]
  simp only [heisKernel_depolarizing hp0 hp1, heisKernel_depolarizing hq0 hq1, weightScale,
    of_apply]
  rw [show (1 - 4 * p / 3 : ℝ) = k * (1 - 4 * q / 3) by rw [h]; ring]
  simp_rw [prod_scaleKernel_mul k (1 - 4 * q / 3), Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ y : Fin m → Fin 2, ∑ u : Fin m → Fin 2, ∑ u' : Fin m → Fin 2, ∑ y' : Fin m → Fin 2,
          X y y' * ((∏ i, scaleKernel k (y i) (y' i) (u i) (u' i)) *
          ∏ i, scaleKernel (1 - 4 * q / 3) (u i) (u' i) (a i) (b i)) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun y' _ => ?_
      ring

/-- The cloner point is a factor of every tensor power below it:
`Φ_{p₀}^{⊗m} = Φ_{1/4}^{⊗m} ∘ M_k^{⊗m}` with `k = 3 η_{p₀}/2`, for every `m` and `X`. -/
theorem krausPow_depol_eq_quarter_comp {p₀ : ℝ} (h0 : 0 ≤ p₀) (h1 : p₀ ≤ 1) (m : ℕ)
    (X : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    adjointMap (krausPow (depolarizing p₀) m) X =
      adjointMap (krausPow (depolarizing (1 / 4)) m)
        (weightScale (3 * (1 - 4 * p₀ / 3) / 2) m X) :=
  adjointMap_krausPow_depol_weightScale h0 h1 (by norm_num) (by norm_num) (by ring) m X

/-! ### The weight grading -/

/-- The weight scale acts site by site on a string operator. -/
theorem weightScale_tensorStr (k : ℝ) {m : ℕ} (X : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    weightScale k m (tensorStr X) =
      tensorStr fun i => of fun a b => ∑ u, ∑ u', X i u u' * scaleKernel k u u' a b := by
  ext a b
  simp only [weightScale, tensorStr, of_apply]
  rw [Fintype.prod_sum (fun (i : Fin m) (u : Fin 2) =>
    ∑ u', X i u u' * scaleKernel k u u' (a i) (b i))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_sum
    (fun (i : Fin m) (u' : Fin 2) => X i (y i) u' * scaleKernel k (y i) u' (a i) (b i))]
  simp only [Finset.prod_mul_distrib]

/-- One site: `M_k(σ_a) = c_k(a) σ_a`, `c_k = (1, k, k, k)`. -/
theorem scale_pauli (k : ℝ) (j : Fin 4) :
    (of fun a b => ∑ u, ∑ u', pauli j u u' * scaleKernel k u u' a b) =
      ((depolSiteC k j : ℝ) : ℂ) • pauli j := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [scaleKernel, Fin.sum_univ_two, pauli, depolSiteC] <;> ring

/-- The weight grading: `M_k^{⊗m}(σ_P) = k^{wt P} σ_P`, written `∏_i c_k(P i)`. -/
theorem weightScale_pauliStr (k : ℝ) {m : ℕ} (P : Fin m → Fin 4) :
    weightScale k m (pauliStr P) = ((∏ i, depolSiteC k (P i) : ℝ) : ℂ) • pauliStr P := by
  rw [pauliStr, weightScale_tensorStr]
  simp_rw [scale_pauli]
  rw [tensorStr_smul]
  push_cast
  rfl

/-- At `k = 1` the weight scale is the identity. -/
theorem weightScale_one {m : ℕ} (X : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    weightScale 1 m X = X := by
  ext a b
  have hk : ∀ y y' : Fin m → Fin 2, ∏ i, scaleKernel 1 (y i) (y' i) (a i) (b i) =
      if y = a then (if y' = b then 1 else 0) else 0 := by
    intro y y'
    split_ifs with hy hy'
    · subst hy
      subst hy'
      simp [scaleKernel]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy'
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [scaleKernel, hi])
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [scaleKernel, hi])
  simp [weightScale, hk]

/-- Satisfiability witness of the hypotheses of `krausPow_depol_eq_quarter_comp`: at `p₀ = 1/4` the
scale is `k = 1` and the factorization is the identity. -/
theorem krausPow_depol_eq_quarter_comp_witness (m : ℕ)
    (X : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    adjointMap (krausPow (depolarizing (1 / 4)) m) X =
      adjointMap (krausPow (depolarizing (1 / 4)) m) (weightScale 1 m X) := by
  have h := krausPow_depol_eq_quarter_comp (p₀ := 1 / 4) (by norm_num) (by norm_num) m X
  rwa [show (3 * (1 - 4 * (1 / 4 : ℝ) / 3) / 2) = 1 by norm_num] at h

/-! ### The absence of a parity cone reduced to the cloner point -/

/-- If the parity cone fails arbitrarily close below `1/4`, it fails on all of `[0, 1/4)`:
`HasParityCone p₀` is the Schwarz test of every tensor power, which is monotone in the noise. -/
theorem forall_not_hasParityCone_of_near_quarter
    (h : ∀ δ : ℝ, 0 < δ → ∃ p : ℝ, 1 / 4 - δ < p ∧ p < 1 / 4 ∧ ¬HasParityCone p) :
    ∀ p₀ : ℝ, 0 ≤ p₀ → p₀ < 1 / 4 → ¬HasParityCone p₀ := by
  intro p₀ h0 hlt hN
  obtain ⟨p, hp1, hp2, hnp⟩ := h (1 / 4 - p₀) (by linarith)
  have hTS := (hasParityCone_iff_schwarzTest h0 (by linarith) (by intro e; linarith)).mp hN
  exact hnp ((hasParityCone_iff_schwarzTest (by linarith) (by linarith) (by intro e; linarith)).mpr
    (schwarzTest_all_mono h0 (by linarith) (by linarith) hTS))

/-- The absence of a parity cone at every `p₀ < 1/4` is exactly the failure of the cone arbitrarily
close below the cloner point. -/
theorem forall_not_hasParityCone_iff_near_quarter :
    (∀ p₀ : ℝ, 0 ≤ p₀ → p₀ < 1 / 4 → ¬HasParityCone p₀) ↔
      ∀ δ : ℝ, 0 < δ → ∃ p : ℝ, 1 / 4 - δ < p ∧ p < 1 / 4 ∧ ¬HasParityCone p := by
  constructor
  · intro h δ hδ
    have hm : 0 < min δ (1 / 4) := lt_min hδ (by norm_num)
    have hl := min_le_left δ (1 / 4)
    have hr := min_le_right δ (1 / 4)
    exact ⟨1 / 4 - min δ (1 / 4) / 2, by linarith, by linarith, h _ (by linarith) (by linarith)⟩
  · exact forall_not_hasParityCone_of_near_quarter

/-! ### The cloner multiplier with a weight-graded deficit -/

/-- On one site `A_{η k} = (c_k c_kᵀ) ∘ A_η ∘ B_k`, with `B_k(a, b) = k^{-ν(a, b)}`,
`ν(a, b) = [a ≠ 0] + [b ≠ 0] - [a ≠ b]`. -/
theorem depolSiteA_mul_eq {η k : ℝ} (hk : k ≠ 0) (a b : Fin 4) :
    depolSiteA (η * k) a b =
      depolSiteC k a * depolSiteC k b * (depolSiteA η ⊙ depolSiteB k) a b := by
  fin_cases a <;> fin_cases b <;> simp [depolSiteA, depolSiteB, depolSiteC] <;> field_simp

theorem depolSiteC_mul_eq (η k : ℝ) (a : Fin 4) :
    depolSiteC (η * k) a = depolSiteC k a * depolSiteC η a := by
  unfold depolSiteC
  split_ifs <;> ring

/-- `T_m(η k) = D_k T_m[A_η ∘ B_k, c_η] D_k` entrywise, `D_k = diag(c_k^{⊗m})`, for every `m`.
At `η = 2/3` the bracket is `T_m(2/3) - R_{k,m}` with
`R_{k,m}(P, Q) = χ(P, Q) (2/3)^{d(P, Q)} (1 - k^{-ν(P, Q)})`. -/
theorem schwarzMultiplier_weightScale {η k : ℝ} (hk : k ≠ 0) (m : ℕ) (P Q : Fin m → Fin 4) :
    schwarzMultiplier pauliSign (depolSiteA (η * k)) (depolSiteC (η * k)) m P Q =
      (∏ i, depolSiteC k (P i)) * (∏ i, depolSiteC k (Q i)) *
        schwarzMultiplier pauliSign (depolSiteA η ⊙ depolSiteB k) (depolSiteC η) m P Q := by
  simp only [schwarzMultiplier, strProd, of_apply, hadamard_apply, depolSiteA_mul_eq hk,
    depolSiteC_mul_eq, Finset.prod_mul_distrib]
  ring_nf

/-- The weight-graded slack at the cloner point gives the Schwarz test below it: with
`k = 3 η_{p₀}/2`, positivity of `T_m[A_{2/3} ∘ B_k, c_{2/3}] ∘ G_ρ` for every state gives the test
of `D_{p₀}^{⊗m}`. -/
theorem schwarzTest_of_weightSlack {p₀ : ℝ} (h0 : 0 ≤ p₀) (h1 : p₀ < 3 / 4) {m : ℕ}
    (hT : ∀ ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ, ρ.PosSemidef →
      (((schwarzMultiplier pauliSign
        (depolSiteA (2 / 3) ⊙ depolSiteB (3 * (1 - 4 * p₀ / 3) / 2)) (depolSiteC (2 / 3)) m).map
          ((↑) : ℝ → ℂ)) ⊙ pauliGram ρ).PosSemidef) :
    SchwarzTest (krausPow (depolarizing p₀) m) := by
  have hk0 : (3 * (1 - 4 * p₀ / 3) / 2 : ℝ) ≠ 0 := by
    intro e
    linarith
  have hη : (1 - 4 * p₀ / 3 : ℝ) = 2 / 3 * (3 * (1 - 4 * p₀ / 3) / 2) := by ring
  refine schwarzTest_of_multiplier h0 (by linarith) fun ρ hρ => ?_
  set d : (Fin m → Fin 4) → ℂ :=
    fun P => ((∏ i, depolSiteC (3 * (1 - 4 * p₀ / 3) / 2) (P i) : ℝ) : ℂ) with hd
  have e : (depolMultiplier p₀ m).map ((↑) : ℝ → ℂ) ⊙ pauliGram ρ =
      (diagonal d)ᴴ * (((schwarzMultiplier pauliSign
        (depolSiteA (2 / 3) ⊙ depolSiteB (3 * (1 - 4 * p₀ / 3) / 2)) (depolSiteC (2 / 3)) m).map
          ((↑) : ℝ → ℂ)) ⊙ pauliGram ρ) * diagonal d := by
    ext P Q
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
    simp only [depolMultiplier, hadamard_apply, map_apply, hd, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal]
    rw [hη, schwarzMultiplier_weightScale hk0]
    push_cast
    ring_nf
  rw [e]
  exact (hT ρ hρ).conjTranspose_mul_mul_same _

/-- Satisfiability witness of the hypothesis `hT` of `schwarzTest_of_weightSlack`: at `p₀ = 1/4` the
scale is `k = 1`, `B_1 = 1`, and `hT` is the cloner
test `schwarzTest_quarter` in multiplier form. -/
theorem weightSlack_quarter_witness (m : ℕ) (ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)
    (hρ : ρ.PosSemidef) :
    (((schwarzMultiplier pauliSign
      (depolSiteA (2 / 3) ⊙ depolSiteB (3 * (1 - 4 * (1 / 4 : ℝ) / 3) / 2))
        (depolSiteC (2 / 3)) m).map ((↑) : ℝ → ℂ)) ⊙ pauliGram ρ).PosSemidef := by
  have hB : depolSiteA (2 / 3) ⊙ depolSiteB (3 * (1 - 4 * (1 / 4 : ℝ) / 3) / 2) =
      depolSiteA (1 - 4 * (1 / 4) / 3) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [depolSiteA, depolSiteB, depolSiteC] <;> norm_num
  have hc : depolSiteC (2 / 3) = depolSiteC (1 - 4 * (1 / 4 : ℝ) / 3) := by norm_num
  rw [hB, hc]
  exact posSemidef_multiplier_of_schwarzTest (by norm_num) (by norm_num) (schwarzTest_quarter m) hρ

/-! ### The split of the deficit of the weight-graded cloner multiplier -/

theorem strProd_hadamard (X Y : Matrix (Fin 4) (Fin 4) ℝ) (m : ℕ) (P Q : Fin m → Fin 4) :
    strProd (X ⊙ Y) m P Q = strProd X m P Q * strProd Y m P Q := by
  simp only [strProd, of_apply, hadamard_apply, Finset.prod_mul_distrib]

/-- The split of a Schur-scaled multiplier, for any site data and every `m`:
`T_m[A ∘ B, c] = T_m[A, c] - E_m[A, S] ∘ (J - B^{⊗m})`. -/
theorem schwarzMultiplier_hadamard_eq (S A B : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) (m : ℕ)
    (P Q : Fin m → Fin 4) :
    schwarzMultiplier S (A ⊙ B) c m P Q =
      schwarzMultiplier S A c m P Q - evenPart A S m P Q * (1 - strProd B m P Q) := by
  simp only [schwarzMultiplier, evenPart, strProd, of_apply, hadamard_apply,
    Finset.prod_mul_distrib]
  ring

/-- The overlap weight of two Pauli labels: `0` if one is the identity, `2` if they are equal
and non-trivial, `1` otherwise. -/
def siteNu (a b : Fin 4) : ℕ := if a = 0 ∨ b = 0 then 0 else if a = b then 2 else 1

theorem depolSiteB_eq_pow {k : ℝ} (hk : k ≠ 0) (a b : Fin 4) :
    depolSiteB k a b = k⁻¹ ^ siteNu a b := by
  fin_cases a <;> fin_cases b <;> simp [depolSiteB, depolSiteA, depolSiteC, siteNu, hk, sq]

/-- `B_k^{⊗m}(P, Q) = k^{-ν(P, Q)}`, `ν(P, Q) = ∑_i ν(P i, Q i)`. -/
theorem strProd_depolSiteB {k : ℝ} (hk : k ≠ 0) (m : ℕ) (P Q : Fin m → Fin 4) :
    strProd (depolSiteB k) m P Q = k⁻¹ ^ (∑ i, siteNu (P i) (Q i)) := by
  simp only [strProd, of_apply, depolSiteB_eq_pow hk, Finset.prod_pow_eq_pow_sum]

/-- The deficit split at the depolarizing data:
`T_m[A_η ∘ B_k, c_η] = T_m(η) - R_{k,m}`, `R_{k,m} = E_m[A_η, S] ∘ (1 - k^{-ν})`. -/
theorem weightSlack_split {k : ℝ} (hk : k ≠ 0) (η : ℝ) (m : ℕ) (P Q : Fin m → Fin 4) :
    schwarzMultiplier pauliSign (depolSiteA η ⊙ depolSiteB k) (depolSiteC η) m P Q =
      schwarzMultiplier pauliSign (depolSiteA η) (depolSiteC η) m P Q -
        evenPart (depolSiteA η) pauliSign m P Q * (1 - k⁻¹ ^ (∑ i, siteNu (P i) (Q i))) := by
  rw [schwarzMultiplier_hadamard_eq, strProd_depolSiteB hk]

theorem strProd_pauliSign_ge (m : ℕ) (P Q : Fin m → Fin 4) : -1 ≤ strProd pauliSign m P Q := by
  have h : |strProd pauliSign m P Q| = 1 := by
    simp only [strProd, of_apply, Finset.abs_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [pauliSign, of_apply]
    split_ifs <;> norm_num
  have := neg_abs_le (strProd pauliSign m P Q)
  linarith

/-- The deficit `R_{k,m}` is entrywise non-negative for `k ≥ 1`, `η ≥ 0`. -/
theorem deficit_nonneg {k η : ℝ} (hk : 1 ≤ k) (hη : 0 ≤ η) (m : ℕ) (P Q : Fin m → Fin 4) :
    0 ≤ evenPart (depolSiteA η) pauliSign m P Q * (1 - k⁻¹ ^ (∑ i, siteNu (P i) (Q i))) := by
  have hA : 0 ≤ strProd (depolSiteA η) m P Q := by
    simp only [strProd, of_apply]
    refine Finset.prod_nonneg fun i _ => ?_
    simp only [depolSiteA, of_apply]
    split_ifs <;> linarith
  have hS := strProd_pauliSign_ge m P Q
  have hk0 : 0 ≤ k⁻¹ := inv_nonneg.mpr (by linarith)
  have hk1 : k⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
  have hp : k⁻¹ ^ (∑ i, siteNu (P i) (Q i)) ≤ 1 := pow_le_one₀ hk0 hk1
  simp only [evenPart, of_apply]
  have : 0 ≤ (1 + strProd pauliSign m P Q) / 2 := by linarith
  have h2 : 0 ≤ 1 - k⁻¹ ^ (∑ i, siteNu (P i) (Q i)) := by linarith
  positivity

/-- Satisfiability witness of the side conditions `k ≠ 0`, `1 ≤ k`: at `k = 1` the deficit vanishes
and the split is the identity. -/
theorem weightSlack_split_witness (η : ℝ) (m : ℕ) (P Q : Fin m → Fin 4) :
    schwarzMultiplier pauliSign (depolSiteA η ⊙ depolSiteB 1) (depolSiteC η) m P Q =
      schwarzMultiplier pauliSign (depolSiteA η) (depolSiteC η) m P Q := by
  rw [weightSlack_split one_ne_zero]
  simp

end DepolarizingThreshold
