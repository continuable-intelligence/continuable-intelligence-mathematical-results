import DepolarizingThreshold.NearQuarter

/-! The weight-one law for the Schwarz test of tensor powers.

For a trace-preserving Kraus family `K` on one qubit and `L = ∑_i ι_i(X_i)`, where `ι_i(X)` is
`X` at site `i` and the identity elsewhere (`siteOp`), the Schwarz form of `K^{⊗m}` splits over
the sites: `Ω_m(L) = ∑_i ι_i(Ω_1(X_i))` (`schwarzForm_weightOne`), for every `m`. The cross terms
of two different sites cancel, because `Φ^{⊗m}(ι_i(A) ι_j(B)) = ι_i(Φ A) ι_j(Φ B)` for `i ≠ j`
and the two factors commute. Hence the one-use test gives the test of every tensor power on the
weight-one sector (`schwarzTest_weightOne`): a violation of the test of `K^{⊗m}` at a noise where
one use passes needs an `L` with strings of weight at least two. -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder MatrixOrder

namespace DepolarizingThreshold

section WeightOne

variable {m : ℕ}

/-- The operator `X` at site `i`, identity elsewhere. -/
def siteOp (i : Fin m) (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  tensorStr (Pi.mulSingle i X)

theorem siteOp_apply (i : Fin m) (X : Matrix (Fin 2) (Fin 2) ℂ) (y x : Fin m → Fin 2) :
    siteOp i X y x =
      X (y i) (x i) *
        ∏ l ∈ ({i}ᶜ : Finset (Fin m)), (1 : Matrix (Fin 2) (Fin 2) ℂ) (y l) (x l) := by
  simp only [siteOp, tensorStr, of_apply]
  rw [Fintype.prod_eq_mul_prod_compl i]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun l hl => ?_
    rw [Finset.mem_compl, Finset.mem_singleton] at hl
    simp [hl]

theorem siteOp_add (i : Fin m) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp i (A + B) = siteOp i A + siteOp i B := by
  ext y x
  simp only [siteOp_apply, Matrix.add_apply]
  ring

theorem siteOp_sub (i : Fin m) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp i (A - B) = siteOp i A - siteOp i B := by
  ext y x
  simp only [siteOp_apply, Matrix.sub_apply]
  ring

theorem siteOp_smul (i : Fin m) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp i (c • A) = c • siteOp i A := by
  ext y x
  simp only [siteOp_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem siteOp_mul (i : Fin m) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp i A * siteOp i B = siteOp i (A * B) := by
  simp only [siteOp, tensorStr_mul]
  congr 1
  funext l
  rw [Pi.mulSingle_mul]
  rfl

theorem siteOp_conjTranspose (i : Fin m) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (siteOp i A)ᴴ = siteOp i Aᴴ := by
  simp only [siteOp, tensorStr_conjTranspose]
  congr 1
  funext l
  by_cases h : l = i
  · subst h
    simp
  · simp [h]

theorem siteOp_comm {i j : Fin m} (hij : i ≠ j) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp i A * siteOp j B = siteOp j B * siteOp i A := by
  simp only [siteOp, tensorStr_mul]
  congr 1
  funext l
  by_cases hi : l = i
  · subst hi
    simp [hij]
  · by_cases hj : l = j
    · subst hj
      simp [hi]
    · simp [hi, hj]

variable {κ : Type*} [Fintype κ] {K : κ → Matrix (Fin 2) (Fin 2) ℂ}

theorem adjointMap_siteOp (hK : IsTracePreserving K) (i : Fin m) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMap (krausPow K m) (siteOp i A) = siteOp i (adjointMap K A) := by
  simp only [siteOp, adjointMap_krausPow_tensorStr]
  congr 1
  funext l
  by_cases h : l = i
  · subst h
    simp
  · simp [h, adjointMap_one hK]

theorem adjointMap_siteOp_mul (hK : IsTracePreserving K) {i j : Fin m} (hij : i ≠ j)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMap (krausPow K m) (siteOp i A * siteOp j B) =
      siteOp i (adjointMap K A) * siteOp j (adjointMap K B) := by
  simp only [siteOp, tensorStr_mul, adjointMap_krausPow_tensorStr]
  congr 1
  funext l
  by_cases hi : l = i
  · subst hi
    simp [hij]
  · by_cases hj : l = j
    · subst hj
      simp [hi]
    · simp [hi, hj, adjointMap_one hK]

theorem siteOp_posSemidef (i : Fin m) {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef) :
    (siteOp i A).PosSemidef := by
  classical
  obtain ⟨B, hB, -, rfl⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hA.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hA.nonneg)
  have hc : (siteOp i B)ᴴ = siteOp i B := by
    rw [siteOp_conjTranspose]
    exact congrArg (siteOp i) hB
  have h := posSemidef_conjTranspose_mul_self (siteOp i B)
  rw [hc, siteOp_mul] at h
  exact h

/-- The Schwarz form `Ω(X) = Φ(X Xᴴ + Xᴴ X) - 2 Φ(X) Φ(X)ᴴ`. -/
noncomputable def schwarzForm {α β μ : Type*} [Fintype α] [Fintype β] [Fintype μ]
    (N : μ → Matrix β α ℂ) (X : Matrix β β ℂ) : Matrix α α ℂ :=
  adjointMap N (X * Xᴴ + Xᴴ * X) - (2 : ℂ) • (adjointMap N X * (adjointMap N X)ᴴ)

/-- The weight-one law: for `L = ∑_i ι_i(X_i)` the Schwarz form of `K^{⊗m}` is
`∑_i ι_i(Ω_1(X_i))`, for every `m`; the cross terms of two sites cancel. -/
theorem schwarzForm_weightOne (hK : IsTracePreserving K) (X : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    schwarzForm (krausPow K m) (∑ i, siteOp i (X i)) = ∑ i, siteOp i (schwarzForm K (X i)) := by
  have hterm : ∀ i j : Fin m,
      adjointMap (krausPow K m) (siteOp i (X i) * (siteOp j (X j))ᴴ) +
        adjointMap (krausPow K m) ((siteOp j (X j))ᴴ * siteOp i (X i)) -
        (2 : ℂ) • (siteOp i (adjointMap K (X i)) * (siteOp j (adjointMap K (X j)))ᴴ) =
      if i = j then siteOp i (schwarzForm K (X i)) else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      simp only [siteOp_conjTranspose, siteOp_mul, adjointMap_siteOp hK, schwarzForm,
        adjointMap_add, siteOp_add, siteOp_sub, siteOp_smul]
    · simp only [siteOp_conjTranspose]
      rw [adjointMap_siteOp_mul hK hij, ← siteOp_comm hij, adjointMap_siteOp_mul hK hij,
        adjointMap_conjTranspose, two_smul]
      abel
  have hL : adjointMap (krausPow K m) (∑ i, siteOp i (X i)) =
      ∑ i, siteOp i (adjointMap K (X i)) := by
    rw [adjointMap_sum]
    exact Finset.sum_congr rfl fun i _ => adjointMap_siteOp hK i (X i)
  unfold schwarzForm
  rw [hL, conjTranspose_sum, conjTranspose_sum, Finset.sum_mul_sum, Finset.sum_mul_sum,
    Finset.sum_mul_sum, adjointMap_add, adjointMap_sum, adjointMap_sum]
  simp only [adjointMap_sum]
  rw [Finset.sum_comm (f := fun i j =>
    adjointMap (krausPow K m) ((siteOp i (X i))ᴴ * siteOp j (X j)))]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, hterm,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

/-- The one-use test gives the test of every tensor power on the weight-one sector. -/
theorem schwarzTest_weightOne (hK : IsTracePreserving K) (hS : SchwarzTest K)
    (X : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    (schwarzForm (krausPow K m) (∑ i, siteOp i (X i))).PosSemidef := by
  rw [schwarzForm_weightOne hK]
  exact posSemidef_sum _ fun i _ => siteOp_posSemidef i (by unfold schwarzForm; exact hS (X i))

end WeightOne

/-- Satisfiability witness of `hK`, `hS`: `D_{1/4}` is trace
preserving and passes the one-use test (`schwarzTest_quarter` at `m = 1`). -/
theorem schwarzTest_weightOne_witness :
    IsTracePreserving (depolarizing (1 / 4)) ∧ SchwarzTest (depolarizing (1 / 4)) :=
  ⟨depolarizing_isTracePreserving (by norm_num) (by norm_num),
    schwarzTest_of_krausPow_one (schwarzTest_quarter 1)⟩

end DepolarizingThreshold
