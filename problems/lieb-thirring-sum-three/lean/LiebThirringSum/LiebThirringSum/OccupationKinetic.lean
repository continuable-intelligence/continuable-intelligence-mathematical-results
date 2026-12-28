import LiebThirringSum.Bridge

set_option autoImplicit false

/-!
# The kinetic energy inequality with occupation numbers

`KineticInequalityOcc N`: for every orthonormal `u₁, …, u_N ∈ H¹(ℝ³)` with weak gradients `G_j`
and every `ν ∈ [0, 1]^N`, `Σ_j ν_j ∫ |∇u_j|² ≥ K₃^cl ∫ (Σ_j ν_j |u_j|²)^{5/3}`.

The occupation vector is the mixture `ν = Σ_S p(S) 1_S` of the vertices of the cube with the
product weights `p(S) = ∏_{j ∈ S} ν_j ∏_{j ∉ S} (1 - ν_j)` (`Finset.prod_add`). The density and
the kinetic energy are affine in `ν` and `t ↦ t^{5/3}` is convex on `[0, ∞)`, so the inequality at
`ν` follows from the inequality for each subfamily `(u_j)_{j ∈ S}`. Hence
`(∀ N, KineticInequality N) ↔ (∀ N, KineticInequalityOcc N)`.
-/

open MeasureTheory Finset

namespace LiebThirringSum

section Mixture

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product weight `∏_{j ∈ S} ν_j ∏_{j ∉ S} (1 - ν_j)` of the vertex `1_S` of the cube. -/
noncomputable def vertexWeight (ν : ι → ℝ) (S : Finset ι) : ℝ :=
  (∏ j ∈ S, ν j) * ∏ j ∈ univ \ S, (1 - ν j)

theorem vertexWeight_nonneg {ν : ι → ℝ} (hν : ∀ j, 0 ≤ ν j ∧ ν j ≤ 1) (S : Finset ι) :
    0 ≤ vertexWeight ν S :=
  mul_nonneg (prod_nonneg fun j _ ↦ (hν j).1) (prod_nonneg fun j _ ↦ sub_nonneg.2 (hν j).2)

/-- The vertex weights sum to one. -/
theorem sum_vertexWeight (ν : ι → ℝ) : ∑ S ∈ univ.powerset, vertexWeight ν S = 1 := by
  have h := prod_add ν (fun j ↦ 1 - ν j) (univ : Finset ι)
  have h1 : ∀ j, ν j + (1 - ν j) = 1 := fun j ↦ by ring
  simp only [h1, prod_const_one] at h
  exact h.symm

/-- The vertices containing `j` carry the weight `ν_j`. -/
theorem sum_vertexWeight_mem (ν : ι → ℝ) (j : ι) :
    ∑ S ∈ univ.powerset, vertexWeight ν S * (if j ∈ S then 1 else 0) = ν j := by
  have h := prod_add ν (fun i ↦ if i = j then 0 else 1 - ν i) (univ : Finset ι)
  have h1 : ∀ i, (ν i + if i = j then 0 else 1 - ν i) = if i = j then ν i else 1 := by
    intro i
    split_ifs <;> ring
  have hl : ∏ i ∈ univ, (ν i + if i = j then 0 else 1 - ν i) = ν j := by
    rw [prod_congr rfl fun i _ ↦ h1 i, prod_ite_eq' univ j ν, if_pos (mem_univ j)]
  rw [hl] at h
  rw [h]
  refine sum_congr rfl fun S _ ↦ ?_
  unfold vertexWeight
  by_cases hj : j ∈ S
  · rw [if_pos hj, mul_one]
    congr 1
    refine prod_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := fun h ↦ (mem_sdiff.1 hi).2 (h ▸ hj)
    rw [if_neg hij]
  · rw [if_neg hj, mul_zero]
    have hjS : j ∈ univ \ S := mem_sdiff.2 ⟨mem_univ j, hj⟩
    rw [Finset.prod_eq_zero (f := fun i ↦ if i = j then (0 : ℝ) else 1 - ν i) hjS (if_pos rfl),
      mul_zero]

/-- Affine functions of the occupations are the mixtures of their values on the vertices. -/
theorem sum_vertexWeight_mul (ν : ι → ℝ) (a : ι → ℝ) :
    ∑ S ∈ univ.powerset, vertexWeight ν S * ∑ j ∈ S, a j = ∑ j, ν j * a j := by
  have h1 : ∀ S : Finset ι, ∑ j ∈ S, a j = ∑ j, (if j ∈ S then 1 else 0) * a j := by
    intro S
    simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  simp_rw [h1, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_vertexWeight_mem ν j, sum_mul]
  exact sum_congr rfl fun S _ ↦ by ring

/-- Jensen's inequality for `t ↦ t^{5/3}` over the vertex mixture. -/
theorem rpow_mixture_le {ν : ι → ℝ} (hν : ∀ j, 0 ≤ ν j ∧ ν j ≤ 1) (r : Finset ι → ℝ)
    (hr : ∀ S, 0 ≤ r S) :
    (∑ S ∈ univ.powerset, vertexWeight ν S * r S) ^ ((5 : ℝ) / 3) ≤
      ∑ S ∈ univ.powerset, vertexWeight ν S * r S ^ ((5 : ℝ) / 3) := by
  have h := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 5 / 3)).map_sum_le
    (t := univ.powerset) (w := vertexWeight ν) (p := r)
    (fun S _ ↦ vertexWeight_nonneg hν S) (sum_vertexWeight ν) (fun S _ ↦ Set.mem_Ici.2 (hr S))
  simpa only [smul_eq_mul] using h

end Mixture

/-- The kinetic energy inequality for the subfamily `(u_j)_{j ∈ S}` of an orthonormal family. -/
theorem kinetic_subfamily {N : ℕ} (hK : ∀ M ≤ N, KineticInequality M) (u : Fin N → E3 → ℂ)
    (G : Fin N → Fin 3 → E3 → ℂ) (hH : ∀ j, IsH1WithGradient (u j) (G j))
    (hON : IsOrthonormalFamily u) (S : Finset (Fin N)) :
    ENNReal.ofReal Kcl3 * ∫⁻ x, ENNReal.ofReal ((∑ j ∈ S, ‖u j x‖ ^ 2) ^ ((5 : ℝ) / 3)) ≤
      ∑ j ∈ S, kinetic (G j) := by
  classical
  set e : Fin S.card ≃ S := S.equivFin.symm
  have hv : IsOrthonormalFamily fun k ↦ u (e k) := by
    intro k l
    have h1 := hON (e k) (e l)
    simp only [Subtype.coe_inj, EmbeddingLike.apply_eq_iff_eq] at h1
    exact h1
  have hcard : S.card ≤ N := by simpa using card_le_univ S
  have h := hK S.card hcard (fun k ↦ u (e k)) (fun k ↦ G (e k)) (fun k ↦ hH _) hv
  have hd : ∀ x, density (fun k ↦ u (e k)) x = ∑ j ∈ S, ‖u j x‖ ^ 2 := fun x ↦
    (e.sum_comp (fun j : S ↦ ‖u j x‖ ^ 2)).trans (sum_coe_sort S fun j ↦ ‖u j x‖ ^ 2)
  have hk : ∑ k, kinetic (G (e k)) = ∑ j ∈ S, kinetic (G j) :=
    (e.sum_comp (fun j : S ↦ kinetic (G j))).trans (sum_coe_sort S fun j ↦ kinetic (G j))
  simp only [hd] at h
  rwa [hk] at h

/-- The kinetic energy inequality with occupation numbers `0 ≤ ν_j ≤ 1`: for every orthonormal
`u₁, …, u_N ∈ H¹(ℝ³)` with weak gradients `G_j`,
`Σ_j ν_j ∫ |∇u_j|² ≥ K₃^cl ∫ (Σ_j ν_j |u_j|²)^{5/3}`. -/
def KineticInequalityOcc (N : ℕ) : Prop :=
  ∀ (u : Fin N → E3 → ℂ) (G : Fin N → Fin 3 → E3 → ℂ) (ν : Fin N → ℝ),
    (∀ j, IsH1WithGradient (u j) (G j)) → IsOrthonormalFamily u → (∀ j, 0 ≤ ν j ∧ ν j ≤ 1) →
      ENNReal.ofReal Kcl3 * ∫⁻ x, ENNReal.ofReal ((∑ j, ν j * ‖u j x‖ ^ 2) ^ ((5 : ℝ) / 3)) ≤
        ∑ j, ENNReal.ofReal (ν j) * kinetic (G j)

/-- The occupation form for `N` functions follows from the kinetic energy inequality for every
`M ≤ N` functions. -/
theorem kineticInequalityOcc_of_le {N : ℕ} (hK : ∀ M ≤ N, KineticInequality M) :
    KineticInequalityOcc N := by
  classical
  intro u G ν hH hON hν
  have hρ : ∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 =
      ∑ S ∈ univ.powerset, vertexWeight ν S * ∑ j ∈ S, ‖u j x‖ ^ 2 :=
    fun x ↦ (sum_vertexWeight_mul ν _).symm
  have hpt : ∀ x, ENNReal.ofReal ((∑ j, ν j * ‖u j x‖ ^ 2) ^ ((5 : ℝ) / 3)) ≤
      ∑ S ∈ univ.powerset, ENNReal.ofReal (vertexWeight ν S) *
        ENNReal.ofReal ((∑ j ∈ S, ‖u j x‖ ^ 2) ^ ((5 : ℝ) / 3)) := by
    intro x
    rw [hρ x]
    have hJ := rpow_mixture_le hν (fun S ↦ ∑ j ∈ S, ‖u j x‖ ^ 2)
      (fun S ↦ sum_nonneg fun j _ ↦ sq_nonneg _)
    refine (ENNReal.ofReal_le_ofReal hJ).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun S _ ↦ mul_nonneg (vertexWeight_nonneg hν S)
      (Real.rpow_nonneg (sum_nonneg fun j _ ↦ sq_nonneg _) _)]
    exact sum_congr rfl fun S _ ↦ ENNReal.ofReal_mul (vertexWeight_nonneg hν S)
  have hmeas : ∀ S ∈ (univ : Finset (Fin N)).powerset,
      AEMeasurable (fun x ↦ ENNReal.ofReal (vertexWeight ν S) *
      ENNReal.ofReal ((∑ j ∈ S, ‖u j x‖ ^ 2) ^ ((5 : ℝ) / 3))) := by
    intro S _
    exact (((Finset.aemeasurable_fun_sum S fun j _ ↦
      ((hH j).1.1.norm.aemeasurable.pow_const 2)).pow_const _).ennreal_ofReal).const_mul _
  have hint : ∫⁻ x, ENNReal.ofReal ((∑ j, ν j * ‖u j x‖ ^ 2) ^ ((5 : ℝ) / 3)) ≤
      ∑ S ∈ univ.powerset, ENNReal.ofReal (vertexWeight ν S) *
        ∫⁻ x, ENNReal.ofReal ((∑ j ∈ S, ‖u j x‖ ^ 2) ^ ((5 : ℝ) / 3)) := by
    calc _ ≤ ∫⁻ x, ∑ S ∈ univ.powerset, ENNReal.ofReal (vertexWeight ν S) *
          ENNReal.ofReal ((∑ j ∈ S, ‖u j x‖ ^ 2) ^ ((5 : ℝ) / 3)) := lintegral_mono hpt
      _ = _ := by
        rw [lintegral_finsetSum' _ hmeas]
        exact sum_congr rfl fun S _ ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hk0 : ∀ j, 0 ≤ ∑ i : Fin 3, ∫ x, ‖G j i x‖ ^ 2 :=
    fun j ↦ sum_nonneg fun i _ ↦ integral_nonneg fun x ↦ sq_nonneg _
  have hkin : ∑ S ∈ univ.powerset, ENNReal.ofReal (vertexWeight ν S) * ∑ j ∈ S, kinetic (G j) =
      ∑ j, ENNReal.ofReal (ν j) * kinetic (G j) := by
    have hk : ∀ j, kinetic (G j) = ENNReal.ofReal (∑ i : Fin 3, ∫ x, ‖G j i x‖ ^ 2) :=
      fun j ↦ kinetic_eq_ofReal (hH j)
    simp only [hk]
    have lhs : ∑ S ∈ univ.powerset, ENNReal.ofReal (vertexWeight ν S) *
        ∑ j ∈ S, ENNReal.ofReal (∑ i : Fin 3, ∫ x, ‖G j i x‖ ^ 2) =
        ENNReal.ofReal (∑ S ∈ univ.powerset, vertexWeight ν S *
          ∑ j ∈ S, ∑ i : Fin 3, ∫ x, ‖G j i x‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun S _ ↦ mul_nonneg (vertexWeight_nonneg hν S)
        (sum_nonneg fun j _ ↦ hk0 j)]
      refine sum_congr rfl fun S _ ↦ ?_
      rw [ENNReal.ofReal_mul (vertexWeight_nonneg hν S),
        ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hk0 j]
    have rhs : ∑ j, ENNReal.ofReal (ν j) * ENNReal.ofReal (∑ i : Fin 3, ∫ x, ‖G j i x‖ ^ 2) =
        ENNReal.ofReal (∑ j, ν j * ∑ i : Fin 3, ∫ x, ‖G j i x‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hν j).1 (hk0 j)]
      exact sum_congr rfl fun j _ ↦ (ENNReal.ofReal_mul (hν j).1).symm
    rw [lhs, rhs, sum_vertexWeight_mul]
  calc ENNReal.ofReal Kcl3 * ∫⁻ x, ENNReal.ofReal ((∑ j, ν j * ‖u j x‖ ^ 2) ^ ((5 : ℝ) / 3))
      ≤ ENNReal.ofReal Kcl3 * ∑ S ∈ univ.powerset, ENNReal.ofReal (vertexWeight ν S) *
          ∫⁻ x, ENNReal.ofReal ((∑ j ∈ S, ‖u j x‖ ^ 2) ^ ((5 : ℝ) / 3)) := by gcongr
    _ = ∑ S ∈ univ.powerset, ENNReal.ofReal (vertexWeight ν S) * (ENNReal.ofReal Kcl3 *
          ∫⁻ x, ENNReal.ofReal ((∑ j ∈ S, ‖u j x‖ ^ 2) ^ ((5 : ℝ) / 3))) := by
        rw [mul_sum]
        exact sum_congr rfl fun S _ ↦ mul_left_comm _ _ _
    _ ≤ ∑ S ∈ univ.powerset, ENNReal.ofReal (vertexWeight ν S) * ∑ j ∈ S, kinetic (G j) :=
        sum_le_sum fun S _ ↦ by gcongr; exact kinetic_subfamily hK u G hH hON S
    _ = _ := hkin


/-- At `ν = 1` the occupation form is the kinetic energy inequality. -/
theorem kineticInequality_of_occ {N : ℕ} (h : KineticInequalityOcc N) : KineticInequality N := by
  intro u G hH hON
  have h1 := h u G (fun _ ↦ 1) hH hON fun _ ↦ ⟨zero_le_one, le_rfl⟩
  simpa only [density, one_mul, ENNReal.ofReal_one] using h1

theorem kineticInequalityOcc_of_kinetic (hK : ∀ N, KineticInequality N) (N : ℕ) :
    KineticInequalityOcc N :=
  kineticInequalityOcc_of_le fun M _ ↦ hK M

/-- The occupation form for every `N` is the kinetic energy inequality for every `N`. -/
theorem forall_kineticInequalityOcc_iff :
    (∀ N, KineticInequalityOcc N) ↔ ∀ N, KineticInequality N :=
  ⟨fun h N ↦ kineticInequality_of_occ (h N), kineticInequalityOcc_of_kinetic⟩

/-- A violation of the occupation form with `N` functions gives a violation of the kinetic energy
inequality with at most `N` orthonormal functions. -/
theorem exists_not_kinetic_of_not_occ {N : ℕ} (h : ¬ KineticInequalityOcc N) :
    ∃ M ≤ N, ¬ KineticInequality M := by
  by_contra hc
  push Not at hc
  exact h (kineticInequalityOcc_of_le hc)

end LiebThirringSum
