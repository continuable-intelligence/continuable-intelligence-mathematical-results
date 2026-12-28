import LiebThirringSum.CubeLimit
import LiebThirringSum.KineticDual

set_option autoImplicit false

/-!
# The limit of many periods with a general kinetic constant, and lower bounds from one state

* A defect of the joint inequality at a `1`-periodic profile refutes the question
  (`not_statement_of_not_jointLattice`, `not_statement_of_not_jointLimit`).
* For `K ≥ 0`, the kinetic energy inequality with constant `K` for every number of orthonormal
  functions passes through the occupation form, the frame form and the cut product of three copies
  of a torus state as the inequality with `K₃^cl` does: the constant enters every step only as a
  nonnegative factor. The result is the joint inequality in Bloch form with the constant `K`
  (`jointLatticeWith_of_kineticInequalityWith`): for every torus state of `n` periods with a
  `1`-periodic density `φ²`, `K X³ ≤ 3 N² T`, where `X = ∫₀¹ (φ²)^{5/3}`, `N = ∫₀¹ φ²` and
  `T = (T_n + (π²/(3n²)) ∑_j ν_j)/n` is the kinetic energy per period of the twisted average.
* With the duality `spectralBound_iff_kineticInequalityWith` at `K = c^{-2/3} K₃^cl`, one such state
  bounds the sharp constant from below: if `3 N² T < c^{-2/3} K₃^cl X³`, the spectral inequality
  with constant `c L^cl_{1,3}` fails (`not_spectralBound_of_latticeState`); in terms of the ratio
  `Φ = 3 N² T / (K₃^cl X³) > 0` it fails for every `0 < c < Φ^{-3/2}`
  (`not_spectralBound_of_lt_rpow_ratio`). The constant state `u = 1` on one period with occupation
  `1` has `Φ = π²/K₃^cl` (`not_spectralBound_of_lt_constantState`).
-/

open MeasureTheory Set Finset Real

namespace LiebThirringSum

/-- A defect of the joint inequality in Bloch form at a `1`-periodic profile refutes the spectral
inequality with the semiclassical constant. -/
theorem not_statement_of_not_jointLattice {φ : ℝ → ℝ} (hper : Function.Periodic φ 1)
    (h : ¬ JointLattice φ) : ¬ Statement :=
  not_statement_of_not_kineticInequality (exists_not_kineticInequality_of_not_jointLattice hper h)

/-- A defect of the joint inequality in the limit of many periods at a `1`-periodic profile refutes
the spectral inequality with the semiclassical constant. -/
theorem not_statement_of_not_jointLimit {φ : ℝ → ℝ} (hper : Function.Periodic φ 1)
    (h : ¬ JointLimit φ) : ¬ Statement :=
  not_statement_of_not_kineticInequality (exists_not_kineticInequality_of_not_jointLimit hper h)

/-- The kinetic energy inequality with constant `K` and occupation numbers `0 ≤ ν_j ≤ 1`: for every
orthonormal `u₁, …, u_N ∈ H¹(ℝ³)` with weak gradients `G_j`,
`Σ_j ν_j ∫ |∇u_j|² ≥ K ∫ (Σ_j ν_j |u_j|²)^{5/3}`. -/
def KineticInequalityOccWith (K : ℝ) (N : ℕ) : Prop :=
  ∀ (u : Fin N → E3 → ℂ) (G : Fin N → Fin 3 → E3 → ℂ) (ν : Fin N → ℝ),
    (∀ j, IsH1WithGradient (u j) (G j)) → IsOrthonormalFamily u → (∀ j, 0 ≤ ν j ∧ ν j ≤ 1) →
      ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal ((∑ j, ν j * ‖u j x‖ ^ 2) ^ ((5 : ℝ) / 3)) ≤
        ∑ j, ENNReal.ofReal (ν j) * kinetic (G j)

/-- The joint inequality in Bloch form with the constant `K`: for every torus state of `n` periods
in the class of `JointLattice` with density `φ²`, `K X³ ≤ 3 N² T` with the kinetic energy per period
`T` of its twisted average. -/
def JointLatticeWith (K : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (m : ℕ) (u u' : Fin m → ℝ → ℂ) (S : Set ℝ) (ν : Fin m → ℝ),
    S.Countable → (∀ j, Continuous (u j)) → (∀ j, Function.Periodic (u j) n) →
    (∀ j, Function.Periodic (u' j) n) → (∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x) →
    (∀ j a b, IntervalIntegrable (u' j) volume a b) →
    (∀ j a b, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume a b) →
    (∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0) →
    (∀ j, 0 ≤ ν j) → (∀ j, ν j ≤ 1) → (∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2) →
    K * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
      ≤ 3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2
        * (((∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2) + π ^ 2 / (3 * n ^ 2) * ∑ j, ν j) / n)

/-- The joint inequality with the constant `K` in the limit of many periods. -/
def JointLimitWith (K : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n →
    ∀ (m : ℕ) (u u' : Fin m → ℝ → ℂ) (S : Set ℝ) (ν : Fin m → ℝ),
    S.Countable → (∀ j, Continuous (u j)) → (∀ j, Function.Periodic (u j) n) →
    (∀ j, Function.Periodic (u' j) n) → (∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x) →
    (∀ j a b, IntervalIntegrable (u' j) volume a b) →
    (∀ j a b, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume a b) →
    (∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0) →
    (∀ j, 0 ≤ ν j) → (∀ j, ν j ≤ 1) → (∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2) →
    K * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
      ≤ 3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2
        * ((∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2) / n) + ε

theorem jointLatticeWith_Kcl3_iff (φ : ℝ → ℝ) : JointLatticeWith Kcl3 φ ↔ JointLattice φ :=
  Iff.rfl

theorem jointLimitWith_Kcl3_iff (φ : ℝ → ℝ) : JointLimitWith Kcl3 φ ↔ JointLimit φ :=
  Iff.rfl

section General

variable {K : ℝ}

/-- The kinetic energy inequality with constant `K` for the subfamily `(u_j)_{j ∈ S}` of an
orthonormal family. -/
theorem kineticWith_subfamily {N : ℕ} (hK : ∀ M ≤ N, KineticInequalityWith K M)
    (u : Fin N → E3 → ℂ) (G : Fin N → Fin 3 → E3 → ℂ) (hH : ∀ j, IsH1WithGradient (u j) (G j))
    (hON : IsOrthonormalFamily u) (S : Finset (Fin N)) :
    ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal ((∑ j ∈ S, ‖u j x‖ ^ 2) ^ ((5 : ℝ) / 3)) ≤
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

/-- The occupation form with constant `K` for `N` functions follows from the kinetic energy
inequality with constant `K` for every `M ≤ N` functions. -/
theorem kineticInequalityOccWith_of_le {N : ℕ} (hK : ∀ M ≤ N, KineticInequalityWith K M) :
    KineticInequalityOccWith K N := by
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
  calc ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal ((∑ j, ν j * ‖u j x‖ ^ 2) ^ ((5 : ℝ) / 3))
      ≤ ENNReal.ofReal K * ∑ S ∈ univ.powerset, ENNReal.ofReal (vertexWeight ν S) *
          ∫⁻ x, ENNReal.ofReal ((∑ j ∈ S, ‖u j x‖ ^ 2) ^ ((5 : ℝ) / 3)) := by gcongr
    _ = ∑ S ∈ univ.powerset, ENNReal.ofReal (vertexWeight ν S) * (ENNReal.ofReal K *
          ∫⁻ x, ENNReal.ofReal ((∑ j ∈ S, ‖u j x‖ ^ 2) ^ ((5 : ℝ) / 3))) := by
        rw [mul_sum]
        exact sum_congr rfl fun S _ ↦ mul_left_comm _ _ _
    _ ≤ ∑ S ∈ univ.powerset, ENNReal.ofReal (vertexWeight ν S) * ∑ j ∈ S, kinetic (G j) :=
        sum_le_sum fun S _ ↦ by gcongr; exact kineticWith_subfamily hK u G hH hON S
    _ = _ := hkin

theorem kineticInequalityOccWith_of_kineticWith (hK : ∀ N, KineticInequalityWith K N) (N : ℕ) :
    KineticInequalityOccWith K N :=
  kineticInequalityOccWith_of_le fun M _ ↦ hK M

/-- The occupation form with constant `K` over any finite index type. -/
theorem kineticOccWith_fintype {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hK : ∀ N, KineticInequalityWith K N) (u : κ → E3 → ℂ) (G : κ → Fin 3 → E3 → ℂ)
    (ν : κ → ℝ)
    (hH : ∀ j, IsH1WithGradient (u j) (G j))
    (hON : ∀ j k, l2Inner (u j) (u k) = if j = k then 1 else 0)
    (hν : ∀ j, 0 ≤ ν j ∧ ν j ≤ 1) :
    ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal ((∑ j, ν j * ‖u j x‖ ^ 2) ^ ((5 : ℝ) / 3)) ≤
      ∑ j, ENNReal.ofReal (ν j) * kinetic (G j) := by
  let e := (Fintype.equivFin κ).symm
  have hON' : IsOrthonormalFamily fun k ↦ u (e k) := by
    intro k l
    rw [hON]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  have h := kineticInequalityOccWith_of_kineticWith hK _ (fun k ↦ u (e k)) (fun k ↦ G (e k))
    (fun k ↦ ν (e k)) (fun k ↦ hH _) hON' fun k ↦ hν _
  have hd : ∀ x, ∑ k, ν (e k) * ‖u (e k) x‖ ^ 2 = ∑ j, ν j * ‖u j x‖ ^ 2 :=
    fun x ↦ e.sum_comp fun j ↦ ν j * ‖u j x‖ ^ 2
  have hk : ∑ k, ENNReal.ofReal (ν (e k)) * kinetic (G (e k)) =
      ∑ j, ENNReal.ofReal (ν j) * kinetic (G j) :=
    e.sum_comp fun j ↦ ENNReal.ofReal (ν j) * kinetic (G j)
  simp only [hd] at h
  rwa [hk] at h

section Frame

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The frame form with constant `K`: for a finite family `g_m ∈ H¹(ℝ³)` with
`Σ_m |⟨g_m, h⟩|² ≤ ‖h‖²` for every `h ∈ L²(ℝ³)`, the kinetic energy inequality with constant `K` for
every number of orthonormal functions gives `K ∫ (Σ_m |g_m|²)^{5/3} ≤ Σ_m ∫ |∇g_m|²`. -/
theorem kineticWith_of_frame (hK : ∀ N, KineticInequalityWith K N) {g : ι → E3 → ℂ}
    {G : ι → Fin 3 → E3 → ℂ} (hH : ∀ m, IsH1WithGradient (g m) (G m))
    (hF : ∀ h : E3 → ℂ, MemLp h 2 → ∑ m, ‖l2Inner (g m) h‖ ^ 2 ≤ ∫ x, ‖h x‖ ^ 2) :
    ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal ((∑ m, ‖g m x‖ ^ 2) ^ ((5 : ℝ) / 3)) ≤
      ∑ m, kinetic (G m) := by
  classical
  have hg : ∀ m, MemLp (g m) 2 := fun m ↦ (hH m).1
  have hzero : ∀ᵐ x, ∀ k : {k // ¬ 0 < gramVal g k}, ‖gramComb g k x‖ ^ 2 = 0 := by
    refine Filter.eventually_all.2 fun k ↦ ?_
    have hk0 : gramVal g k = 0 := le_antisymm (not_lt.1 k.2) (gramVal_nonneg hg k)
    have hint : Integrable fun x ↦ ‖gramComb g k x‖ ^ 2 :=
      (memLp_two_iff_integrable_sq_norm (isH1_gramComb hH k).1.1).1 (isH1_gramComb hH k).1
    have h0 := integral_norm_sq_gramComb hg k
    rw [hk0] at h0
    exact (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hint).1 h0
  have hρ : ∀ᵐ x, ∑ m, ‖g m x‖ ^ 2 =
      ∑ k : {k // 0 < gramVal g k}, gramVal g k * ‖gramUnit g k x‖ ^ 2 := by
    filter_upwards [hzero] with x hx
    calc ∑ m, ‖g m x‖ ^ 2 = ∑ k, ‖gramComb g k x‖ ^ 2 :=
          (sum_norm_sq_gram g fun m ↦ g m x).symm
      _ = ∑ k : {k // 0 < gramVal g k}, ‖gramComb g k x‖ ^ 2 +
          ∑ k : {k // ¬ 0 < gramVal g k}, ‖gramComb g k x‖ ^ 2 :=
        (Fintype.sum_subtype_add_sum_subtype _ _).symm
      _ = _ := by
        rw [sum_eq_zero fun k _ ↦ hx k, add_zero]
        exact sum_congr rfl fun k _ ↦ (gramVal_mul_norm_sq_gramUnit g k x).symm
  have hocc := kineticOccWith_fintype hK (gramUnit g) (gramUnitGrad g G) (fun k ↦ gramVal g k)
    (isH1_gramUnit hH) (gramUnit_orthonormal hg) fun k ↦ ⟨k.2.le, gramVal_le_one hg hF k⟩
  calc ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal ((∑ m, ‖g m x‖ ^ 2) ^ ((5 : ℝ) / 3))
      = ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal ((∑ k : {k // 0 < gramVal g k},
          gramVal g k * ‖gramUnit g k x‖ ^ 2) ^ ((5 : ℝ) / 3)) := by
        congr 1
        exact lintegral_congr_ae (hρ.mono fun x hx ↦ by simp only [hx])
    _ ≤ ∑ k : {k // 0 < gramVal g k},
          ENNReal.ofReal (gramVal g k) * kinetic (gramUnitGrad g G k) := hocc
    _ = ∑ k : {k // 0 < gramVal g k}, kinetic (gramGrad g G k) :=
        sum_congr rfl fun k _ ↦ kinetic_gramUnitGrad hH k
    _ ≤ ∑ k, kinetic (gramGrad g G k) := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun k ↦ 0 < gramVal g k)
          (fun k ↦ kinetic (gramGrad g G k))]
        exact le_self_add
    _ = ∑ m, kinetic (G m) := kinetic_sum_eq (fun k i ↦ ((isH1_gramComb hH k).2 i).1.1)
        (fun m i ↦ ((hH m).2 i).1.1) fun i x ↦ sum_norm_sq_gram g fun m ↦ G m i x

end Frame

section Cube

variable {n ℓ : ℝ} {m : ℕ}

/-- The kinetic energy inequality with constant `K` for every number of functions, applied to the
cut product of a torus state: `K ∫ (∏_k θ² ρ (x_k))^{5/3} ≤ 3 (∑_a ν_a A_a)(∑_a ν_a B_a)²`. -/
theorem kineticWith_cubeState (hK : ∀ N, KineticInequalityWith K N) (hℓ : 0 < ℓ) (h2 : 2 * ℓ ≤ n)
    {u u' : Fin m → ℝ → ℂ} {S : Set ℝ} (hS : S.Countable) (hu : ∀ j, Continuous (u j))
    (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x)
    (hi : ∀ j, IntervalIntegrable (u' j) volume 0 n)
    (hi2 : ∀ j, IntervalIntegrable (fun t ↦ ‖u' j t‖ ^ 2) volume 0 n)
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    {ν : Fin m → ℝ} (hν : ∀ j, 0 ≤ ν j ∧ ν j ≤ 1) :
    ENNReal.ofReal K * ∫⁻ x : E3, ENNReal.ofReal
        ((∏ k, (cubeCut n ℓ (x k) ^ 2 * ∑ a, ν a * ‖u a (x k)‖ ^ 2)) ^ ((5 : ℝ) / 3)) ≤
      ENNReal.ofReal (3 * (∑ a, ν a * ∫ t, ‖cutFactorDeriv n ℓ (u a) (u' a) t‖ ^ 2) *
        (∑ a, ν a * ∫ t, ‖cutFactor n ℓ (u a) t‖ ^ 2) ^ 2) := by
  have h0n : (0 : ℝ) ≤ n := by linarith
  have hk := kineticWith_of_frame hK (fun σ ↦ isH1_cubeState hℓ h2 hS hu hd hi hi2 ν σ)
    (frame_cubeState hℓ h0n hu horth hν)
  simp only [sum_norm_sq_cubeState n ℓ u (fun j ↦ (hν j).1)] at hk
  refine hk.trans_eq ?_
  rw [← sum_cube_kinetic, ENNReal.ofReal_sum_of_nonneg]
  · exact sum_congr rfl fun σ _ ↦ kinetic_cubeGrad hℓ h2 hS hu hd hi hi2 (fun j ↦ (hν j).1) σ
  · intro σ _
    refine sum_nonneg fun i _ ↦ prod_nonneg fun k _ ↦ mul_nonneg (hν _).1 ?_
    split_ifs
    exacts [integral_nonneg fun t ↦ sq_nonneg _, integral_nonneg fun t ↦ sq_nonneg _]

end Cube

section State

variable {m : ℕ} {u u' : Fin m → ℝ → ℂ} {ν : Fin m → ℝ} {φ : ℝ → ℝ}

/-- The cube bound with constant `K ≥ 0` of a torus state of `n ≥ 2` periods with a `1`-periodic
density `φ²`: `K ((n - 2) X)³ ≤ 3 ((1 + η) T + (1 + 1/η) 2 N) (n N)²`. -/
theorem cube_bound_with (hK0 : 0 ≤ K) (hK : ∀ N, KineticInequalityWith K N)
    (hper : Function.Periodic φ 1) {n : ℕ}
    (hn : 2 ≤ (n : ℝ)) {S : Set ℝ} (hS : S.Countable) (hu : ∀ j, Continuous (u j))
    (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x)
    (hi : ∀ j, IntervalIntegrable (u' j) volume 0 n)
    (hi2 : ∀ j, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume 0 n)
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∀ j, ν j ≤ 1) (hρ : ∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2)
    {η : ℝ} (hη : 0 < η) :
    K * (((n : ℝ) - 2) * ∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3 ≤
      3 * ((1 + η) * (∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2) +
        (1 + 1 / η) * (2 * ∫ x in (0 : ℝ)..1, φ x ^ 2)) *
        ((n : ℝ) * ∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2 := by
  have h2 : 2 * (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hρc : Continuous fun t ↦ ∑ a, ν a * ‖u a t‖ ^ 2 :=
    continuous_finsetSum _ fun a _ ↦ continuous_const.mul ((hu a).norm.pow 2)
  have hgc : Continuous fun t ↦ cubeCut n 1 t ^ 2 * ∑ a, ν a * ‖u a t‖ ^ 2 :=
    ((continuous_cubeCut _ 1).pow 2).mul hρc
  have hg0 : ∀ t, 0 ≤ cubeCut n 1 t ^ 2 * ∑ a, ν a * ‖u a t‖ ^ 2 := fun t ↦
    mul_nonneg (sq_nonneg _) (sum_nonneg fun a _ ↦ mul_nonneg (hν0 a) (sq_nonneg _))
  have hgz : ∀ t ∉ Icc 0 (n : ℝ), cubeCut n 1 t ^ 2 * ∑ a, ν a * ‖u a t‖ ^ 2 = 0 := fun t ht ↦ by
    rw [cubeCut_eq_zero one_pos fun h ↦ ht (Ioo_subset_Icc_self h)]
    ring
  have hg1 : ∀ t ∈ Icc (1 : ℝ) (n - 1), cubeCut n 1 t ^ 2 * ∑ a, ν a * ‖u a t‖ ^ 2 = φ t ^ 2 :=
    fun t ht ↦ by rw [cubeCut_eq_one one_pos ht.1 ht.2, hρ]; ring
  have hp : (0 : ℝ) < 5 / 3 := by norm_num
  have hk := kineticWith_cubeState hK one_pos h2 hS hu hd hi hi2 horth fun j ↦ ⟨hν0 j, hν1 j⟩
  rw [lintegral_coordProd_rpow hn0 hgc hg0 hgz hp] at hk
  have hA0 : 0 ≤ ∑ a, ν a * ∫ t, ‖cutFactorDeriv n 1 (u a) (u' a) t‖ ^ 2 :=
    sum_nonneg fun a _ ↦ mul_nonneg (hν0 a) (integral_nonneg fun t ↦ sq_nonneg _)
  have hB0 : 0 ≤ ∑ a, ν a * ∫ t, ‖cutFactor n 1 (u a) t‖ ^ 2 :=
    sum_nonneg fun a _ ↦ mul_nonneg (hν0 a) (integral_nonneg fun t ↦ sq_nonneg _)
  rw [← ENNReal.ofReal_mul hK0,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (by norm_num) hA0) (sq_nonneg _))] at hk
  have hX0 : 0 ≤ ∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3) :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ Real.rpow_nonneg (sq_nonneg _) _
  have hI := integral_rpow_ge_periods hn hper (continuous_sq_of_density hu hρ) hgc hg0 hgz hg1 hp
  have hA := sum_integral_cutFactorDeriv_le hn hu hi hi2 hν0 hper hρ hη
  have hB := sum_integral_cutFactor_le hn hu horth hν0 hper hρ
  have hB2 := pow_le_pow_left₀ hB0 hB 2
  calc K * (((n : ℝ) - 2) * ∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
      ≤ K * (∫ t, (cubeCut n 1 t ^ 2 * ∑ a, ν a * ‖u a t‖ ^ 2) ^ ((5 : ℝ) / 3)) ^ 3 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (by linarith) hX0) hI 3) hK0
    _ ≤ _ := hk
    _ ≤ _ := mul_le_mul_of_nonneg_left hB2 (mul_nonneg (by norm_num) hA0)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num))
        (sq_nonneg _)

end State

/-- The kinetic energy inequality with constant `K ≥ 0` for every number of functions gives the
joint inequality with the constant `K` in the limit of many periods for every `1`-periodic profile.
-/
theorem jointLimitWith_of_kineticInequalityWith (hK0 : 0 ≤ K)
    (hK : ∀ N, KineticInequalityWith K N) {φ : ℝ → ℝ} (hper : Function.Periodic φ 1) :
    JointLimitWith K φ := by
  intro ε hε
  obtain ⟨X, hX⟩ : ∃ X, X = ∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3) := ⟨_, rfl⟩
  obtain ⟨N₁, hN⟩ : ∃ N₁, N₁ = ∫ x in (0 : ℝ)..1, φ x ^ 2 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ Real.rpow_nonneg (sq_nonneg _) _
  have hKX : 0 ≤ K * X ^ 3 := mul_nonneg hK0 (pow_nonneg hX0 3)
  obtain ⟨η, hηdef⟩ : ∃ η, η = ε / (2 * (K * X ^ 3) + 1) := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    exact div_pos hε (by linarith)
  have hηK : η * (K * X ^ 3) ≤ ε / 2 := by
    rw [hηdef, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) two_pos]
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c, c = 6 * N₁ ^ 3 * (1 + 1 / η) := ⟨_, rfl⟩
  refine ⟨⌈2 * (6 * (K * X ^ 3) + c) / ε⌉₊ + 2,
    fun n hn _ m u u' S ν hS hu _ _ hd hi hi2 horth hν0 hν1 hρ ↦ ?_⟩
  rw [← hX, ← hN]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Nat.le_add_left 2 _).trans hn
  have hbig : 2 * (6 * (K * X ^ 3) + c) ≤ ε * n := by
    have h1 : 2 * (6 * (K * X ^ 3) + c) / ε ≤ (⌈2 * (6 * (K * X ^ 3) + c) / ε⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈2 * (6 * (K * X ^ 3) + c) / ε⌉₊ : ℝ) ≤ n := by
      exact_mod_cast (Nat.le_add_right _ 2).trans hn
    rw [div_le_iff₀ hε] at h1
    nlinarith [mul_le_mul_of_nonneg_right h2 hε.le]
  have hcube := cube_bound_with hK0 hK hper hn2 hS hu hd (fun j ↦ hi j 0 n) (fun j ↦ hi2 j 0 n)
    horth hν0
    hν1 hρ hη
  rw [← hX, ← hN] at hcube
  have h := le_of_cube_bound (W := 3 * N₁ ^ 2 * ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2)
    hKX hη hηK hε hn2 hbig (by
      rw [hc]
      calc K * X ^ 3 * ((n : ℝ) - 2) ^ 3 = K * (((n : ℝ) - 2) * X) ^ 3 := by ring
        _ ≤ _ := hcube
        _ = _ := by ring)
  calc K * X ^ 3 ≤ 3 * N₁ ^ 2 * (∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2) / n + ε := h
    _ = _ := by ring

/-- The joint inequality with the constant `K` in the limit of many periods gives the joint
inequality in Bloch form with the constant `K`: the `2r + 1` twisted copies of a torus state of `n`
periods form a torus state of `(2r + 1) n` periods with the same density (`twistCopy_kinetic`). -/
theorem jointLatticeWith_of_jointLimitWith {φ : ℝ → ℝ} (h : JointLimitWith K φ) :
    JointLatticeWith K φ := by
  intro n hn m u u' S ν hS hu hup hu'p hd hi hi2 horth hν0 hν1 hρ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r, hr⟩ := h ε hε
  set e : Fin m × Fin (2 * r + 1) ≃ Fin (m * (2 * r + 1)) := finProdFinEquiv with he
  set v : Fin (m * (2 * r + 1)) → ℝ → ℂ := fun i ↦ twistCopy r n u (e.symm i) with hv
  set v' : Fin (m * (2 * r + 1)) → ℝ → ℂ := fun i ↦ twistCopyDeriv r n u u' (e.symm i)
    with hv'
  set μ : Fin (m * (2 * r + 1)) → ℝ := fun i ↦ ν (e.symm i).1 with hμ
  have hN : r ≤ (2 * r + 1) * n :=
    le_trans (by omega : r ≤ 2 * r + 1) (Nat.le_mul_of_pos_right _ hn)
  have hpos : 0 < (2 * r + 1) * n := Nat.mul_pos (by omega) hn
  have hcast : (((2 * r + 1) * n : ℕ) : ℝ) = (2 * r + 1) * (n : ℝ) := by push_cast; ring
  have hcont : ∀ i, Continuous (v i) := fun i ↦ by
    have := hu (e.symm i).1
    change Continuous fun x ↦ twistCopy r n u (e.symm i) x
    simp only [twistCopy]
    fun_prop
  have hper : ∀ i, Function.Periodic (v i) (((2 * r + 1) * n : ℕ) : ℝ) := fun i ↦ by
    rw [hcast]
    exact twistCopy_periodic r hnR hup _
  have hper' : ∀ i, Function.Periodic (v' i) (((2 * r + 1) * n : ℕ) : ℝ) := fun i ↦ by
    rw [hcast]
    exact twistCopyDeriv_periodic r hnR hup hu'p _
  have hder : ∀ i, ∀ x ∉ S, HasDerivAt (v i) (v' i x) x := fun i ↦
    twistCopy_hasDerivAt r n hd (e.symm i)
  have hint : ∀ i a b, IntervalIntegrable (v' i) volume a b := by
    intro i a b
    have hc : Continuous fun x ↦
        (twistFreq r n (e.symm i).2 : ℂ) * Complex.I * u (e.symm i).1 x := by
      have := hu (e.symm i).1
      fun_prop
    have h1 := (hi (e.symm i).1 a b).add (hc.intervalIntegrable a b)
    have hexp : Continuous fun x : ℝ ↦
        Complex.exp ((twistFreq r n (e.symm i).2 : ℂ) * x * Complex.I) := by fun_prop
    exact (h1.continuousOn_mul hexp.continuousOn).const_mul _
  have hint2 : ∀ i a b, IntervalIntegrable (fun x ↦ ‖v' i x‖ ^ 2) volume a b := by
    intro i a b
    simp only [hv', norm_twistCopyDeriv_sq]
    exact (intervalIntegrable_twist_sq (hu _) (hi _ a b) (hi2 _ a b) _).const_mul _
  have horth' : ∀ i j, ∫ x in (0 : ℝ)..(((2 * r + 1) * n : ℕ) : ℝ),
      starRingEnd ℂ (v i x) * v j x = if i = j then 1 else 0 := by
    intro i j
    rw [hcast]
    simp only [hv]
    rw [twistCopy_inner r hnR hu hup horth]
    simp only [e.symm.injective.eq_iff]
  have hdens : ∀ x, ∑ i, μ i * ‖v i x‖ ^ 2 = φ x ^ 2 := by
    intro x
    rw [← hρ x, ← twistCopy_density r n u ν x]
    exact e.symm.sum_comp (fun p ↦ ν p.1 * ‖twistCopy r n u p x‖ ^ 2)
  have hkin : ∑ i, μ i * ∫ x in (0 : ℝ)..(((2 * r + 1) * n : ℕ) : ℝ), ‖v' i x‖ ^ 2
      = (2 * r + 1) * ((∑ a, ν a * ∫ x in (0 : ℝ)..n, ‖u' a x‖ ^ 2)
        + π ^ 2 / (3 * (n : ℝ) ^ 2) * (1 - 1 / (2 * r + 1) ^ 2) * ∑ a, ν a) := by
    rw [hcast, ← twistCopy_kinetic r hnR hu hup hu'p hi hi2 horth ν]
    exact e.symm.sum_comp (fun p ↦ ν p.1 * ∫ x in (0 : ℝ)..(2 * r + 1) * n,
      ‖twistCopyDeriv r n u u' p x‖ ^ 2)
  have key := hr ((2 * r + 1) * n) hN hpos (m * (2 * r + 1)) v v' S μ hS hcont hper hper' hder
    hint hint2 horth' (fun i ↦ hν0 _) (fun i ↦ hν1 _) hdens
  rw [hkin, hcast] at key
  have hM : (0 : ℝ) < 2 * r + 1 := by positivity
  have hsν : 0 ≤ ∑ a, ν a := Finset.sum_nonneg fun a _ ↦ hν0 a
  have hlat : π ^ 2 / (3 * (n : ℝ) ^ 2) * (1 - 1 / (2 * r + 1) ^ 2) * ∑ a, ν a
      ≤ π ^ 2 / (3 * (n : ℝ) ^ 2) * ∑ a, ν a := by
    rw [show π ^ 2 / (3 * (n : ℝ) ^ 2) * (1 - 1 / (2 * r + 1) ^ 2) * ∑ a, ν a
      = (1 - 1 / (2 * r + 1) ^ 2) * (π ^ 2 / (3 * (n : ℝ) ^ 2) * ∑ a, ν a) by ring]
    refine mul_le_of_le_one_left (by positivity) ?_
    have : (0 : ℝ) ≤ 1 / (2 * r + 1) ^ 2 := by positivity
    linarith
  have hle : (2 * r + 1) * ((∑ a, ν a * ∫ x in (0 : ℝ)..n, ‖u' a x‖ ^ 2)
        + π ^ 2 / (3 * (n : ℝ) ^ 2) * (1 - 1 / (2 * r + 1) ^ 2) * ∑ a, ν a)
        / ((2 * r + 1) * n)
      ≤ ((∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2) + π ^ 2 / (3 * n ^ 2) * ∑ j, ν j) / n := by
    rw [mul_div_mul_left _ _ hM.ne']
    exact div_le_div_of_nonneg_right (by linarith) hnR.le
  have h3 : (0 : ℝ) ≤ 3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hle h3]

/-- The joint inequality in Bloch form with the constant `K ≥ 0` from the kinetic energy inequality
with constant `K` for every number of functions. -/
theorem jointLatticeWith_of_kineticInequalityWith (hK0 : 0 ≤ K)
    (hK : ∀ N, KineticInequalityWith K N) {φ : ℝ → ℝ} (hper : Function.Periodic φ 1) :
    JointLatticeWith K φ :=
  jointLatticeWith_of_jointLimitWith (jointLimitWith_of_kineticInequalityWith hK0 hK hper)

/-- A defect of the joint inequality in Bloch form with the constant `K ≥ 0` at a `1`-periodic
profile is a defect of the kinetic energy inequality with constant `K` for some number of functions.
-/
theorem exists_not_kineticInequalityWith_of_not_jointLatticeWith (hK0 : 0 ≤ K) {φ : ℝ → ℝ}
    (hper : Function.Periodic φ 1) (h : ¬ JointLatticeWith K φ) :
    ∃ N, ¬ KineticInequalityWith K N := by
  by_contra hc
  exact h (jointLatticeWith_of_kineticInequalityWith hK0
    (fun N ↦ by by_contra hN; exact hc ⟨N, hN⟩) hper)

end General

/-- The spectral inequality with constant `c L^cl_{1,3}`, `c > 0`, gives the joint inequality in
Bloch form with the constant `c^{-2/3} K₃^cl` at every `1`-periodic profile. -/
theorem jointLatticeWith_of_spectralBound {c : ℝ} (hc : 0 < c) (hS : SpectralBound c)
    {φ : ℝ → ℝ} (hper : Function.Periodic φ 1) :
    JointLatticeWith (c ^ (-(2 / 3 : ℝ)) * Kcl3) φ :=
  jointLatticeWith_of_kineticInequalityWith (mul_nonneg (Real.rpow_nonneg hc.le _) Kcl3_pos.le)
    ((spectralBound_iff_kineticInequalityWith hc).1 hS) hper

/-- A lower bound for the sharp constant from one torus state of `n` periods with a `1`-periodic
density `φ²`: with `N = ∫₀¹ φ²`, `X = ∫₀¹ (φ²)^{5/3}` and the kinetic energy per period
`T = (T_n + (π²/(3n²)) ∑_j ν_j)/n` of its twisted average, `3 N² T < c^{-2/3} K₃^cl X³` refutes the
spectral inequality with constant `c L^cl_{1,3}`. -/
theorem not_spectralBound_of_latticeState {φ : ℝ → ℝ} (hper : Function.Periodic φ 1) {n : ℕ}
    (hn : 0 < n) {m : ℕ} {u u' : Fin m → ℝ → ℂ} {S : Set ℝ} {ν : Fin m → ℝ} (hSc : S.Countable)
    (hu : ∀ j, Continuous (u j)) (hup : ∀ j, Function.Periodic (u j) n)
    (hu'p : ∀ j, Function.Periodic (u' j) n) (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x)
    (hi : ∀ j a b, IntervalIntegrable (u' j) volume a b)
    (hi2 : ∀ j a b, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume a b)
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∀ j, ν j ≤ 1) (hρ : ∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2)
    {N X T c : ℝ} (hN : ∫ x in (0 : ℝ)..1, φ x ^ 2 = N)
    (hX : ∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3) = X)
    (hT : ((∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2) + π ^ 2 / (3 * n ^ 2) * ∑ j, ν j) / n = T)
    (hc : 0 < c) (hlt : 3 * N ^ 2 * T < c ^ (-(2 / 3 : ℝ)) * Kcl3 * X ^ 3) :
    ¬ SpectralBound c := by
  intro hS
  have h := jointLatticeWith_of_spectralBound hc hS hper n hn m u u' S ν hSc hu hup hu'p hd hi
    hi2 horth hν0 hν1 hρ
  rw [hN, hX, hT] at h
  exact absurd h (not_le.2 hlt)

/-- For `c, Φ > 0`, `c < Φ^{-3/2}` gives `Φ < c^{-2/3}`. -/
theorem lt_rpow_neg_two_thirds_of_lt {c Φ : ℝ} (hc : 0 < c) (hΦ : 0 < Φ)
    (h : c < Φ ^ (-(3 / 2 : ℝ))) : Φ < c ^ (-(2 / 3 : ℝ)) := by
  have h1 := Real.rpow_lt_rpow_of_neg hc h (by norm_num : -(2 / 3 : ℝ) < 0)
  rwa [← Real.rpow_mul hΦ.le, show (-(3 / 2 : ℝ)) * (-(2 / 3 : ℝ)) = 1 by norm_num,
    Real.rpow_one] at h1

/-- The lower bound `L_{1,3} ≥ Φ^{-3/2} L^cl_{1,3}` from one torus state with ratio
`Φ = 3 N² T / (K₃^cl X³) > 0`: the spectral inequality with constant `c L^cl_{1,3}` fails for every
`0 < c < Φ^{-3/2}`. -/
theorem not_spectralBound_of_lt_rpow_ratio {φ : ℝ → ℝ} (hper : Function.Periodic φ 1) {n : ℕ}
    (hn : 0 < n) {m : ℕ} {u u' : Fin m → ℝ → ℂ} {S : Set ℝ} {ν : Fin m → ℝ} (hSc : S.Countable)
    (hu : ∀ j, Continuous (u j)) (hup : ∀ j, Function.Periodic (u j) n)
    (hu'p : ∀ j, Function.Periodic (u' j) n) (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x)
    (hi : ∀ j a b, IntervalIntegrable (u' j) volume a b)
    (hi2 : ∀ j a b, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume a b)
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∀ j, ν j ≤ 1) (hρ : ∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2)
    {N X T c : ℝ} (hN : ∫ x in (0 : ℝ)..1, φ x ^ 2 = N)
    (hX : ∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3) = X)
    (hT : ((∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2) + π ^ 2 / (3 * n ^ 2) * ∑ j, ν j) / n = T)
    (hc : 0 < c) (hΦ : 0 < 3 * N ^ 2 * T / (Kcl3 * X ^ 3))
    (hcΦ : c < (3 * N ^ 2 * T / (Kcl3 * X ^ 3)) ^ (-(3 / 2 : ℝ))) : ¬ SpectralBound c := by
  have hX0 : 0 ≤ X := by
    rw [← hX]
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ Real.rpow_nonneg (sq_nonneg _) _
  have hB : Kcl3 * X ^ 3 ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hΦ
    exact lt_irrefl 0 hΦ
  have hB0 : 0 < Kcl3 * X ^ 3 :=
    lt_of_le_of_ne (mul_nonneg Kcl3_pos.le (pow_nonneg hX0 3)) (Ne.symm hB)
  have h1 := lt_rpow_neg_two_thirds_of_lt hc hΦ hcΦ
  refine not_spectralBound_of_latticeState hper hn hSc hu hup hu'p hd hi hi2 horth hν0 hν1 hρ hN
    hX hT hc ?_
  calc 3 * N ^ 2 * T = 3 * N ^ 2 * T / (Kcl3 * X ^ 3) * (Kcl3 * X ^ 3) :=
        (div_mul_cancel₀ _ hB).symm
    _ < c ^ (-(2 / 3 : ℝ)) * (Kcl3 * X ^ 3) := mul_lt_mul_of_pos_right h1 hB0
    _ = c ^ (-(2 / 3 : ℝ)) * Kcl3 * X ^ 3 := by ring

/-- The constant state `u = 1` on one period with occupation `1` (density `φ² = 1`, `N = X = 1`,
`T = π²/3`) has the ratio `Φ = π²/K₃^cl`: the spectral inequality with constant `c L^cl_{1,3}` fails
for every `0 < c < (π²/K₃^cl)^{-3/2}`. -/
theorem not_spectralBound_of_lt_constantState {c : ℝ} (hc : 0 < c)
    (hcΦ : c < (π ^ 2 / Kcl3) ^ (-(3 / 2 : ℝ))) : ¬ SpectralBound c := by
  have hΦ : 0 < π ^ 2 / Kcl3 := div_pos (pow_pos Real.pi_pos 2) Kcl3_pos
  have h1 := lt_rpow_neg_two_thirds_of_lt hc hΦ hcΦ
  rw [div_lt_iff₀ Kcl3_pos] at h1
  refine not_spectralBound_of_latticeState (φ := fun _ ↦ 1) (n := 1) (m := 1)
    (u := fun _ _ ↦ 1) (u' := fun _ _ ↦ 0) (S := ∅) (ν := fun _ ↦ 1) (N := 1) (X := 1)
    (T := π ^ 2 / 3) (fun _ ↦ rfl) Nat.one_pos countable_empty (fun _ ↦ continuous_const)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ x _ ↦ hasDerivAt_const x 1)
    (fun _ _ _ ↦ intervalIntegrable_const (c := (0 : ℂ)))
    (fun _ _ _ ↦ intervalIntegrable_const (c := ‖(0 : ℂ)‖ ^ 2)) ?_ (fun _ ↦ zero_le_one)
    (fun _ ↦ le_rfl) (fun _ ↦ by simp) (by simp) (by simp) (by simp) hc ?_
  · intro i j
    simp [Subsingleton.elim i j]
  · calc 3 * (1 : ℝ) ^ 2 * (π ^ 2 / 3) = π ^ 2 := by ring
      _ < c ^ (-(2 / 3 : ℝ)) * Kcl3 := h1
      _ = c ^ (-(2 / 3 : ℝ)) * Kcl3 * 1 ^ 3 := by ring

end LiebThirringSum
