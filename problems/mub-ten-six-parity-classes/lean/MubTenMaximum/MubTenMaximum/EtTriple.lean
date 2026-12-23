import MubTenMaximum.EtOrbit
import MubTenMaximum.EtQubit
import MubTenMaximum.TurynTriple

set_option autoImplicit false

/-!
# A third basis unbiased to `1` and to `turynTen`

`et_exists`: there is `K ∈ U(10)` with `Unbiased 1 K` and `Unbiased turynTen K`. The
signed automorphism `g` of `paley9` of order 5 (`EtOrbit`) splits `ℂ^10` into the five planes
`E_r = span (etA μ_r, etB μ_r)`, `μ_r = ζ₅^r`, each mapped into itself by `turynTenᴴ`;
`flat_pair_of_block` (`EtQubit`) gives in each plane an antipodal pair `etA μ_r ± w_r etB μ_r` flat
to `1` and to `turynTen`; planes of distinct `μ` are orthogonal (`etRec_orth`). The ten columns,
divided by `√10`, form `K`.

* `et_exists`: the basis `K`.
* `ettriple_hyps_witness`: the hypotheses of the helper laws are satisfiable (a check, not used in
  any proof).
* `et_not_aRel`: on the MU triple `(1, turynTen, K)` relation (a) fails for every balance
  (`not_aRel_turyn_zero_one`): an MU triple through the Paley-Turyn pair exists, so a sign law for
  MU quadruples through that pair cannot use the triple alone; it needs the fourth basis.

Decide sites: none.
-/

namespace MubTenMaximum

open Matrix Complex ComplexConjugate

theorem etRec_orth {μ μ' : ℂ} {x y : Fin 10 → ℂ} (hx : EtRec μ x) (hy : EtRec μ' y) :
    (conj μ * μ' - 1) * (star x ⬝ᵥ y) = 0 := by
  have h : star x ⬝ᵥ y = conj μ * μ' * (star x ⬝ᵥ y) := by
    conv_lhs => rw [dotProduct, ← Equiv.sum_comp etEquiv]
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [etEquiv, Equiv.coe_fn_mk, Pi.star_apply]
    rw [hx k, hy k, star_mul', star_mul', Complex.star_def, map_intCast]
    linear_combination (conj μ * μ' * conj (x k) * y k) * etSign_sq' k
  linear_combination (-1 : ℂ) * h

theorem etRec_comb {μ : ℂ} (hμ : μ ^ 5 = 1) (t : ℂ) : EtRec μ (etA μ + t • etB μ) := by
  intro k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [etRec_A hμ k, etRec_B hμ k]
  ring

/-- The five 5th roots of unity. -/
noncomputable def etMu (r : Fin 5) : ℂ := zeta 5 ^ (r : ℕ)

theorem etMu_pow (r : Fin 5) : etMu r ^ 5 = 1 := by
  rw [etMu, ← pow_mul, mul_comm, pow_mul, (zeta_prim (by norm_num)).pow_eq_one, one_pow]

theorem etMu_normSq (r : Fin 5) : normSq (etMu r) = 1 := by
  rw [etMu, map_pow, normSq_eq_norm_sq, norm_zeta, one_pow, one_pow]

theorem etMu_conj (r : Fin 5) : conj (etMu r) * etMu r = 1 := by
  rw [← normSq_eq_conj_mul_self, etMu_normSq, ofReal_one]

theorem etMu_conj_ne {r r' : Fin 5} (h : r ≠ r') : conj (etMu r) * etMu r' - 1 ≠ 0 := by
  intro h0
  apply h
  have e : etMu r' = etMu r := by
    have h1 : etMu r * conj (etMu r) = 1 := by rw [mul_comm, etMu_conj]
    calc etMu r' = etMu r * conj (etMu r) * etMu r' := by rw [h1, one_mul]
      _ = etMu r * (conj (etMu r) * etMu r' - 1) + etMu r := by ring
      _ = etMu r := by rw [h0, mul_zero, zero_add]
  exact Fin.ext ((zeta_prim (by norm_num)).pow_inj r.isLt r'.isLt e.symm)

theorem etA_dot {μ : ℂ} (hc : conj μ * μ = 1) : star (etA μ) ⬝ᵥ etA μ = 5 := by
  have hp : ∀ n : ℕ, conj μ ^ n * μ ^ n = 1 := fun n => by rw [← mul_pow, hc, one_pow]
  norm_num [dotProduct, Fin.sum_univ_succ, etA, Complex.star_def, hp, hc]

theorem etB_dot {μ : ℂ} (hc : conj μ * μ = 1) : star (etB μ) ⬝ᵥ etB μ = 5 := by
  have hp : ∀ n : ℕ, conj μ ^ n * μ ^ n = 1 := fun n => by rw [← mul_pow, hc, one_pow]
  norm_num [dotProduct, Fin.sum_univ_succ, etB, Complex.star_def, hp, hc]

theorem etAB_dot (μ : ℂ) : star (etA μ) ⬝ᵥ etB μ = 0 := by
  simp [dotProduct, Fin.sum_univ_succ, etA, etB]

theorem etBA_dot (μ : ℂ) : star (etB μ) ⬝ᵥ etA μ = 0 := by
  simp [dotProduct, Fin.sum_univ_succ, etA, etB]

theorem etAB_entry {μ : ℂ} (hn : normSq μ = 1) (i : Fin 10) :
    etA μ i * etB μ i = 0 ∧ normSq (etA μ i) + normSq (etB μ i) = 1 := by
  fin_cases i <;> simp [etA, etB, hn]

theorem pair_dot {μ t t' : ℂ} (hc : conj μ * μ = 1) :
    star (etA μ + t • etB μ) ⬝ᵥ (etA μ + t' • etB μ) = 5 + conj t * t' * 5 := by
  simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, etA_dot hc, etB_dot hc, etAB_dot, etBA_dot, Complex.star_def]
  ring

theorem normSq_disj {x y α β : ℂ} (hxy : x * y = 0) (hα : normSq α = 1) (hβ : normSq β = 1) :
    normSq (α * x + β * y) = normSq x + normSq y := by
  rcases mul_eq_zero.1 hxy with h | h <;> simp [h, normSq_mul, hα, hβ]

theorem turynTenH_mem : turynTenᴴ ∈ unitaryGroup (Fin 10) ℂ := by
  rw [← star_eq_conjTranspose]
  exact Unitary.star_mem turynTen_mem_unitaryGroup

/-- Law Q in each plane `E_r`. -/
theorem et_block (r : Fin 5) : ∃ w : ℂ, normSq w = 1 ∧ ∀ σ : ℂ, (σ = 1 ∨ σ = -1) →
    ∃ α β : ℂ, normSq α = 1 ∧ normSq β = 1 ∧
      turynTenᴴ *ᵥ (etA (etMu r) + (σ * w) • etB (etMu r)) =
        α • etA (etMu r) + β • etB (etMu r) := by
  have hμ := etMu_pow r
  have hA := etRec_eq (etRec_mulVec turynTenH_etAut (etRec_A hμ))
  have hB := etRec_eq (etRec_mulVec turynTenH_etAut (etRec_B hμ))
  obtain ⟨w, hw, hq⟩ := flat_pair_of_block turynTenH_mem (N := 5) (by norm_num)
    (etA_dot (etMu_conj r)) (etB_dot (etMu_conj r)) (etAB_dot _) hA hB
  exact ⟨w, hw, fun σ hσ => ⟨_, _, (hq σ hσ).2.1, (hq σ hσ).2.2, (hq σ hσ).1⟩⟩

/-- The normalisation `1/√10`. -/
noncomputable def etC : ℂ := ((Real.sqrt ((10 : ℕ) : ℝ) : ℝ) : ℂ)⁻¹

theorem etC_star : star etC * etC = 10⁻¹ := by
  rw [mul_comm, etC, invSqrt_mul_star]
  norm_num

theorem etC_normSq : normSq etC = 10⁻¹ := by
  have h : ((normSq etC : ℝ) : ℂ) = ((10⁻¹ : ℝ) : ℂ) := by
    rw [normSq_eq_conj_mul_self, ← Complex.star_def, etC_star]
    push_cast
    rfl
  exact_mod_cast h

/-- A basis of `ℂ^10` unbiased to the standard basis and to the Paley-Turyn basis. -/
theorem et_exists : ∃ K : Matrix (Fin 10) (Fin 10) ℂ,
    K ∈ unitaryGroup (Fin 10) ℂ ∧ Unbiased 1 K ∧ Unbiased turynTen K := by
  choose w hw hq using et_block
  let e : Fin 5 × Fin 2 ≃ Fin 10 := finProdFinEquiv
  let sg : Fin 2 → ℂ := ![1, -1]
  have hsg : ∀ s, sg s = 1 ∨ sg s = -1 := by
    intro s
    fin_cases s
    · exact Or.inl rfl
    · exact Or.inr rfl
  let V : Fin 5 × Fin 2 → Fin 10 → ℂ :=
    fun p => etA (etMu p.1) + (sg p.2 * w p.1) • etB (etMu p.1)
  have hVn : ∀ p i, normSq (V p i) = 1 := fun p i => by
    obtain ⟨h0, h1⟩ := etAB_entry (etMu_normSq p.1) i
    have : V p i = 1 * etA (etMu p.1) i + (sg p.2 * w p.1) * etB (etMu p.1) i := by
      simp [V]
    rw [this, normSq_disj h0 (map_one normSq) (by
      rcases hsg p.2 with h | h <;> simp [h, hw]), h1]
  have hdot : ∀ p q, star (V p) ⬝ᵥ V q = if p = q then 10 else 0 := by
    rintro ⟨r, s⟩ ⟨r', s'⟩
    by_cases hr : r = r'
    · subst hr
      have hw1 : conj (w r) * w r = 1 := by
        rw [← normSq_eq_conj_mul_self, hw r, ofReal_one]
      have ht : conj (sg s * w r) * (sg s' * w r) = conj (sg s) * sg s' := by
        rw [map_mul]
        linear_combination (conj (sg s) * sg s') * hw1
      simp only [V]
      rw [pair_dot (etMu_conj r), ht]
      fin_cases s <;> fin_cases s' <;> norm_num [sg]
    · have h := etRec_orth (etRec_comb (etMu_pow r) (sg s * w r))
        (etRec_comb (etMu_pow r') (sg s' * w r'))
      rw [if_neg (fun h' => hr (congrArg Prod.fst h'))]
      exact (mul_eq_zero.1 h).resolve_left (etMu_conj_ne hr)
  refine ⟨Matrix.of fun i k => etC * V (e.symm k) i, ?_, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff']
    ext k k'
    rw [mul_apply, one_apply]
    simp only [star_apply, of_apply, star_mul']
    have : ∑ i, star etC * star (V (e.symm k) i) * (etC * V (e.symm k') i) =
        star etC * etC * (star (V (e.symm k)) ⬝ᵥ V (e.symm k')) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.star_apply]
      ring
    rw [this, hdot, etC_star]
    by_cases h : k = k'
    · subst h
      simp
    · rw [if_neg (fun h' => h (e.symm.injective h')), if_neg h, mul_zero]
  · intro i k
    rw [conjTranspose_one, Matrix.one_mul, of_apply, Complex.sq_norm, normSq_mul, etC_normSq,
      hVn]
    norm_num
  · intro i k
    obtain ⟨α, β, hα, hβ, hM⟩ := hq (e.symm k).1 (sg (e.symm k).2) (hsg _)
    obtain ⟨h0, h1⟩ := etAB_entry (etMu_normSq (e.symm k).1) i
    have hent : (turynTenᴴ * Matrix.of fun i k => etC * V (e.symm k) i) i k =
        etC * (α * etA (etMu (e.symm k).1) i + β * etB (etMu (e.symm k).1) i) := by
      rw [mul_apply]
      have hv := congrFun hM i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv
      rw [← hv, mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [of_apply, V]
      ring
    rw [hent, Complex.sq_norm, normSq_mul, etC_normSq, normSq_disj h0 hα hβ, h1]
    norm_num

/-- A check, not used in any proof: the hypotheses of `etRec_orth`,
`etRec_comb`, `etA_dot`, `etB_dot`, `pair_dot`, `etAB_entry`, `normSq_disj` are satisfiable
(`μ = μ' = 1`, `x = y = etA 1`, `x = 0`, `y = 1`, `α = β = 1`). -/
theorem ettriple_hyps_witness : (1 : ℂ) ^ 5 = 1 ∧ conj (1 : ℂ) * 1 = 1 ∧ normSq (1 : ℂ) = 1 ∧
    EtRec 1 (etA 1) ∧ (0 : ℂ) * 1 = 0 :=
  ⟨one_pow 5, by simp, map_one normSq, etRec_A (one_pow 5), zero_mul 1⟩

/-- On the MU triple `(1, turynTen, K)` of `et_exists` relation (a) fails for every balance of signs
(`not_aRel_turyn_zero_one` at `m = 5`): an MU triple through the Paley-Turyn pair exists, so a sign law
for MU quadruples through that pair must use the fourth basis. -/
theorem et_not_aRel : ∃ K : Matrix (Fin 10) (Fin 10) ℂ,
    K ∈ unitaryGroup (Fin 10) ℂ ∧ Unbiased 1 K ∧ Unbiased turynTen K ∧
      ∀ e : Fin 3 → Fin 10 → ℂ, (∀ x, BalancedSigns (e x)) →
        ¬ ARel ![signInv 1 (e 0), signInv turynTen (e 1), signInv K (e 2)] := by
  obtain ⟨K, hK, h1, h2⟩ := et_exists
  exact ⟨K, hK, h1, h2, fun e he =>
    not_aRel_turyn_zero_one (m := 5) ⟨2, rfl⟩ (by norm_num) paley9_isConference K e he⟩

end MubTenMaximum
