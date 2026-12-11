import TwoColumnEquality.Pairs
import TwoColumnEquality.Krylov
import TwoColumnEquality.Inverse

/-!
# From a base matrix to a simple spectrum with `x_2 = y_2`

A base: entries `u0 ≠ 0` above the diagonal and numbers `c` with `2 u0_{ab}² - c_a - c_b = κ` for
all `a < b`, such that `B(u0)` has a simple spectrum. The equations `g_p = g_{p0}` (`p ≠ p0`)
together with `u_{p0} = u0_{p0}` have, at `ε = 0`, the derivative `δ ↦ (4 u0_p δ_p - 4 u0_{p0}
δ_{p0}, δ_{p0})`, which is injective; the inverse function theorem gives `ε ≠ 0` and `u` with all
`g_p` equal, so that all errors of two columns of `K = I + ε B(u) + ε² diag(e)` are equal; the
spectrum of `B(u) + ε diag(e)` stays simple (Krylov determinant) and `1 + ε mu` stays positive.
-/

set_option autoImplicit false

namespace TwoColumnEquality

open Matrix Finset Filter Topology

variable {n : ℕ}

/-- The pair `(0, 1)`. -/
def pair01 (hn : 2 ≤ n) : Pair n :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩

/-- The equations: `g_p - g_{p0}` for `p ≠ p0` and `u_{p0}` at `p0`. -/
noncomputable def Phi (c : Fin n → ℝ) (p0 : Pair n) (z : ℝ × (Pair n → ℝ)) : Pair n → ℝ :=
  fun p => if p = p0 then z.2 p0 else gg c z.1 z.2 p.1.1 p.1.2 - gg c z.1 z.2 p0.1.1 p0.1.2

/-- An eigenvalue is bounded by the sum of the absolute values of the entries. -/
theorem abs_le_sum_abs {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ orthogonalGroup (Fin n) ℝ)
    {mu : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℝ} (h : SeidelVolumeSampling.conj W mu = M)
    (i : Fin n) : |mu i| ≤ ∑ j, ∑ k, |M j k| := by
  have hd : diagonal mu = W * M * Wᵀ := by
    rw [← h, SeidelVolumeSampling.conj]
    calc diagonal mu = W * Wᵀ * diagonal mu * (W * Wᵀ) := by
          rw [SeidelVolumeSampling.mul_transpose_of_mem hW, Matrix.one_mul, Matrix.mul_one]
      _ = W * (Wᵀ * diagonal mu * W) * Wᵀ := by simp only [Matrix.mul_assoc]
  have hi : mu i = ∑ k, (∑ j, W i j * M j k) * W i k := by
    have := congrFun (congrFun hd i) i
    rw [diagonal_apply_eq] at this
    rw [this, Matrix.mul_apply]
    simp [Matrix.mul_apply, transpose_apply]
  have hw : ∀ j, |W i j| ≤ 1 := fun j => abs_le.mpr (SeidelVolumeSampling.entry_mem hW i j)
  rw [hi, Finset.sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (hw k)).trans ?_
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw j)

theorem continuous_MM (c : Fin n → ℝ) :
    Continuous fun z : ℝ × (Pair n → ℝ) => MM c z.1 z.2 := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [MM, Bm, Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, diagonal_apply,
    smul_eq_mul]
  split_ifs
  · exact (contDiff_ent (m := 0) i j).continuous.add
      (continuous_fst.mul (contDiff_ee (m := 0) c i).continuous)
  · exact (contDiff_ent (m := 0) i j).continuous.add (continuous_fst.mul continuous_const)

/-- A base gives a simple positive spectrum with `x_2 = y_2`. -/
theorem exists_of_base (hn : 3 ≤ n) (c : Fin n → ℝ) (u0 : Pair n → ℝ) (h0 : ∀ p, u0 p ≠ 0)
    (κ : ℝ) (hκ : ∀ p : Pair n, 2 * u0 p ^ 2 - c p.1.1 - c p.1.2 = κ)
    {W0 : Matrix (Fin n) (Fin n) ℝ} (hW0 : W0 ∈ orthogonalGroup (Fin n) ℝ) {mu0 : Fin n → ℝ}
    (hmu0 : Function.Injective mu0) (hc0 : SeidelVolumeSampling.conj W0 mu0 = Bm u0) :
    ∃ lam : Fin n → ℝ, (∀ i, 0 < lam i) ∧ Function.Injective lam ∧ x 2 lam = y 2 lam := by
  set p0 := pair01 (by omega : 2 ≤ n)
  set v : Fin n → ℝ := W0ᵀ *ᵥ fun _ => 1
  set Φ := Phi c p0
  have hMc := continuous_MM c
  have hU : ∀ᶠ z in 𝓝 ((0 : ℝ), u0), (∀ p : Pair n, DD c z.1 z.2 p.1.1 p.1.2 ≠ 0) ∧
      (krylov (MM c z.1 z.2) v).det ≠ 0 ∧ |z.1| * ∑ j, ∑ k, |MM c z.1 z.2 j k| < 1 := by
    have hM0 : MM c 0 u0 = Bm u0 := by simp [MM]
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · refine Filter.eventually_all.mpr fun p => ?_
      exact (contDiff_DD (m := 0) c p.1.1 p.1.2).continuous.continuousAt.eventually_ne
        (by simp [DD_zero])
    · refine ((continuous_det_krylov v).comp hMc).continuousAt.eventually_ne ?_
      simp only [Function.comp, hM0, ← hc0]
      exact krylov_ne_zero hW0 hmu0
    · refine ContinuousAt.eventually_lt ?_ continuousAt_const (by simp)
      exact ((continuous_abs.comp continuous_fst).mul (continuous_finsetSum _ fun j _ =>
        continuous_finsetSum _ fun k _ => continuous_abs.comp
          ((continuous_apply k).comp ((continuous_apply j).comp hMc)))).continuousAt
  have hΦ : ContDiffAt ℝ 1 Φ (0, u0) := by
    refine contDiffAt_pi.mpr fun p => ?_
    by_cases hp : p = p0
    · simp only [Φ, Phi, hp, if_true]
      exact ((contDiff_apply ℝ ℝ p0).comp contDiff_snd).contDiffAt
    · simp only [Φ, Phi, hp, if_false]
      exact (contDiffAt_gg c _ _ (by simp [DD_zero])).sub
        (contDiffAt_gg c _ _ (by simp [DD_zero]))
  have hzero : ∀ (w : Pair n → ℝ) (p : Pair n), p ≠ p0 →
      Φ (0, w) p = 2 * w p ^ 2 - 2 * w p0 ^ 2 - c p.1.1 - c p.1.2 + c p0.1.1 + c p0.1.2 := by
    intro w p hp
    simp only [Φ, Phi, hp, if_false]
    rw [gg_zero c _ (ne_of_lt p.2), gg_zero c _ (ne_of_lt p0.2), ent_pair, ent_pair]
    ring
  have hinj : ∀ δ : Pair n → ℝ, HasDerivAt (fun t : ℝ => Φ (0, u0 + t • δ)) 0 0 → δ = 0 := by
    intro δ hδ
    rw [hasDerivAt_pi] at hδ
    have hd0 : δ p0 = 0 := by
      have h1 : HasDerivAt (fun t : ℝ => u0 p0 + t * δ p0) (δ p0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δ p0)).const_add (u0 p0)
      have h2 := h1.congr_of_eventuallyEq (f₁ := fun t : ℝ => Φ (0, u0 + t • δ) p0)
        (Eventually.of_forall fun t => by simp [Φ, Phi])
      exact ((hδ p0).unique h2).symm
    funext p
    by_cases hp : p = p0
    · rw [hp, hd0]
      rfl
    · have h1 : HasDerivAt (fun t : ℝ =>
          (2 * u0 p ^ 2 - 2 * u0 p0 ^ 2 - c p.1.1 - c p.1.2 + c p0.1.1 + c p0.1.2) +
            (4 * u0 p * δ p - 4 * u0 p0 * δ p0) * t + (2 * δ p ^ 2 - 2 * δ p0 ^ 2) * t ^ 2)
          (4 * u0 p * δ p - 4 * u0 p0 * δ p0) 0 := by
        have := (((hasDerivAt_id (0 : ℝ)).const_mul (4 * u0 p * δ p - 4 * u0 p0 * δ p0)).add
          ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (2 * δ p ^ 2 - 2 * δ p0 ^ 2))).const_add
          (2 * u0 p ^ 2 - 2 * u0 p0 ^ 2 - c p.1.1 - c p.1.2 + c p0.1.1 + c p0.1.2)
        simpa [add_assoc] using this
      have h2 := h1.congr_of_eventuallyEq (f₁ := fun t : ℝ => Φ (0, u0 + t • δ) p)
        (Eventually.of_forall fun t => by
          dsimp only
          rw [hzero _ p hp]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring)
      have h3 := (hδ p).unique h2
      rw [hd0, Pi.zero_apply] at h3
      have : u0 p * δ p = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (h0 p)
  obtain ⟨ε, u, hε, ⟨hD, hKr, hb⟩, hsol⟩ := exists_of_injective Φ u0 hΦ hinj hU
  have hΦ0 : ∀ p, p ≠ p0 → Φ (0, u0) p = 0 := by
    intro p hp
    rw [hzero u0 p hp]
    have := hκ p
    have := hκ p0
    linarith
  have hall : ∀ p : Pair n, gg c ε u p.1.1 p.1.2 = gg c ε u p0.1.1 p0.1.2 := by
    intro p
    by_cases hp : p = p0
    · rw [hp]
    · have := congrFun hsol p
      rw [hΦ0 p hp] at this
      simp only [Φ, Phi, hp, if_false] at this
      linarith
  have hall' : ∀ a b : Fin n, a ≠ b →
      gg c ε u a b = gg c ε u p0.1.1 p0.1.2 ∧ DD c ε u a b ≠ 0 := by
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨hall ⟨(a, b), h⟩, hD ⟨(a, b), h⟩⟩
    · exact ⟨(gg_comm c ε u a b).trans (hall ⟨(b, a), h⟩),
        fun h' => hD ⟨(b, a), h⟩ ((DD_comm c ε u b a).trans h')⟩
  obtain ⟨W, hW, mu, hmu⟩ := SeidelVolumeSampling.exists_conj (MM_isSymm c ε u)
  have hinjmu : Function.Injective mu :=
    injective_of_krylov hW (v := v) (by rw [hmu]; exact hKr)
  have hK : KK c ε u = conj W (fun i => 1 + ε * mu i) := by
    rw [KK, ← hmu, conj_eq_source, ← SeidelVolumeSampling.smul_one_add_conj hW, one_smul]
  have hpos : ∀ i, 0 < 1 + ε * mu i := by
    intro i
    have h1 := abs_le_sum_abs hW hmu i
    have h2 : |ε * mu i| < 1 := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) hb
    linarith [neg_abs_le (ε * mu i)]
  refine ⟨fun i => 1 + ε * mu i, hpos, fun i j hij => hinjmu ?_, ?_⟩
  · have : ε * mu i = ε * mu j := by simpa using hij
    exact mul_left_cancel₀ hε this
  · rw [x_eq_y_iff (by omega) hpos]
    refine ⟨W, hW, ((n - 2 : ℕ) : ℝ) + ε ^ 2 * gg c ε u p0.1.1 p0.1.2, fun I hI => ?_⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hI
    rw [← hK, error_KK c ε u hab (hall' a b hab).2, (hall' a b hab).1]

end TwoColumnEquality
