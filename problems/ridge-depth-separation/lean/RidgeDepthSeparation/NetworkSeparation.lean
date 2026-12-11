import RidgeDepthSeparation.NetworkTarget
import RidgeDepthSeparation.Sanity
import RidgeDepthSeparation.Counting

set_option autoImplicit false

/-!
# From a bound on the unit ball to the statement

The parameters of the network, and the passage from a lower bound for the oscillating radial
function on the unit ball to `Statement`.
-/

namespace RidgeDepthSeparation

open MeasureTheory Metric

/-- The oscillating radial function on `ℝ^d`. -/
noncomputable def target (d M : ℕ) (x : Space d) : ℝ :=
  1 / 2 + 1 / 2 * Real.sin (2 * Real.pi * M * ‖x‖ ^ d)

theorem target_continuous (d M : ℕ) : Continuous (target d M) := by
  unfold target
  fun_prop

/-- For `M = B d` the target is computed on the unit ball up to a given `ε` by a network of depth
three of width at most `C d³` with values in `[0, 1]` and Lipschitz constant at most `C d³`. -/
theorem exists_network (B : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℕ, 1 ≤ C ∧ ∀ d : ℕ, 2 ≤ d →
    ∃ F : Space d → ℝ, (∀ x, F x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∃ k : NNReal, LipschitzWith k F ∧ (k : ℝ) ≤ C * d ^ 3) ∧
      IsDepthThree (C * d ^ 3) F ∧ ∀ x, ‖x‖ ≤ 1 → |F x - target d (B * d) x| ≤ ε := by
  obtain ⟨c₀, hc₀⟩ := exists_nat_ge (2 * Real.pi * B / ε)
  obtain ⟨c₁, hc₁⟩ := exists_nat_ge (2 * Real.pi * B)
  set c := c₀ + 1 with hc
  have hpi := Real.pi_pos
  have hcε : 2 * (Real.pi * B) ≤ ε * c := by
    rw [div_le_iff₀ hε] at hc₀
    push_cast [hc]
    nlinarith
  have hc1 : (1 : ℝ) ≤ c := by push_cast [hc]; linarith [(Nat.cast_nonneg c₀ : (0 : ℝ) ≤ c₀)]
  refine ⟨2 * c + c₁, by omega, fun d hd => ?_⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 : (0 : ℝ) < d := by linarith
  have hcd : 1 ≤ c * d ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨F, h1, h2, h3, h4⟩ := exists_depthThree (M := B * d) hd hcd hcd
  have hk : (0 : ℝ) ≤ 2 * (Real.pi * (B * d : ℕ) * d) * √d := by positivity
  refine ⟨F, h1, ⟨⟨_, hk⟩, LipschitzWith.of_dist_le_mul fun x y => ?_, ?_⟩, h3.mono ?_, ?_⟩
  · rw [Real.dist_eq, dist_eq_norm]
    exact h2 x y
  · change 2 * (Real.pi * (B * d : ℕ) * d) * √d ≤ _
    have hs : √(d : ℝ) ≤ d := by
      rw [Real.sqrt_le_left hd0.le]
      nlinarith
    push_cast
    calc 2 * (Real.pi * (B * d) * d) * √(d : ℝ) ≤ 2 * (Real.pi * (B * d) * d) * d :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 2 * Real.pi * B * d ^ 3 := by ring
      _ ≤ (2 * c + c₁) * d ^ 3 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith
  · refine max_le ?_ ?_
    · calc 2 * d * (c * d ^ 2) = 2 * c * d ^ 3 := by ring
        _ ≤ (2 * c + c₁) * d ^ 3 := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    · calc 2 * (c * d ^ 2) = 2 * c * d ^ 2 := by ring
        _ ≤ (2 * c + c₁) * d ^ 3 := Nat.mul_le_mul (Nat.le_add_right _ _)
          (Nat.pow_le_pow_right (by omega) (by norm_num))
  · intro x hx
    refine (h4 x hx).trans ?_
    have e1 : Real.pi * (B * d : ℕ) * d / (c * d ^ 2 : ℕ) = Real.pi * B / c := by
      push_cast
      field_simp
    have e2 : Real.pi * (B * d : ℕ) * d * (d / (c * d ^ 2 : ℕ) ^ 2) =
        Real.pi * B / c * (1 / (c * d)) := by
      push_cast
      field_simp
    have hq : Real.pi * B / c ≤ ε / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hq0 : 0 ≤ Real.pi * B / c := by positivity
    have hone : 1 / ((c : ℝ) * d) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left hone hq0]

/-- The numbers `A` and `d` enter through `M = 256 A² d`. If on the unit ball every sum of at most
`A ^ d` ridge functions has squared error at least `225 / 4096` for the oscillating radial
function, for all `A ≥ 1` and `d ≥ 2`, then `Statement` holds. -/
theorem statement_of_unit_ball
    (h : ∀ A d : ℕ, 1 ≤ A → 2 ≤ d → ∀ r : ℕ, r ≤ A ^ d →
      ∀ (w : Fin r → Space d) (g : Fin r → ℝ → ℝ),
      (∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (uniformBall d 1)) →
      225 / 4096 ≤ ∫ x, (∑ j, g j (inner ℝ (w j) x) - target d (256 * A ^ 2 * d) x) ^ 2
        ∂uniformBall d 1) : Statement := by
  intro A₀
  set A := max 1 A₀ with hA
  have hA1 : 1 ≤ A := le_max_left _ _
  obtain ⟨C, hC, hnet⟩ := exists_network (256 * A ^ 2) (ε := 1 / 40) (by norm_num)
  refine ⟨C, fun d hd => ?_⟩
  obtain ⟨F, hF01, ⟨k, hFk, hk⟩, hF3, hFerr⟩ := hnet d hd
  have hR : (0 : ℝ) < C * d ^ 3 := by
    have : 0 < C := hC
    have : 0 < d := by omega
    positivity
  have hpow : A₀ ^ d ≤ A ^ d := Nat.pow_le_pow_left (le_max_right _ _) d
  have hunit : ∀ r : ℕ, r ≤ A ^ d → ∀ (w : Fin r → Space d) (g : Fin r → ℝ → ℝ),
      (∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (uniformBall d 1)) →
      1 / 24 ≤ ∫ x, (∑ j, g j (inner ℝ (w j) x) - F x) ^ 2 ∂uniformBall d 1 := by
    intro r hr w g hg
    have hT := h A d hA1 hd r hr w g hg
    have hS : MemLp (fun x => ∑ j, g j (inner ℝ (w j) x)) 2 (uniformBall d 1) :=
      memLp_finsetSum _ fun j _ => hg j
    have hI1 : Integrable (fun x => (∑ j, g j (inner ℝ (w j) x) - F x) ^ 2) (uniformBall d 1) :=
      (hS.sub (memLp_of_continuous 1 hF3.continuous)).integrable_sq
    have hI2 : Integrable (fun x => (∑ j, g j (inner ℝ (w j) x) -
        target d (256 * A ^ 2 * d) x) ^ 2) (uniformBall d 1) :=
      (hS.sub (memLp_of_continuous 1 (target_continuous _ _))).integrable_sq
    have hmono : ∫ x, (∑ j, g j (inner ℝ (w j) x) - target d (256 * A ^ 2 * d) x) ^ 2
        ∂uniformBall d 1 ≤ ∫ x, (11 / 10 * (∑ j, g j (inner ℝ (w j) x) - F x) ^ 2 + 11 / 1600)
        ∂uniformBall d 1 := by
      refine integral_mono_ae hI2 ((hI1.const_mul _).add (integrable_const _)) ?_
      filter_upwards [ae_mem_closedBall d 1] with x hx
      have hx1 := hFerr x (by simpa using hx)
      set a := ∑ j, g j (inner ℝ (w j) x) - F x with ha
      set b := F x - target d (256 * A ^ 2 * d) x with hb
      have hab : ∑ j, g j (inner ℝ (w j) x) - target d (256 * A ^ 2 * d) x = a + b := by
        rw [ha, hb]; ring
      have hb2 : b ^ 2 ≤ (1 / 40) ^ 2 := sq_le_sq' (by linarith [abs_le.1 hx1]) (abs_le.1 hx1).2
      simp only [hab]
      nlinarith [sq_nonneg (a - 10 * b)]
    rw [integral_add (hI1.const_mul _) (integrable_const _), integral_const_mul] at hmono
    simp at hmono
    linarith
  have hball := fun (r : ℕ) (hr : r ≤ A ^ d) => ridge_bound_scale hR (hunit r hr)
  refine ⟨fun x => F (((C : ℝ) * d ^ 3)⁻¹ • x), fun x => hF01 _, lipschitz_scale hR hFk hk,
    hF3.comp_smul _, ?_, fun r hr => hball r (hr.trans hpow)⟩
  intro N hN
  exact network_bound_of_ridge_bound (Nat.one_le_pow _ _ hA1) hball (hN.mono hpow)

/-- `Statement` from the ridge inequality and the energy bound of the target: the squared distance
of `1/2 + 1/2 sin (2 π · 16 m ‖x‖ ^ d)` to the radial polynomials of degree less than `m` in `‖x‖²`
is at least `15 / 256`. -/
theorem statement_of_ridge (hridge : RidgeStatement)
    (henergy : ∀ d m : ℕ, 2 ≤ d → 1 ≤ m → ∀ q : Polynomial ℝ, q.degree < m →
      15 / 256 ≤ ∫ x : Space d, (target d (16 * m) x - q.eval (‖x‖ ^ 2)) ^ 2 ∂uniformBall d 1) :
    Statement := by
  refine statement_of_unit_ball fun A d hA hd r hr w g hg => ?_
  have hm : 1 ≤ 16 * A ^ 2 * d := by
    have : 1 ≤ A ^ 2 := Nat.one_le_pow _ _ hA
    nlinarith
  have hcount := sixteen_mul_pow_le_choose hA hd
  set m := 16 * A ^ 2 * d with hmdef
  have hM : 256 * A ^ 2 * d = 16 * m := by rw [hmdef]; ring
  rw [hM]
  have hrN : 16 * r ≤ (m + d - 1).choose m := (Nat.mul_le_mul_left 16 hr).trans hcount
  have key := RidgeStatement.of_le hridge (d := d) (m := m) (r := r) (by omega) (by omega)
    (φ := fun t => 1 / 2 + 1 / 2 * Real.sin (2 * Real.pi * (16 * m : ℕ) * t ^ d))
    (memLp_of_continuous 1 (target_continuous d (16 * m))) (henergy d m hd hm) w g hg
  have hN : (0 : ℝ) < (m + d - 1).choose m := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hfrac : (r : ℝ) / (m + d - 1).choose m ≤ 1 / 16 := by
    rw [div_le_iff₀ hN]
    have : (16 : ℝ) * r ≤ (m + d - 1).choose m := by exact_mod_cast hrN
    linarith
  have hsym : ∀ x : Space d, (∑ j, g j (inner ℝ (w j) x) - target d (16 * m) x) ^ 2 =
      (target d (16 * m) x - ∑ j, g j (inner ℝ (w j) x)) ^ 2 := fun x => by ring
  simp only [hsym]
  refine le_trans ?_ key
  linarith

end RidgeDepthSeparation
