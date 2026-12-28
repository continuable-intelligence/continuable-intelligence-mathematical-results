import Mathlib
import LiebThirringSum.LevelDescent

set_option autoImplicit false

/-!
# The trace of the form on an orthonormal family: the Hölder step and the descent identity

For a form `q`, levels `a_k ≥ 0` with orthonormal states `ψ_k` and an orthonormal family `u_j`
with occupations `ν_j ≥ 0`: if `q(u_j) ≤ Σ_k a_k² ⟪ψ_k, u_j⟫²` for every `j`, then
`(max (Σ_j ν_j q(u_j)) 0)³ ≤ (Σ_k a_k³)² Σ_j ν_j³`, the trace Hölder inequality with the exponents
`3/2` and `3`. On the levels of a continuous `V` vanishing on `|x| ≥ R` the right side is at most
`(3/16)² (∫ V²)² Σ_j ν_j³` by `sum_cube_le_of_levels`.

* `cube_le_of_two_cauchy`: `x_i² ≤ α_i ζ_i` and `ζ_i² ≤ x_i ω_i` give `(Σ x)³ ≤ (Σ α)² Σ ω`;
* `sum_sq_mul_cube_le`: `(Σ a² w)³ ≤ (Σ a³)² Σ w³`;
* `sum_mul_cube_le`: `(Σ p ν)³ ≤ (Σ p)² Σ p ν³`;
* `trace_cube_le_of_coordinates`: the trace step in the coordinates `c_jk` with Bessel's
  inequality in both indices;
* `trace_cube_le_of_orthonormal`: the same for orthonormal families of a real inner product space;
* `trace_cube_le_of_levels`, `trace_cube_le_of_levels_card`: the same on the levels of the class
  of `sum_cube_le_of_levels`, with `Σ_j ν_j³`, and with `N` for `ν = 1`;
* `hasDerivAt_adjoint`, `descent_form_identity`: for `u = -v' + F v` with `F' = V - κ² + F²` and
  `Ṽ = V - 2 (V - κ² + F²)`, on `[a, b]`:
  `∫ (u'² - V u²) = ∫ (v'' + Ṽ v)² + κ² ∫ (v'² - Ṽ v²) + [κ² F v² - 2 κ² v v' - F u²]`.
-/

open MeasureTheory Set

namespace LiebThirringSum

/-- Two Cauchy-Schwarz steps: from `x_i² ≤ α_i ζ_i` and `ζ_i² ≤ x_i ω_i` with nonnegative terms,
`(Σ x)³ ≤ (Σ α)² Σ ω`. -/
theorem cube_le_of_two_cauchy {ι : Type*} (s : Finset ι) {x α ζ ω : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hα : ∀ i ∈ s, 0 ≤ α i) (hζ : ∀ i ∈ s, 0 ≤ ζ i)
    (hω : ∀ i ∈ s, 0 ≤ ω i) (h1 : ∀ i ∈ s, x i ^ 2 ≤ α i * ζ i)
    (h2 : ∀ i ∈ s, ζ i ^ 2 ≤ x i * ω i) :
    (∑ i ∈ s, x i) ^ 3 ≤ (∑ i ∈ s, α i) ^ 2 * ∑ i ∈ s, ω i := by
  have c1 : (∑ i ∈ s, x i) ^ 2 ≤ (∑ i ∈ s, α i) * ∑ i ∈ s, ζ i :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hα hζ h1
  have c2 : (∑ i ∈ s, ζ i) ^ 2 ≤ (∑ i ∈ s, x i) * ∑ i ∈ s, ω i :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hx hω h2
  have hX : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hx
  have hA : 0 ≤ ∑ i ∈ s, α i := Finset.sum_nonneg hα
  have hW : 0 ≤ ∑ i ∈ s, ω i := Finset.sum_nonneg hω
  rcases hX.eq_or_lt with h0 | hpos
  · rw [← h0]
    have : (0 : ℝ) ≤ (∑ i ∈ s, α i) ^ 2 * ∑ i ∈ s, ω i := by positivity
    simpa using this
  · have h4 : (∑ i ∈ s, x i) * (∑ i ∈ s, x i) ^ 3 ≤
        (∑ i ∈ s, x i) * ((∑ i ∈ s, α i) ^ 2 * ∑ i ∈ s, ω i) := by
      calc (∑ i ∈ s, x i) * (∑ i ∈ s, x i) ^ 3 = ((∑ i ∈ s, x i) ^ 2) ^ 2 := by ring
        _ ≤ ((∑ i ∈ s, α i) * ∑ i ∈ s, ζ i) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) c1 2
        _ = (∑ i ∈ s, α i) ^ 2 * (∑ i ∈ s, ζ i) ^ 2 := by ring
        _ ≤ (∑ i ∈ s, α i) ^ 2 * ((∑ i ∈ s, x i) * ∑ i ∈ s, ω i) :=
          mul_le_mul_of_nonneg_left c2 (sq_nonneg _)
        _ = (∑ i ∈ s, x i) * ((∑ i ∈ s, α i) ^ 2 * ∑ i ∈ s, ω i) := by ring
    exact le_of_mul_le_mul_left h4 hpos

/-- The finite Hölder inequality with the exponents `3/2` and `3`:
`(Σ a² w)³ ≤ (Σ a³)² Σ w³` for `a, w ≥ 0`. -/
theorem sum_sq_mul_cube_le {ι : Type*} (s : Finset ι) {a w : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, a i ^ 2 * w i) ^ 3 ≤ (∑ i ∈ s, a i ^ 3) ^ 2 * ∑ i ∈ s, w i ^ 3 := by
  refine cube_le_of_two_cauchy s (x := fun i => a i ^ 2 * w i) (α := fun i => a i ^ 3)
    (ζ := fun i => a i * w i ^ 2) (ω := fun i => w i ^ 3) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have := ha i hi
    have := hw i hi
    positivity
  · intro i hi
    have := ha i hi
    positivity
  · intro i hi
    have := ha i hi
    have := hw i hi
    positivity
  · intro i hi
    have := hw i hi
    positivity
  · intro i _
    exact le_of_eq (by ring)
  · intro i _
    exact le_of_eq (by ring)

/-- The Jensen step of the trace Hölder inequality: `(Σ p ν)³ ≤ (Σ p)² Σ p ν³` for `p, ν ≥ 0`. -/
theorem sum_mul_cube_le {ι : Type*} (s : Finset ι) {p ν : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hν : ∀ i ∈ s, 0 ≤ ν i) :
    (∑ i ∈ s, p i * ν i) ^ 3 ≤ (∑ i ∈ s, p i) ^ 2 * ∑ i ∈ s, p i * ν i ^ 3 := by
  refine cube_le_of_two_cauchy s (x := fun i => p i * ν i) (α := p)
    (ζ := fun i => p i * ν i ^ 2) (ω := fun i => p i * ν i ^ 3) ?_ hp ?_ ?_ ?_ ?_
  · intro i hi
    have := hp i hi
    have := hν i hi
    positivity
  · intro i hi
    have := hp i hi
    have := hν i hi
    positivity
  · intro i hi
    have := hp i hi
    have := hν i hi
    positivity
  · intro i _
    exact le_of_eq (by ring)
  · intro i _
    exact le_of_eq (by ring)

/-- The trace step in coordinates. If `q_j ≤ Σ_k a_k² c_jk²` for every `j`, `Σ_j c_jk² ≤ 1` for
every `k` and `Σ_k c_jk² ≤ 1` for every `j`, then `(max (Σ_j ν_j q_j) 0)³ ≤ (Σ_k a_k³)² Σ_j ν_j³`
for `a, ν ≥ 0`. -/
theorem trace_cube_le_of_coordinates {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    {q ν : ι → ℝ} {a : κ → ℝ} {c : ι → κ → ℝ} (ha : ∀ k ∈ t, 0 ≤ a k)
    (hν : ∀ j ∈ s, 0 ≤ ν j) (hcol : ∀ k ∈ t, ∑ j ∈ s, c j k ^ 2 ≤ 1)
    (hrow : ∀ j ∈ s, ∑ k ∈ t, c j k ^ 2 ≤ 1)
    (hq : ∀ j ∈ s, q j ≤ ∑ k ∈ t, a k ^ 2 * c j k ^ 2) :
    (max (∑ j ∈ s, ν j * q j) 0) ^ 3 ≤ (∑ k ∈ t, a k ^ 3) ^ 2 * ∑ j ∈ s, ν j ^ 3 := by
  have hW0 : ∀ k ∈ t, 0 ≤ ∑ j ∈ s, c j k ^ 2 * ν j := fun k _ =>
    Finset.sum_nonneg fun j hj => mul_nonneg (sq_nonneg _) (hν j hj)
  have hsum : ∑ j ∈ s, ν j * q j ≤ ∑ k ∈ t, a k ^ 2 * ∑ j ∈ s, c j k ^ 2 * ν j := by
    calc ∑ j ∈ s, ν j * q j ≤ ∑ j ∈ s, ν j * ∑ k ∈ t, a k ^ 2 * c j k ^ 2 :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hq j hj) (hν j hj)
      _ = ∑ j ∈ s, ∑ k ∈ t, a k ^ 2 * (c j k ^ 2 * ν j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k ∈ t, ∑ j ∈ s, a k ^ 2 * (c j k ^ 2 * ν j) := Finset.sum_comm
      _ = ∑ k ∈ t, a k ^ 2 * ∑ j ∈ s, c j k ^ 2 * ν j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
  have hpos : 0 ≤ ∑ k ∈ t, a k ^ 2 * ∑ j ∈ s, c j k ^ 2 * ν j :=
    Finset.sum_nonneg fun k hk => mul_nonneg (sq_nonneg _) (hW0 k hk)
  have hH : (∑ k ∈ t, a k ^ 2 * ∑ j ∈ s, c j k ^ 2 * ν j) ^ 3 ≤
      (∑ k ∈ t, a k ^ 3) ^ 2 * ∑ k ∈ t, (∑ j ∈ s, c j k ^ 2 * ν j) ^ 3 :=
    sum_sq_mul_cube_le t (a := a) (w := fun k => ∑ j ∈ s, c j k ^ 2 * ν j) ha hW0
  have hJ : ∀ k ∈ t, (∑ j ∈ s, c j k ^ 2 * ν j) ^ 3 ≤ ∑ j ∈ s, c j k ^ 2 * ν j ^ 3 := by
    intro k hk
    have h : (∑ j ∈ s, c j k ^ 2 * ν j) ^ 3 ≤
        (∑ j ∈ s, c j k ^ 2) ^ 2 * ∑ j ∈ s, c j k ^ 2 * ν j ^ 3 :=
      sum_mul_cube_le s (p := fun j => c j k ^ 2) (ν := ν) (fun j _ => sq_nonneg _) hν
    have h1 : 0 ≤ ∑ j ∈ s, c j k ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have h2 : (∑ j ∈ s, c j k ^ 2) ^ 2 ≤ 1 := by nlinarith [hcol k hk]
    have h3 : 0 ≤ ∑ j ∈ s, c j k ^ 2 * ν j ^ 3 :=
      Finset.sum_nonneg fun j hj => mul_nonneg (sq_nonneg _) (pow_nonneg (hν j hj) 3)
    calc (∑ j ∈ s, c j k ^ 2 * ν j) ^ 3
        ≤ (∑ j ∈ s, c j k ^ 2) ^ 2 * ∑ j ∈ s, c j k ^ 2 * ν j ^ 3 := h
      _ ≤ 1 * ∑ j ∈ s, c j k ^ 2 * ν j ^ 3 := mul_le_mul_of_nonneg_right h2 h3
      _ = ∑ j ∈ s, c j k ^ 2 * ν j ^ 3 := one_mul _
  have hM : ∑ k ∈ t, (∑ j ∈ s, c j k ^ 2 * ν j) ^ 3 ≤ ∑ j ∈ s, ν j ^ 3 := by
    calc ∑ k ∈ t, (∑ j ∈ s, c j k ^ 2 * ν j) ^ 3
        ≤ ∑ k ∈ t, ∑ j ∈ s, c j k ^ 2 * ν j ^ 3 := Finset.sum_le_sum hJ
      _ = ∑ j ∈ s, ∑ k ∈ t, c j k ^ 2 * ν j ^ 3 := Finset.sum_comm
      _ = ∑ j ∈ s, ν j ^ 3 * ∑ k ∈ t, c j k ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ j ∈ s, ν j ^ 3 * 1 :=
          Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hrow j hj) (pow_nonneg (hν j hj) 3)
      _ = ∑ j ∈ s, ν j ^ 3 := by simp only [mul_one]
  calc (max (∑ j ∈ s, ν j * q j) 0) ^ 3
      ≤ (∑ k ∈ t, a k ^ 2 * ∑ j ∈ s, c j k ^ 2 * ν j) ^ 3 :=
        pow_le_pow_left₀ (le_max_right _ _) (max_le hsum hpos) 3
    _ ≤ (∑ k ∈ t, a k ^ 3) ^ 2 * ∑ k ∈ t, (∑ j ∈ s, c j k ^ 2 * ν j) ^ 3 := hH
    _ ≤ (∑ k ∈ t, a k ^ 3) ^ 2 * ∑ j ∈ s, ν j ^ 3 := mul_le_mul_of_nonneg_left hM (sq_nonneg _)

/-- The trace step for orthonormal families of a real inner product space: if
`q (u_j) ≤ Σ_k a_k² ⟪ψ_k, u_j⟫²` for every `j`, then
`(max (Σ_j ν_j q(u_j)) 0)³ ≤ (Σ_k a_k³)² Σ_j ν_j³`. -/
theorem trace_cube_le_of_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι κ : Type*} (s : Finset ι) (t : Finset κ) {u : ι → E} {ψ : κ → E}
    (hu : Orthonormal ℝ u) (hψ : Orthonormal ℝ ψ) {q : E → ℝ} {ν : ι → ℝ} {a : κ → ℝ}
    (ha : ∀ k ∈ t, 0 ≤ a k) (hν : ∀ j ∈ s, 0 ≤ ν j)
    (hq : ∀ j ∈ s, q (u j) ≤ ∑ k ∈ t, a k ^ 2 * inner ℝ (ψ k) (u j) ^ 2) :
    (max (∑ j ∈ s, ν j * q (u j)) 0) ^ 3 ≤ (∑ k ∈ t, a k ^ 3) ^ 2 * ∑ j ∈ s, ν j ^ 3 := by
  refine trace_cube_le_of_coordinates s t (q := fun j => q (u j))
    (c := fun j k => inner ℝ (ψ k) (u j)) ha hν ?_ ?_ hq
  · intro k _
    have h := hu.sum_inner_products_le (s := s) (ψ k)
    rw [hψ.1 k, one_pow] at h
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  · intro j _
    have h := hψ.sum_inner_products_le (s := t) (u j)
    rw [hu.1 j, one_pow] at h
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.norm_eq_abs, sq_abs]

/-- The trace step on the levels of a continuous `V` vanishing on `|x| ≥ R`: if
`q_j ≤ Σ_(μ ∈ S) μ² c_jμ²` for every `j`, with Bessel's inequality in both indices, then
`(max (Σ_j ν_j q_j) 0)³ ≤ (3/16)² (∫ V²)² Σ_j ν_j³`. -/
theorem trace_cube_le_of_levels {V : ℝ → ℝ} {R : ℝ} (hV : Continuous V) (hR : 0 < R)
    (hsupp : ∀ x, R ≤ |x| → V x = 0) (S : Finset ℝ)
    (hS : ∀ μ ∈ S, ∃ ψ, IsBoundState V R μ ψ) {ι : Type*} (s : Finset ι) {q ν : ι → ℝ}
    {c : ι → ℝ → ℝ} (hν : ∀ j ∈ s, 0 ≤ ν j) (hcol : ∀ μ ∈ S, ∑ j ∈ s, c j μ ^ 2 ≤ 1)
    (hrow : ∀ j ∈ s, ∑ μ ∈ S, c j μ ^ 2 ≤ 1)
    (hq : ∀ j ∈ s, q j ≤ ∑ μ ∈ S, μ ^ 2 * c j μ ^ 2) :
    (max (∑ j ∈ s, ν j * q j) 0) ^ 3 ≤
      (3 / 16) ^ 2 * (∫ x, V x ^ 2) ^ 2 * ∑ j ∈ s, ν j ^ 3 := by
  have hpos : ∀ μ ∈ S, 0 ≤ μ := fun μ hμ => by
    obtain ⟨ψ, hψ⟩ := hS μ hμ
    exact hψ.1.le
  have h : (max (∑ j ∈ s, ν j * q j) 0) ^ 3 ≤ (∑ μ ∈ S, μ ^ 3) ^ 2 * ∑ j ∈ s, ν j ^ 3 :=
    trace_cube_le_of_coordinates s S (a := fun μ => μ) hpos hν hcol hrow hq
  have hc := sum_cube_le_of_levels hV hR hsupp S hS
  have h0 : 0 ≤ ∑ μ ∈ S, μ ^ 3 := Finset.sum_nonneg fun μ hμ => pow_nonneg (hpos μ hμ) 3
  have hM : 0 ≤ ∑ j ∈ s, ν j ^ 3 := Finset.sum_nonneg fun j hj => pow_nonneg (hν j hj) 3
  have h2 : (∑ μ ∈ S, μ ^ 3) ^ 2 ≤ (3 / 16 * ∫ x, V x ^ 2) ^ 2 := pow_le_pow_left₀ h0 hc 2
  calc (max (∑ j ∈ s, ν j * q j) 0) ^ 3 ≤ (∑ μ ∈ S, μ ^ 3) ^ 2 * ∑ j ∈ s, ν j ^ 3 := h
    _ ≤ (3 / 16 * ∫ x, V x ^ 2) ^ 2 * ∑ j ∈ s, ν j ^ 3 := mul_le_mul_of_nonneg_right h2 hM
    _ = (3 / 16) ^ 2 * (∫ x, V x ^ 2) ^ 2 * ∑ j ∈ s, ν j ^ 3 := by ring

/-- The trace step on the levels for an orthonormal family without occupations (`ν = 1`):
`(max (Σ_j q_j) 0)³ ≤ (3/16)² (∫ V²)² N` with `N` the number of members. -/
theorem trace_cube_le_of_levels_card {V : ℝ → ℝ} {R : ℝ} (hV : Continuous V) (hR : 0 < R)
    (hsupp : ∀ x, R ≤ |x| → V x = 0) (S : Finset ℝ)
    (hS : ∀ μ ∈ S, ∃ ψ, IsBoundState V R μ ψ) {ι : Type*} (s : Finset ι) {q : ι → ℝ}
    {c : ι → ℝ → ℝ} (hcol : ∀ μ ∈ S, ∑ j ∈ s, c j μ ^ 2 ≤ 1)
    (hrow : ∀ j ∈ s, ∑ μ ∈ S, c j μ ^ 2 ≤ 1)
    (hq : ∀ j ∈ s, q j ≤ ∑ μ ∈ S, μ ^ 2 * c j μ ^ 2) :
    (max (∑ j ∈ s, q j) 0) ^ 3 ≤ (3 / 16) ^ 2 * (∫ x, V x ^ 2) ^ 2 * s.card := by
  have h := trace_cube_le_of_levels hV hR hsupp S hS s (ν := fun _ => 1)
    (fun _ _ => zero_le_one) hcol hrow hq
  simpa using h

/-- The derivative of `A* v = -v' + F v` for `F' = V - κ² + F²`. -/
theorem hasDerivAt_adjoint {V F v dv d2v : ℝ → ℝ} {κ x : ℝ}
    (hF : HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x) (hv : HasDerivAt v (dv x) x)
    (hdv : HasDerivAt dv (d2v x) x) :
    HasDerivAt (fun y => -dv y + F y * v y)
      (-d2v x + (V x - κ ^ 2 + F x ^ 2) * v x + F x * dv x) x :=
  (hdv.neg.add (hF.mul hv)).congr_deriv (by ring)

/-- The descent identity of the commutation method on `[a, b]`: for `F' = V - κ² + F²`,
`Ṽ = V - 2 (V - κ² + F²)` and `u = -v' + F v`,
`∫ (u'² - V u²) = ∫ (v'' + Ṽ v)² + κ² ∫ (v'² - Ṽ v²) + [κ² F v² - 2 κ² v v' - F u²]_a^b`. -/
theorem descent_form_identity {V F v dv d2v : ℝ → ℝ} {κ a b : ℝ}
    (hV : ContinuousOn V (uIcc a b)) (hd2v : ContinuousOn d2v (uIcc a b))
    (hF : ∀ x ∈ uIcc a b, HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x)
    (hv : ∀ x ∈ uIcc a b, HasDerivAt v (dv x) x)
    (hdv : ∀ x ∈ uIcc a b, HasDerivAt dv (d2v x) x) :
    ∫ x in a..b, ((-d2v x + (V x - κ ^ 2 + F x ^ 2) * v x + F x * dv x) ^ 2 -
        V x * (-dv x + F x * v x) ^ 2) =
      (∫ x in a..b, (d2v x + (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) * v x) ^ 2) +
        κ ^ 2 * (∫ x in a..b, (dv x ^ 2 - (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) * v x ^ 2)) +
        ((κ ^ 2 * F b * v b ^ 2 - 2 * κ ^ 2 * v b * dv b - F b * (-dv b + F b * v b) ^ 2) -
          (κ ^ 2 * F a * v a ^ 2 - 2 * κ ^ 2 * v a * dv a -
            F a * (-dv a + F a * v a) ^ 2)) := by
  have hFc : ContinuousOn F (uIcc a b) := fun x hx =>
    (hF x hx).continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (uIcc a b) := fun x hx =>
    (hv x hx).continuousAt.continuousWithinAt
  have hdvc : ContinuousOn dv (uIcc a b) := fun x hx =>
    (hdv x hx).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt
      (fun y => κ ^ 2 * F y * v y ^ 2 - 2 * κ ^ 2 * v y * dv y - F y * (-dv y + F y * v y) ^ 2)
      (((-d2v x + (V x - κ ^ 2 + F x ^ 2) * v x + F x * dv x) ^ 2 -
            V x * (-dv x + F x * v x) ^ 2) -
          (d2v x + (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) * v x) ^ 2 -
          κ ^ 2 * (dv x ^ 2 - (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) * v x ^ 2)) x := by
    intro x hx
    have h1 := ((hF x hx).const_mul (κ ^ 2)).mul (hasDerivAt_square (hv x hx))
    have h2 := ((hv x hx).const_mul (2 * κ ^ 2)).mul (hdv x hx)
    have h3 := (hF x hx).mul
      (hasDerivAt_square (hasDerivAt_adjoint (hF x hx) (hv x hx) (hdv x hx)))
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have iL : IntervalIntegrable (fun x => (-d2v x + (V x - κ ^ 2 + F x ^ 2) * v x +
      F x * dv x) ^ 2 - V x * (-dv x + F x * v x) ^ 2) volume a b :=
    ((((hd2v.neg.add (((hV.sub continuousOn_const).add (hFc.pow 2)).mul hvc)).add
      (hFc.mul hdvc)).pow 2).sub (hV.mul ((hdvc.neg.add (hFc.mul hvc)).pow 2))).intervalIntegrable
  have iP : IntervalIntegrable
      (fun x => (d2v x + (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) * v x) ^ 2) volume a b :=
    ((hd2v.add ((hV.sub (continuousOn_const.mul
      ((hV.sub continuousOn_const).add (hFc.pow 2)))).mul hvc)).pow 2).intervalIntegrable
  have iQ : IntervalIntegrable
      (fun x => dv x ^ 2 - (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) * v x ^ 2) volume a b :=
    ((hdvc.pow 2).sub ((hV.sub (continuousOn_const.mul
      ((hV.sub continuousOn_const).add (hFc.pow 2)))).mul (hvc.pow 2))).intervalIntegrable
  have iQ' : IntervalIntegrable
      (fun x => κ ^ 2 * (dv x ^ 2 - (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) * v x ^ 2))
      volume a b := iQ.const_mul (κ ^ 2)
  have iD : IntervalIntegrable
      (fun x => ((-d2v x + (V x - κ ^ 2 + F x ^ 2) * v x + F x * dv x) ^ 2 -
            V x * (-dv x + F x * v x) ^ 2) -
          (d2v x + (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) * v x) ^ 2 -
          κ ^ 2 * (dv x ^ 2 - (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) * v x ^ 2)) volume a b :=
    (iL.sub iP).sub iQ'
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv iD
  have key : ∫ x in a..b, ((-d2v x + (V x - κ ^ 2 + F x ^ 2) * v x + F x * dv x) ^ 2 -
        V x * (-dv x + F x * v x) ^ 2) =
      ∫ x in a..b, ((d2v x + (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) * v x) ^ 2 +
        (κ ^ 2 * (dv x ^ 2 - (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) * v x ^ 2) +
          (((-d2v x + (V x - κ ^ 2 + F x ^ 2) * v x + F x * dv x) ^ 2 -
              V x * (-dv x + F x * v x) ^ 2) -
            (d2v x + (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) * v x) ^ 2 -
            κ ^ 2 * (dv x ^ 2 - (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) * v x ^ 2)))) :=
    intervalIntegral.integral_congr fun x _ => by ring
  rw [key, intervalIntegral.integral_add iP (iQ'.add iD), intervalIntegral.integral_add iQ' iD,
    intervalIntegral.integral_const_mul, hFTC]
  ring

end LiebThirringSum
