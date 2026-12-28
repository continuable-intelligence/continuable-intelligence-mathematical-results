import ZarembaSeven.FibreLayers
import ZarembaSeven.LevelTwoMixing

set_option autoImplicit false

namespace ZarembaSeven

open Finset

/-! The first layer of the reduction `P¹(ℤ / 49) → P¹(ℤ / 7)` and the equality case of the walk.

A walk by injective maps whose count matrix at the step `L` has every two rows sharing at least
`r ^ L - κ` contracts the `ℓ²` norm of every function of sum zero: the square of the norm of the
`L`-th power is at most `2 κ r ^ L` times the square of the norm of the function, with no factor
depending on the number of points (`sum_walk_iterate_sq_le_count`). At level `2` the first returns
have `κ = 443` at the step `2` (`first_returns_two_count`), so the bound holds with
`θ = 886 / 1296` on the functions of sum zero on `P¹(ℤ / 49)` (`zeroSumGap_two_two`), on the
functions of sum zero on every fibre of the reduction to `P¹(ℤ / 7)` (`fibreGap_one`), and through
the lift on `P¹(ℤ / 7)` (`zeroSumGap_two_one`). The bound on the layers from `P¹(ℤ / 49)` upward
then gives the count of loop words with `7 ^ a ∣ den` at every level with one rate
(`cusp_count_of_layers`).

The defect of the walk is the sum of the squared differences of the values at the images of each
point (`walk_sq_defect`): the norm is kept exactly when the function takes one value at all images
of every point (`sum_walk_sq_eq_of_invariant`, `invariant_of_sum_walk_sq_eq`), so a nonzero function
of sum zero on the fibres with that property excludes every rate below `1` on that layer at the
step `1` (`not_fibreGap_of_invariant`), and when every two points have a common image every nonzero
function of sum zero loses norm (`sum_walk_sq_lt`), as on `P¹(F_7)` (`sum_walk_sq_lt_level_one`). -/

section Rows

theorem walk_iterate_eq_count {X : Type} [Fintype X] [DecidableEq X] (σs : List (X → X))
    (L : ℕ) (F : X → ℝ) (x : X) :
    (walk σs)^[L] F x = ∑ y, ((countMat σs ^ L) x y : ℝ) * F y := by
  rw [walk_iterate, list_sum_eq_cnt]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [cnt_walkImg]

theorem sum_walk_iterate {X : Type} [Fintype X] (σs : List (X → X))
    (hσ : ∀ σ ∈ σs, Function.Injective σ) (F : X → ℝ) (n : ℕ) :
    ∑ x, (walk σs)^[n] F x = (σs.length : ℝ) ^ n * ∑ x, F x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, walk_sum σs hσ, ih, pow_succ]
    ring

/-- The columns of the powers of the count matrix of injective maps sum to `r ^ L`. -/
theorem count_col_sum {X : Type} [Fintype X] [DecidableEq X] (σs : List (X → X))
    (hσ : ∀ σ ∈ σs, Function.Injective σ) (L : ℕ) (y : X) :
    ∑ x, ((countMat σs ^ L) x y : ℝ) = (σs.length : ℝ) ^ L := by
  have h := sum_walk_iterate σs hσ (fun z => if z = y then (1 : ℝ) else 0) L
  simp only [walk_iterate_eq_count, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  simpa using h

theorem sum_pair_sub_sq {X : Type} [Fintype X] (G : X → ℝ) :
    ∑ x, ∑ x', (G x - G x') ^ 2 =
      2 * (Fintype.card X : ℝ) * ∑ x, G x ^ 2 - 2 * (∑ x, G x) ^ 2 := by
  have e : ∀ x, ∑ x', (G x - G x') ^ 2 =
      (Fintype.card X : ℝ) * G x ^ 2 - 2 * G x * ∑ x', G x' + ∑ x', G x' ^ 2 := by
    intro x
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

/-- Two rows with `ℓ¹` distance at most `2 κ`: the square of the difference of the values of the
matrix on `F` is at most `2 κ` times the sum of `F ^ 2` against the two rows. -/
theorem sq_sub_le_of_rows {X : Type} [Fintype X] (A : X → X → ℝ) (hA : ∀ x y, 0 ≤ A x y)
    (κ : ℝ) (x x' : X) (hκ : ∑ y, |A x y - A x' y| ≤ 2 * κ) (F G : X → ℝ)
    (hG : ∀ x, G x = ∑ y, A x y * F y) :
    (G x - G x') ^ 2 ≤ 2 * κ * ∑ y, (A x y + A x' y) * F y ^ 2 := by
  have hd : G x - G x' = ∑ y, (A x y - A x' y) * F y := by
    rw [hG, hG, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hcs : (∑ y, (A x y - A x' y) * F y) ^ 2 ≤
      (∑ y, |A x y - A x' y|) * ∑ y, |A x y - A x' y| * F y ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => abs_nonneg _)
      (fun y _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) fun y _ => ?_
    have e : ((A x y - A x' y) * F y) ^ 2 =
        |A x y - A x' y| * (|A x y - A x' y| * F y ^ 2) := by
      rw [mul_pow, ← sq_abs (A x y - A x' y)]
      ring
    exact e.le
  have hle : ∑ y, |A x y - A x' y| * F y ^ 2 ≤ ∑ y, (A x y + A x' y) * F y ^ 2 := by
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h1 := hA x y
    have h2 := hA x' y
    rw [abs_le]
    constructor <;> linarith
  have hnn : 0 ≤ ∑ y, |A x y - A x' y| * F y ^ 2 :=
    Finset.sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hκ0 : 0 ≤ 2 * κ := le_trans (Finset.sum_nonneg fun y _ => abs_nonneg _) hκ
  rw [hd]
  calc (∑ y, (A x y - A x' y) * F y) ^ 2
      ≤ (∑ y, |A x y - A x' y|) * ∑ y, |A x y - A x' y| * F y ^ 2 := hcs
    _ ≤ 2 * κ * ∑ y, |A x y - A x' y| * F y ^ 2 := mul_le_mul_of_nonneg_right hκ hnn
    _ ≤ 2 * κ * ∑ y, (A x y + A x' y) * F y ^ 2 := mul_le_mul_of_nonneg_left hle hκ0

/-- A nonnegative matrix with all columns summing to `R` and every two rows at `ℓ¹` distance at
most `2 κ`: when its values on `F` sum to zero, the square of their norm is at most `2 κ R` times
the square of the norm of `F`. -/
theorem sum_sq_le_of_rows {X : Type} [Fintype X] [Nonempty X] (A : X → X → ℝ)
    (hA : ∀ x y, 0 ≤ A x y) (R κ : ℝ) (hcol : ∀ y, ∑ x, A x y = R)
    (hκ : ∀ x x', ∑ y, |A x y - A x' y| ≤ 2 * κ) (F G : X → ℝ)
    (hG : ∀ x, G x = ∑ y, A x y * F y) (hG0 : ∑ x, G x = 0) :
    ∑ x, G x ^ 2 ≤ 2 * κ * R * ∑ y, F y ^ 2 := by
  have hW : ∑ x, ∑ y, A x y * F y ^ 2 = R * ∑ y, F y ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, hcol]
  have hT : ∀ x, ∑ x', ∑ y, (A x y + A x' y) * F y ^ 2 =
      (Fintype.card X : ℝ) * ∑ y, A x y * F y ^ 2 + R * ∑ y, F y ^ 2 := by
    intro x
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hW]
  have hle : ∑ x, ∑ x', (G x - G x') ^ 2 ≤
      ∑ x, ∑ x', 2 * κ * ∑ y, (A x y + A x' y) * F y ^ 2 :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ =>
      sq_sub_le_of_rows A hA κ x x' (hκ x x') F G hG
  have hR : ∑ x, ∑ x', 2 * κ * ∑ y, (A x y + A x' y) * F y ^ 2 =
      2 * κ * (2 * (Fintype.card X : ℝ) * (R * ∑ y, F y ^ 2)) := by
    simp only [← Finset.mul_sum, hT, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hW]
    ring
  rw [sum_pair_sub_sq, hR, hG0] at hle
  have hN : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have h1 : 2 * (Fintype.card X : ℝ) * ∑ x, G x ^ 2 ≤
      2 * (Fintype.card X : ℝ) * (2 * κ * R * ∑ y, F y ^ 2) := by
    linarith
  exact le_of_mul_le_mul_left h1 (by positivity)

/-- The `ℓ¹ → ℓ²` form of the coefficient of a walk by injective maps: when every two rows of the
`L`-th power of the count matrix share at least `r ^ L - κ`, the `L`-th power of the walk
multiplies the square of the `ℓ²` norm of every function of sum zero by at most `2 κ r ^ L`. -/
theorem sum_walk_iterate_sq_le_count {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (σs : List (X → X)) (hσ : ∀ σ ∈ σs, Function.Injective σ) (L : ℕ) (κ : ℝ)
    (hκ : ∀ x x', ((σs.length ^ L : ℕ) : ℝ) -
      ∑ y, ((min (cnt (walkImg σs L x) y) (cnt (walkImg σs L x') y) : ℕ) : ℝ) ≤ κ)
    (F : X → ℝ) (hF : ∑ x, F x = 0) :
    ∑ x, (walk σs)^[L] F x ^ 2 ≤ 2 * κ * (σs.length : ℝ) ^ L * ∑ x, F x ^ 2 := by
  refine sum_sq_le_of_rows (fun x y => ((countMat σs ^ L) x y : ℝ))
    (fun x y => Nat.cast_nonneg _) _ κ (count_col_sum σs hσ L) (fun x x' => ?_) F
    ((walk σs)^[L] F) (walk_iterate_eq_count σs L F) (walk_iterate_sum_zero σs hσ F hF L)
  have h := count_gap_eq_half_dist σs L x x'
  have h2 := hκ x x'
  change ∑ y, |((countMat σs ^ L) x y : ℝ) - ((countMat σs ^ L) x' y : ℝ)| ≤ 2 * κ
  linarith

end Rows

section LayerOne

theorem zeroSumGap_mono {Λ : List (List ℕ)} {L : ℕ} {θ θ' : ℝ} {a : ℕ}
    (h : ZeroSumGap Λ L θ a) (hθ : θ ≤ θ') : ZeroSumGap Λ L θ' a := fun F hF =>
  (h F hF).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ (sq_nonneg _))
    (Finset.sum_nonneg fun x _ => sq_nonneg (F x)))

theorem fibreGap_mono {Λ : List (List ℕ)} {L : ℕ} {θ θ' : ℝ} {a : ℕ}
    (h : FibreGap Λ L θ a) (hθ : θ ≤ θ') : FibreGap Λ L θ' a := fun F hF =>
  (h F hF).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ (sq_nonneg _))
    (Finset.sum_nonneg fun x _ => sq_nonneg (F x)))

/-- On `P¹(ℤ / 49)` the step `2` of the first returns has the rate `886 / 1296` on the functions of
sum zero. -/
theorem zeroSumGap_two_two : ZeroSumGap firstReturnsSix 2 (886 / 1296) 2 := by
  intro F hF
  have hκ : ∀ x x', (((loopMapsP 2 firstReturnsSix).length ^ 2 : ℕ) : ℝ) - ∑ y, ((min
      (cnt (walkImg (loopMapsP 2 firstReturnsSix) 2 x) y)
      (cnt (walkImg (loopMapsP 2 firstReturnsSix) 2 x') y) : ℕ) : ℝ) ≤ 443 := by
    intro x x'
    have h := count_certificate (loopMapsP 2 firstReturnsSix) 2 853 first_returns_two_count x x'
    rw [loopMapsP_two_length] at h ⊢
    norm_num at h ⊢
    linarith
  have h := sum_walk_iterate_sq_le_count (loopMapsP 2 firstReturnsSix)
    (loopMapsP_injective 2 (by norm_num) firstReturnsSix) 2 443 hκ F hF
  have e : (886 / 1296 : ℝ) * (((36 : ℕ) : ℝ) ^ 2) ^ 2 = 2 * 443 * ((36 : ℕ) : ℝ) ^ 2 := by
    norm_num
  rw [loopMapsP_two_length] at h
  rw [firstReturnsSix_length, e]
  exact h

/-- The layer from `P¹(ℤ / 7)` to `P¹(ℤ / 49)`: the rate `886 / 1296` at the step `2` on the
functions of sum zero on every fibre. -/
theorem fibreGap_one : FibreGap firstReturnsSix 2 (886 / 1296) 1 := by
  intro F hF
  have h0 : ∑ x, F x = 0 := by
    rw [← sum_fibreSum (redP 1) F]
    exact Finset.sum_eq_zero fun y _ => hF y
  exact zeroSumGap_two_two F h0

/-- On `P¹(ℤ / 7)` the step `2` of the first returns has the rate `886 / 1296` on the functions of
sum zero, through the lift to `P¹(ℤ / 49)`. -/
theorem zeroSumGap_two_one : ZeroSumGap firstReturnsSix 2 (886 / 1296) 1 := by
  intro F hF
  have hF' : ∑ x : PLine (1 + 1), F (redP 1 x) = 0 := by
    rw [sum_redP 1 le_rfl F, hF, mul_zero]
  have key : ∀ x : PLine (1 + 1),
      (walk (loopMapsP (1 + 1) firstReturnsSix))^[2] (fun x => F (redP 1 x)) x =
        (walk (loopMapsP 1 firstReturnsSix))^[2] F (redP 1 x) := fun x =>
    congrFun (walk_iterate_comp (redP 1) firstReturnsSix (fun l => mobP (1 + 1) (mat l))
      (fun l => mobP 1 (mat l)) (fun l x => redP_mobP_mat 1 le_rfl l x) 2 F) x
  have h : ∑ x : PLine (1 + 1),
      (walk (loopMapsP (1 + 1) firstReturnsSix))^[2] (fun x => F (redP 1 x)) x ^ 2 ≤
        886 / 1296 * ((firstReturnsSix.length : ℝ) ^ 2) ^ 2 *
          ∑ x : PLine (1 + 1), F (redP 1 x) ^ 2 :=
    zeroSumGap_two_two (fun x => F (redP 1 x)) hF'
  simp only [key] at h
  rw [sum_redP 1 le_rfl (fun y => (walk (loopMapsP 1 firstReturnsSix))^[2] F y ^ 2),
    sum_redP 1 le_rfl (fun y => F y ^ 2)] at h
  linarith

/-- The uniform count from the layers above `P¹(ℤ / 49)`: a rate `θ ≥ 886 / 1296` at the step `2`
on the functions of sum zero on the fibres of every layer from level `2` upward gives, at every
level `a ≥ 1`, at least `36 ^ n / (8 · 7 ^ (a - 1)) - 36 ^ n √(θ ^ (n / 2))` loop words of length
`n` in the first returns with `7 ^ a ∣ den`. -/
theorem cusp_count_of_layers (θ : ℝ) (hθ : 886 / 1296 ≤ θ)
    (hnew : ∀ a, 2 ≤ a → FibreGap firstReturnsSix 2 θ a) (a : ℕ) (ha : 1 ≤ a) (n : ℕ) :
    (36 : ℝ) ^ n / (8 * 7 ^ (a - 1)) - 36 ^ n * Real.sqrt (θ ^ (n / 2)) ≤
      (((loopWords firstReturnsSix n).filter fun w => decide (7 ^ a ∣ den w)).length : ℝ) := by
  have hθ0 : 0 ≤ θ := le_trans (by norm_num) hθ
  have hall : ∀ a, 1 ≤ a → FibreGap firstReturnsSix 2 θ a := by
    intro a ha
    rcases Nat.lt_or_ge a 2 with h | h
    · obtain rfl : a = 1 := by omega
      exact fibreGap_mono fibreGap_one hθ
    · exact hnew a h
  have h := cusp_count_of_gap firstReturnsSix 2 θ a ha hθ0
    (zeroSumGap_of_fibreGap firstReturnsSix 2 θ (zeroSumGap_mono zeroSumGap_two_one hθ) hall a ha)
    n
  rw [firstReturnsSix_length, Nat.cast_ofNat] at h
  exact h

end LayerOne

section Defect

/-- The defect of the walk: `r ^ 2 |F| ^ 2 - |walk F| ^ 2` is half the sum over the points and the
ordered pairs of maps of the squared differences of the values of `F` at the two images. -/
theorem walk_sq_defect {X : Type} [Fintype X] (σs : List (X → X))
    (hσ : ∀ σ ∈ σs, Function.Injective σ) (F : X → ℝ) :
    ∑ x, (σs.map fun σ => (σs.map fun τ => (F (σ x) - F (τ x)) ^ 2).sum).sum =
      2 * ((σs.length : ℝ) ^ 2 * ∑ x, F x ^ 2 - ∑ x, walk σs F x ^ 2) := by
  have e : ∀ x, (σs.map fun σ => (σs.map fun τ => (F (σ x) - F (τ x)) ^ 2).sum).sum =
      2 * (σs.length : ℝ) * walk σs (fun y => F y ^ 2) x - 2 * walk σs F x ^ 2 := by
    intro x
    have h := list_pair_sq (σs.map fun σ => F (σ x))
    simp only [List.map_map, Function.comp_def, List.length_map] at h
    simp only [walk]
    linarith [h]
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, walk_sum σs hσ]
  ring

/-- A function with one value at all images of every point keeps its norm under the walk. -/
theorem sum_walk_sq_eq_of_invariant {X : Type} [Fintype X] (σs : List (X → X))
    (hσ : ∀ σ ∈ σs, Function.Injective σ) (F : X → ℝ)
    (hinv : ∀ x, ∀ σ ∈ σs, ∀ τ ∈ σs, F (σ x) = F (τ x)) :
    ∑ x, walk σs F x ^ 2 = (σs.length : ℝ) ^ 2 * ∑ x, F x ^ 2 := by
  have hD := walk_sq_defect σs hσ F
  have h0 : ∑ x, (σs.map fun σ => (σs.map fun τ => (F (σ x) - F (τ x)) ^ 2).sum).sum = 0 := by
    refine Finset.sum_eq_zero fun x _ => List.sum_eq_zero fun b hb => ?_
    obtain ⟨σ, hσm, rfl⟩ := List.mem_map.mp hb
    refine List.sum_eq_zero fun c hc => ?_
    obtain ⟨τ, hτm, rfl⟩ := List.mem_map.mp hc
    rw [hinv x σ hσm τ hτm, sub_self]
    ring
  rw [h0] at hD
  linarith

/-- Equality of norms forces one value at all images of every point. -/
theorem invariant_of_sum_walk_sq_eq {X : Type} [Fintype X] (σs : List (X → X))
    (hσ : ∀ σ ∈ σs, Function.Injective σ) (F : X → ℝ)
    (heq : ∑ x, walk σs F x ^ 2 = (σs.length : ℝ) ^ 2 * ∑ x, F x ^ 2) :
    ∀ x, ∀ σ ∈ σs, ∀ τ ∈ σs, F (σ x) = F (τ x) := by
  have hD := walk_sq_defect σs hσ F
  rw [heq, sub_self, mul_zero] at hD
  intro x σ hσm τ hτm
  have hin : ∀ σ' ∈ σs, 0 ≤ (σs.map fun τ => (F (σ' x) - F (τ x)) ^ 2).sum := fun σ' _ =>
    List.sum_nonneg fun b hb => by
      obtain ⟨τ', -, rfl⟩ := List.mem_map.mp hb
      exact sq_nonneg _
  have hout : ∀ z, 0 ≤ (σs.map fun σ => (σs.map fun τ => (F (σ z) - F (τ z)) ^ 2).sum).sum :=
    fun z => List.sum_nonneg fun b hb => by
      obtain ⟨σ', -, rfl⟩ := List.mem_map.mp hb
      exact List.sum_nonneg fun c hc => by
        obtain ⟨τ', -, rfl⟩ := List.mem_map.mp hc
        exact sq_nonneg _
  have h1 : (F (σ x) - F (τ x)) ^ 2 ≤ (σs.map fun τ => (F (σ x) - F (τ x)) ^ 2).sum :=
    List.single_le_sum (fun b hb => by
      obtain ⟨τ', -, rfl⟩ := List.mem_map.mp hb
      exact sq_nonneg _) _ (List.mem_map_of_mem (f := fun τ => (F (σ x) - F (τ x)) ^ 2) hτm)
  have h2 : (σs.map fun τ => (F (σ x) - F (τ x)) ^ 2).sum ≤
      (σs.map fun σ => (σs.map fun τ => (F (σ x) - F (τ x)) ^ 2).sum).sum :=
    List.single_le_sum (fun b hb => by
      obtain ⟨σ', hσ', rfl⟩ := List.mem_map.mp hb
      exact hin σ' hσ') _
      (List.mem_map_of_mem (f := fun σ => (σs.map fun τ => (F (σ x) - F (τ x)) ^ 2).sum) hσm)
  have h3 : (σs.map fun σ => (σs.map fun τ => (F (σ x) - F (τ x)) ^ 2).sum).sum ≤
      ∑ z, (σs.map fun σ => (σs.map fun τ => (F (σ z) - F (τ z)) ^ 2).sum).sum :=
    Finset.single_le_sum (fun z _ => hout z) (Finset.mem_univ x)
  have h4 : (F (σ x) - F (τ x)) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4)

/-- Every two points with a common image and a nonzero function of sum zero: the walk loses
norm. -/
theorem sum_walk_sq_lt {X : Type} [Fintype X] (σs : List (X → X))
    (hσ : ∀ σ ∈ σs, Function.Injective σ) (hcom : ∀ x x', ∃ σ ∈ σs, ∃ τ ∈ σs, σ x = τ x')
    (F : X → ℝ) (hF : ∑ x, F x = 0) (hne : ∃ x, F x ≠ 0) :
    ∑ x, walk σs F x ^ 2 < (σs.length : ℝ) ^ 2 * ∑ x, F x ^ 2 := by
  refine lt_of_le_of_ne (sum_walk_sq_le σs hσ F) fun heq => ?_
  have hinv := invariant_of_sum_walk_sq_eq σs hσ F heq
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨σ₀, hσ₀, -, -, -⟩ := hcom x0 x0
  have hbij := Finite.injective_iff_bijective.mp (hσ σ₀ hσ₀)
  have hconst : ∀ y y', F y = F y' := by
    intro y y'
    obtain ⟨u, rfl⟩ := hbij.2 y
    obtain ⟨u', rfl⟩ := hbij.2 y'
    obtain ⟨σ, hσm, τ, hτm, he⟩ := hcom u u'
    rw [hinv u σ₀ hσ₀ σ hσm, he, hinv u' τ hτm σ₀ hσ₀]
  have hs : ∑ x, F x = (Fintype.card X : ℝ) * F x0 := by
    rw [Finset.sum_congr rfl fun x _ => hconst x x0, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hc : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨x0⟩
  rw [hF] at hs
  exact hx0 ((mul_eq_zero.mp hs.symm).resolve_left hc.ne')

/-- A common part `m > 0` of every two rows of the count matrix gives a common image of every two
points. -/
theorem common_image_of_count {X : Type} [Fintype X] [DecidableEq X] (σs : List (X → X))
    (m : ℕ) (hm0 : 0 < m) (hm : ∀ x x', m ≤ ∑ y, min (countMat σs x y) (countMat σs x' y))
    (x x' : X) : ∃ σ ∈ σs, ∃ τ ∈ σs, σ x = τ x' := by
  obtain ⟨y, -, hy⟩ : ∃ y ∈ univ, 0 < min (countMat σs x y) (countMat σs x' y) := by
    by_contra h
    push Not at h
    have h0 : ∑ y, min (countMat σs x y) (countMat σs x' y) = 0 :=
      Finset.sum_eq_zero fun y hy => Nat.le_zero.mp (h y hy)
    have := hm x x'
    omega
  have key : ∀ z, 0 < countMat σs z y → ∃ σ ∈ σs, σ z = y := by
    intro z hz
    unfold countMat cnt at hz
    obtain ⟨b, hb⟩ := List.exists_mem_of_length_pos hz
    rw [List.mem_filter, List.mem_map] at hb
    obtain ⟨⟨σ, hσ, rfl⟩, he⟩ := hb
    exact ⟨σ, hσ, of_decide_eq_true he⟩
  obtain ⟨σ, hσ, e1⟩ := key x (lt_of_lt_of_le hy (min_le_left _ _))
  obtain ⟨τ, hτ, e2⟩ := key x' (lt_of_lt_of_le hy (min_le_right _ _))
  exact ⟨σ, hσ, τ, hτ, e1.trans e2.symm⟩

/-- On `P¹(F_7)` every nonzero function of sum zero loses norm under one step of the first
returns. -/
theorem sum_walk_sq_lt_level_one (F : Option (ZMod 7) → ℝ) (hF : ∑ x, F x = 0)
    (hne : ∃ x, F x ≠ 0) :
    ∑ x, walk (loopMaps firstReturnsSix) F x ^ 2 < (36 : ℝ) ^ 2 * ∑ x, F x ^ 2 := by
  have h := sum_walk_sq_lt (loopMaps firstReturnsSix) (loopMaps_injective firstReturnsSix)
    (common_image_of_count (loopMaps firstReturnsSix) 18 (by norm_num) firstReturnsSix_count_one)
    F hF hne
  simp only [loopMaps, List.length_map, firstReturnsSix_length, Nat.cast_ofNat] at h
  exact h

/-- A nonzero function of sum zero on the fibres with one value at all images of every point
excludes every rate below `1` on that layer at the step `1`. -/
theorem not_fibreGap_of_invariant (Λ : List (List ℕ)) (hΛ : Λ ≠ []) (θ : ℝ) (hθ : θ < 1)
    (a : ℕ) (ha : 1 ≤ a) (F : PLine (a + 1) → ℝ) (hF : FibreZero (redP a) F)
    (hne : ∃ x, F x ≠ 0)
    (hinv : ∀ x, ∀ σ ∈ loopMapsP (a + 1) Λ, ∀ τ ∈ loopMapsP (a + 1) Λ, F (σ x) = F (τ x)) :
    ¬ FibreGap Λ 1 θ a := by
  intro hg
  have h := hg F hF
  have he := sum_walk_sq_eq_of_invariant (loopMapsP (a + 1) Λ)
    (loopMapsP_injective (a + 1) (by omega) Λ) F hinv
  have hlen : ((loopMapsP (a + 1) Λ).length : ℝ) = (Λ.length : ℝ) := by
    simp only [loopMapsP, List.length_map]
  rw [hlen] at he
  simp only [Function.iterate_one, pow_one] at h
  rw [he] at h
  have hr : (0 : ℝ) < (Λ.length : ℝ) ^ 2 := by
    have : 0 < Λ.length := List.length_pos_iff.mpr hΛ
    positivity
  obtain ⟨x0, hx0⟩ := hne
  have hS : 0 < ∑ x, F x ^ 2 :=
    lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun x _ => sq_nonneg (F x))
      (Finset.mem_univ x0))
  nlinarith [mul_pos (sub_pos.mpr hθ) (mul_pos hr hS)]

end Defect

end ZarembaSeven
