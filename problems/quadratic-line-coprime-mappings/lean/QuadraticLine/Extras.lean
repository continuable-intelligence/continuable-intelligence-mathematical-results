import QuadraticLine.Main

/-!
# The conditions on the line

A bound as in `Statement` exists if and only if the line is primitive and its determinant is not
zero. On the lines `α_k = δ k` the assertion fails for every length `n ≥ 2`, on lines which are not
primitive it fails for every length `n ≥ 1`. The nine imaginary quadratic rings of class number one
are covered by the main theorem.
-/

set_option autoImplicit false

namespace QuadraticLine

variable {a b : ℤ}

/-- The lines through the origin have determinant zero. -/
theorem lineDet_axis (δ : QuadraticAlgebra ℤ a b) : lineDet 0 δ = 0 := by
  simp [lineDet]

/-- On the lines `α_k = δ k` no bound exists: for every `n ≥ 2` some two contiguous intervals of
length `n` have no coprime mapping. -/
theorem axis_fails (δ : QuadraticAlgebra ℤ a b) (n : ℕ) (hn : 2 ≤ n) :
    ∃ k : ℤ, ¬ ∃ f : QuadraticAlgebra ℤ a b → QuadraticAlgebra ℤ a b,
      Set.BijOn f (segment 0 δ k n) (segment 0 δ (k + n) n) ∧
        ∀ α ∈ segment 0 δ k n, IsCoprime α (f α) := by
  refine ⟨((2 * n).factorial : ℤ), ?_⟩
  rintro ⟨f, hf, hc⟩
  set k : ℤ := ((2 * n).factorial : ℤ) with hk
  have hmem : pt 0 δ k ∈ segment 0 δ k n := ⟨k, ⟨le_refl k, by omega⟩, rfl⟩
  obtain ⟨m, ⟨hm1, hm2⟩, hm⟩ := hf.mapsTo hmem
  have hcop := hc _ hmem
  rw [← hm] at hcop
  obtain ⟨j, hj⟩ : ∃ j : ℕ, m = k + j := ⟨(m - k).toNat, by omega⟩
  have hj2 : 2 ≤ j := by omega
  have hjn : j ≤ 2 * n := by omega
  have hdvd : (j : ℤ) ∣ k := by
    rw [hk]
    exact_mod_cast Nat.dvd_factorial (by omega) hjn
  have hpt : ∀ r : ℤ, (j : ℤ) ∣ r → ((j : ℤ) : QuadraticAlgebra ℤ a b) ∣ pt 0 δ r := by
    intro r hr
    have : pt 0 δ r = δ * (r : QuadraticAlgebra ℤ a b) := by simp [pt]
    rw [this]
    exact Dvd.dvd.mul_left (Int.cast_dvd_cast _ _ hr) δ
  have hunit : IsUnit ((j : ℤ) : QuadraticAlgebra ℤ a b) :=
    hcop.isUnit_of_dvd' (hpt k hdvd) (hpt m (hj ▸ dvd_add hdvd (dvd_refl _)))
  have hnorm := QuadraticAlgebra.isUnit_iff_norm_isUnit.1 hunit
  rw [QuadraticAlgebra.norm_intCast, Int.isUnit_iff] at hnorm
  have hj2' : (2 : ℤ) ≤ j := by exact_mod_cast hj2
  rcases hnorm with h | h <;> push_cast at h <;> nlinarith

/-- The indexing lists all Gaussian integers of the line. -/
theorem line_points (α₀ δ γ : QuadraticAlgebra ℤ a b) (h : IsCoprime δ.re δ.im)
    (hp : (γ.re - α₀.re) * δ.im = (γ.im - α₀.im) * δ.re) : ∃ k : ℤ, γ = pt α₀ δ k := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u * (γ.re - α₀.re) + v * (γ.im - α₀.im), ?_⟩
  ext <;> simp [pt]
  · linear_combination (-(γ.re - α₀.re)) * huv + v * hp
  · linear_combination (-(γ.im - α₀.im)) * huv - u * hp

/-- A line with two coprime Gaussian integers is primitive. -/
theorem primitive_iff (α₀ δ : QuadraticAlgebra ℤ a b) :
    IsCoprime α₀ δ ↔ ∃ r s : ℤ, IsCoprime (pt α₀ δ r) (pt α₀ δ s) := by
  constructor
  · rintro ⟨u, v, h⟩
    refine ⟨0, 1, u - v, v, ?_⟩
    simp only [pt]
    push_cast
    linear_combination h
  · rintro ⟨r, s, u, v, h⟩
    refine ⟨u + v, u * r + v * s, ?_⟩
    simp only [pt] at h
    linear_combination h

/-- On a line which is not primitive there is no coprime mapping for any `n ≥ 1`. -/
theorem nonprimitive_fails (α₀ δ : QuadraticAlgebra ℤ a b) (h : ¬ IsCoprime α₀ δ) (n : ℕ)
    (hn : 1 ≤ n) (k : ℤ) : ¬ ∃ f : QuadraticAlgebra ℤ a b → QuadraticAlgebra ℤ a b,
      Set.BijOn f (segment α₀ δ k n) (segment α₀ δ (k + n) n) ∧
        ∀ α ∈ segment α₀ δ k n, IsCoprime α (f α) := by
  rintro ⟨f, hf, hc⟩
  have hm : pt α₀ δ k ∈ segment α₀ δ k n := ⟨k, ⟨le_refl _, by omega⟩, rfl⟩
  obtain ⟨s, _, hs⟩ := hf.mapsTo hm
  exact h ((primitive_iff α₀ δ).2 ⟨k, s, hs ▸ hc _ hm⟩)

/-- A primitive line of determinant zero is a line `δ k` with a unit `δ`. -/
theorem det_zero (α₀ δ : QuadraticAlgebra ℤ a b) (h : IsCoprime δ.re δ.im) (hp : IsCoprime α₀ δ)
    (h0 : lineDet α₀ δ = 0) : IsUnit δ ∧ ∃ t : ℤ, α₀ = pt 0 δ t := by
  obtain ⟨t, ht⟩ := line_points 0 δ α₀ h (by
    simp only [lineDet, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] at *
    linarith)
  refine ⟨?_, t, ht⟩
  have : δ ∣ α₀ := ⟨t, by rw [ht]; simp [pt]⟩
  exact hp.isUnit_of_dvd' this dvd_rfl

/-- Another base point gives the same intervals. -/
theorem segment_shift (α₀ δ : QuadraticAlgebra ℤ a b) (t k : ℤ) (n : ℕ) :
    segment (pt α₀ δ t) δ k n = segment α₀ δ (t + k) n := by
  ext x
  simp only [segment, Set.mem_image, Set.mem_Ico]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨t + m, by omega, by simp only [pt]; push_cast; ring⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m - t, by omega, by simp only [pt]; push_cast; ring⟩

/-- A bound exists if and only if the line is primitive and its determinant is not zero. -/
theorem bound_iff (hD : ¬ IsSquare (b ^ 2 + 4 * a)) (α₀ δ : QuadraticAlgebra ℤ a b)
    (h : IsCoprime δ.re δ.im) :
    (∃ B : ℕ, ∀ n : ℕ, B < n → ∀ k : ℤ,
      ∃ f : QuadraticAlgebra ℤ a b → QuadraticAlgebra ℤ a b,
      Set.BijOn f (segment α₀ δ k n) (segment α₀ δ (k + n) n) ∧
        ∀ α ∈ segment α₀ δ k n, IsCoprime α (f α)) ↔ IsCoprime α₀ δ ∧ lineDet α₀ δ ≠ 0 := by
  constructor
  · rintro ⟨B, hB⟩
    have hp : IsCoprime α₀ δ := by
      by_contra hp
      exact nonprimitive_fails α₀ δ hp (B + 1) (by omega) 0 (hB _ (by omega) 0)
    refine ⟨hp, fun h0 => ?_⟩
    obtain ⟨_, t, rfl⟩ := det_zero α₀ δ h hp h0
    obtain ⟨k, hk⟩ := axis_fails δ (B + 2) (by omega)
    apply hk
    have := hB (B + 2) (by omega) (k - t)
    rw [segment_shift, segment_shift] at this
    have e1 : t + (k - t) = k := by ring
    have e2 : t + (k - t + ((B + 2 : ℕ) : ℤ)) = k + ((B + 2 : ℕ) : ℤ) := by ring
    rw [e1, e2] at this
    exact this
  · rintro ⟨hp, hd⟩
    exact main a b hD α₀ δ h hp hd

/-- Negative integers are not squares. -/
theorem not_isSquare_of_neg {D : ℤ} (hD : D < 0) : ¬ IsSquare D := by
  rintro ⟨x, rfl⟩
  nlinarith [mul_self_nonneg x]

/-- The discriminants of the nine imaginary quadratic fields of class number one. -/
theorem nine_discriminants : ∀ D ∈ ([-3, -4, -7, -8, -11, -19, -43, -67, -163] : List ℤ),
    ¬ IsSquare D := by
  intro D hD
  refine not_isSquare_of_neg ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
  omega

/-- The rings of the nine fields of class number one. -/
theorem class_number_one
    (h9 : b ^ 2 + 4 * a ∈ ([-3, -4, -7, -8, -11, -19, -43, -67, -163] : List ℤ))
    (α₀ δ : QuadraticAlgebra ℤ a b) (h : IsCoprime δ.re δ.im) :
    (∃ B : ℕ, ∀ n : ℕ, B < n → ∀ k : ℤ,
      ∃ f : QuadraticAlgebra ℤ a b → QuadraticAlgebra ℤ a b,
        Set.BijOn f (segment α₀ δ k n) (segment α₀ δ (k + n) n) ∧
          ∀ α ∈ segment α₀ δ k n, IsCoprime α (f α)) ↔
      IsCoprime α₀ δ ∧ lineDet α₀ δ ≠ 0 :=
  bound_iff (nine_discriminants _ h9) α₀ δ h

end QuadraticLine
