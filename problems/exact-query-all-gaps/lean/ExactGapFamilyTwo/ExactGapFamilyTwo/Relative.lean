import ExactGapFamilyTwo.Virtual

/-!
# The relative model of signs

Every base `E_k(m)`, `ES_k(m)` and `G(d)` of `Virtual.lean` reads the signs of `{p, q} ∪ C`
against the sign of a reference variable `r`. In the relative model
`relSign χ r x i = χ x i · χ x r` the reference has the constant sign `1`, so a query of `r` is
an idle step, and a kernel of the relative model is a function of the relative signs only.
`Solv.of_rel` carries an algorithm of the relative model back to the model `χ`: the kernel picks
up the factor `(χ x r · χ y r) ^ T`, a congruence by a sign.

This is the model of the exact points of the fixed bases `H(3)`, `H(4)` (or `HS(4)`) and `G(5)`.

Main results: `IsSign.rel`, `relSign_self`, `Solv.of_rel`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

variable {X ι : Type}

/-- The signs relative to a reference variable `r`. -/
def relSign (χ : X → ι → ℝ) (r : ι) : X → ι → ℝ := fun x i => χ x i * χ x r

theorem IsSign.rel {χ : X → ι → ℝ} (hχ : IsSign χ) (r : ι) : IsSign (relSign χ r) := by
  intro x i
  rcases hχ x i with h | h <;> rcases hχ x r with h' | h' <;>
    simp only [relSign, h, h'] <;> norm_num

theorem relSign_self {χ : X → ι → ℝ} (hχ : IsSign χ) (r : ι) (x : X) : relSign χ r x r = 1 :=
  hχ.sq x r

/-- **The relative model.** An algorithm with `T` queries in the relative model gives one in the
model `χ` for the kernel multiplied by `(χ x r · χ y r) ^ T`: a query of the index `0` of the
relative model becomes a query of `r`. -/
theorem Solv.of_rel [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    (r : ι) : ∀ {T : ℕ} {K : X → X → ℝ}, Solv (relSign χ r) f T K →
      Solv χ f T fun x y => (χ x r * χ y r) ^ T * K x y
  | 0, K, ⟨hK, hc⟩ => ⟨by simpa using hK, fun x y h => by simp [hc x y h]⟩
  | T + 1, K, ⟨M, hM, hK, hT⟩ => by
    classical
    have hρ : ∀ x y : X, (χ x r * χ y r) * (χ x r * χ y r) = 1 := fun x y => by
      have h1 := hχ.sq x r
      have h2 := hχ.sq y r
      calc (χ x r * χ y r) * (χ x r * χ y r) = (χ x r * χ x r) * (χ y r * χ y r) := by ring
        _ = 1 := by rw [h1, h2, one_mul]
    let N : Option ι → X → X → ℝ := fun i x y => match i with
      | none => 0
      | some j => (χ x r * χ y r) ^ (T + 1) *
          (M (some j) x y + if j = r then M none x y else 0)
    refine ⟨N, fun i => ?_, fun x y => ?_, ?_⟩
    · cases i with
      | none => exact isGram_zero
      | some j =>
        have hg : IsGram fun x y => M (some j) x y + if j = r then M none x y else 0 := by
          by_cases hj : j = r
          · simpa [hj] using (hM (some j)).add (hM none)
          · simpa [hj] using hM (some j)
        have h := hg.congr fun x => χ x r ^ (T + 1)
        rw [show (fun x y => χ x r ^ (T + 1) * χ y r ^ (T + 1) *
            (M (some j) x y + if j = r then M none x y else 0)) = N (some j) from
          funext fun x => funext fun y => by simp only [N]; ring] at h
        exact h
    · beta_reduce
      have e : ∑ i, N i x y = (χ x r * χ y r) ^ (T + 1) * (M none x y + ∑ j, M (some j) x y) := by
        rw [Fintype.sum_option]
        simp only [N, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, ← Finset.mul_sum]
        ring
      rw [e, hK x y, Fintype.sum_option]
    · refine (Solv.of_rel hχ r hT).of_eq fun x y => ?_
      rw [Fintype.sum_option, Fintype.sum_option]
      simp only [N, sgn, relSign, mul_zero, zero_add, one_mul, mul_add, Finset.sum_add_distrib,
        mul_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have e1 : ∀ j, χ x j * χ y j * ((χ x r * χ y r) ^ (T + 1) * M (some j) x y) =
          (χ x r * χ y r) ^ T * (χ x j * χ x r * (χ y j * χ y r) * M (some j) x y) := fun j => by
        ring
      rw [Finset.sum_congr rfl fun j _ => e1 j, ← Finset.mul_sum]
      have e2 : χ x r * χ y r * ((χ x r * χ y r) ^ (T + 1) * M none x y) =
          (χ x r * χ y r) ^ T * ((χ x r * χ y r) * (χ x r * χ y r)) * M none x y := by ring
      rw [e2, hρ]
      ring

end ExactGapFamilyTwo
