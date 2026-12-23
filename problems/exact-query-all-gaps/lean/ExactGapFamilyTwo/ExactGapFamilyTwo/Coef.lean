import ExactGapFamilyTwo.Cert

/-!
# Coefficient form of a base certificate (bridge lemmas)

A rank-one row of a base certificate is written by its coefficients on `d` monomials; `Φ a u` is
the value of the monomial `u` at the pattern `a`. `kq_toPat` reads the kernel of the pattern
block as the bilinear form of the coefficient Gram matrix `kq W u v`, and `sum_sign_coef` moves a
query sign through a monomial action `A` (`s a * Φ₀ a u = ∑ x, A u x * Φ₁ a x`). With them the step
identities of `chainOK` follow from identities of coefficient matrices, without pattern pairs.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo.Coef

open ExactGapFamilyTwo.Cert

/-- The value at the pattern `a` of a row with coefficients `v` on `d` monomials. -/
def evalRow (d : ℕ) (Φ : ℕ → ℕ → ℤ) (v : List ℤ) (a : ℕ) : ℤ :=
  ∑ u ∈ Finset.range d, v.getD u 0 * Φ a u

/-- The pattern block of coefficient rows: tables over the patterns `a < P`. -/
def toPat (d : ℕ) (Φ : ℕ → ℕ → ℤ) (P : ℕ) (W : Block) : Block :=
  W.map fun w => (w.1, (List.range P).map (evalRow d Φ w.2))

theorem kq_cons (w : ℚ × List ℤ) (W : Block) (a b : ℕ) :
    kq (w :: W) a b = w.1 * ((w.2.getD a 0 : ℤ) : ℚ) * ((w.2.getD b 0 : ℤ) : ℚ) + kq W a b := by
  simp [kq]

theorem getD_range_map' (P : ℕ) (g : ℕ → ℤ) {a : ℕ} (ha : a < P) :
    ((List.range P).map g).getD a 0 = g a := by
  simp [List.getD_eq_getElem?_getD, ha]

/-- **The kernel of a pattern block is the bilinear form of its coefficient Gram matrix.** -/
theorem kq_toPat (d : ℕ) (Φ : ℕ → ℕ → ℤ) (P : ℕ) (W : Block) {a b : ℕ} (ha : a < P)
    (hb : b < P) :
    kq (toPat d Φ P W) a b =
      ∑ u ∈ Finset.range d, ∑ v ∈ Finset.range d, (Φ a u : ℚ) * (Φ b v : ℚ) * kq W u v := by
  induction W with
  | nil => simp [toPat, kq]
  | cons w W ih =>
    have h1 : toPat d Φ P (w :: W) = (w.1, (List.range P).map (evalRow d Φ w.2)) :: toPat d Φ P W :=
      rfl
    rw [h1, kq_cons, ih]
    simp only [kq_cons, getD_range_map' P _ ha, getD_range_map' P _ hb, evalRow, mul_add,
      Finset.sum_add_distrib]
    congr 1
    push_cast
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring

/-- **A query sign through a monomial action.** If `s a * Φ₀ a u = ∑ x < d₁, A u x * Φ₁ a x` for
every `u < d₀` at the patterns `a` and `b`, the signed bilinear form of `Q` in degree `d₀` is the
bilinear form of `Aᵀ Q A` in degree `d₁`. -/
theorem sum_sign_coef (d₀ d₁ : ℕ) (Φ₀ Φ₁ : ℕ → ℕ → ℤ) (A : ℕ → ℕ → ℤ) (s : ℕ → ℤ)
    (Q : ℕ → ℕ → ℚ) {a b : ℕ}
    (hA : ∀ c ∈ ({a, b} : Finset ℕ), ∀ u < d₀,
      s c * Φ₀ c u = ∑ x ∈ Finset.range d₁, A u x * Φ₁ c x) :
    (s a : ℚ) * (s b : ℚ) *
        ∑ u ∈ Finset.range d₀, ∑ v ∈ Finset.range d₀, (Φ₀ a u : ℚ) * (Φ₀ b v : ℚ) * Q u v =
      ∑ x ∈ Finset.range d₁, ∑ y ∈ Finset.range d₁, (Φ₁ a x : ℚ) * (Φ₁ b y : ℚ) *
        ∑ u ∈ Finset.range d₀, ∑ v ∈ Finset.range d₀, (A u x : ℚ) * (A v y : ℚ) * Q u v := by
  have ha : ∀ u ∈ Finset.range d₀, (s a : ℚ) * (Φ₀ a u : ℚ) =
      ∑ x ∈ Finset.range d₁, (A u x : ℚ) * (Φ₁ a x : ℚ) := fun u hu => by
    exact_mod_cast hA a (by simp) u (Finset.mem_range.1 hu)
  have hb : ∀ v ∈ Finset.range d₀, (s b : ℚ) * (Φ₀ b v : ℚ) =
      ∑ y ∈ Finset.range d₁, (A v y : ℚ) * (Φ₁ b y : ℚ) := fun v hv => by
    exact_mod_cast hA b (by simp) v (Finset.mem_range.1 hv)
  calc (s a : ℚ) * (s b : ℚ) *
        ∑ u ∈ Finset.range d₀, ∑ v ∈ Finset.range d₀, (Φ₀ a u : ℚ) * (Φ₀ b v : ℚ) * Q u v
      = ∑ u ∈ Finset.range d₀, ∑ v ∈ Finset.range d₀,
          ((s a : ℚ) * (Φ₀ a u : ℚ)) * ((s b : ℚ) * (Φ₀ b v : ℚ)) * Q u v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        ring
    _ = ∑ u ∈ Finset.range d₀, ∑ v ∈ Finset.range d₀,
          (∑ x ∈ Finset.range d₁, (A u x : ℚ) * (Φ₁ a x : ℚ)) *
            (∑ y ∈ Finset.range d₁, (A v y : ℚ) * (Φ₁ b y : ℚ)) * Q u v := by
        refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
        rw [ha u hu, hb v hv]
    _ = ∑ u ∈ Finset.range d₀, ∑ v ∈ Finset.range d₀, ∑ x ∈ Finset.range d₁,
          ∑ y ∈ Finset.range d₁,
            (Φ₁ a x : ℚ) * (Φ₁ b y : ℚ) * ((A u x : ℚ) * (A v y : ℚ) * Q u v) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
    _ = ∑ x ∈ Finset.range d₁, ∑ y ∈ Finset.range d₁, (Φ₁ a x : ℚ) * (Φ₁ b y : ℚ) *
          ∑ u ∈ Finset.range d₀, ∑ v ∈ Finset.range d₀, (A u x : ℚ) * (A v y : ℚ) * Q u v := by
        simp only [Finset.mul_sum]
        calc _ = ∑ u ∈ Finset.range d₀, ∑ x ∈ Finset.range d₁, ∑ y ∈ Finset.range d₁,
                ∑ v ∈ Finset.range d₀,
                  (Φ₁ a x : ℚ) * (Φ₁ b y : ℚ) * ((A u x : ℚ) * (A v y : ℚ) * Q u v) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = _ := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

end ExactGapFamilyTwo.Coef
