import ZarembaSeven.BorelImageEscape

set_option autoImplicit false

namespace ZarembaSeven

open scoped MatrixGroups Pointwise Matrix

/-! Words in g, h in a coset of a subgroup whose image modulo 7 ^ m fixes one point of the
projective line over ℤ / 7 ^ m.

For 2 × 2 matrices det (A B - B A) = 2 det A det B - tr (A B adj A adj B)
(det_mul_sub_mul_fin_two); on SL(2, R) this is 2 - tr (A B A⁻¹ B⁻¹). A point of the projective
line over ℤ / 7 ^ m is the line of a vector v with x v₀ + y v₁ = 1; if A and B both map v to a
multiple of itself, then (A B - B A) v = 0, and the completion of v to a unimodular basis gives
det (A B - B A) = 0 modulo 7 ^ m (det_eq_zero_of_mulVec_eq_zero).

Over ℤ the vanishing of det (A B - B A) for A, B in SL(2, ℤ) forces A B = B A
(commute_of_det_mul_sub_mul_eq_zero): A and B preserve the image of the traceless nilpotent
matrix A B - B A, an invariant rational line makes the discriminant tr ^ 2 - 4 a square, hence 0,
and two matrices with zero discriminants and det (A B - B A) = 0 commute. So two words of reduced
length at most 2 l fixing one point modulo 7 ^ m commute in the free group when
2 · 2467 ^ (8 l) + 2 < 7 ^ m (commute_of_wordRed_fix), and a coset of a subgroup whose image
modulo 7 ^ m fixes one point holds at most 4 l + 1 reduced words of length l
(card_coset_le_of_fixed_point_image). Every conjugate y B y⁻¹ of the upper triangular subgroup is
of this kind (card_coset_le_of_conj_borel_image, conj_borel_map_mem) and has index at least 7 ^ n
(seven_pow_le_index_conj_borel). -/

section StabiliserImageEscape

/-- For 2 × 2 matrices over a commutative ring,
det (A B - B A) = 2 det A det B - tr (A B adj A adj B). -/
theorem det_mul_sub_mul_fin_two {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    (A * B - B * A).det = 2 * A.det * B.det - (A * B * A.adjugate * B.adjugate).trace := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- On SL(2, R) the determinant of A B - B A is 2 minus the trace of the commutator
A B A⁻¹ B⁻¹. -/
theorem det_mul_sub_mul_eq_two_sub_trace {R : Type*} [CommRing R] (A B : SL(2, R)) :
    ((A : Matrix (Fin 2) (Fin 2) R) * B - B * A).det =
      2 - ((A * B * A⁻¹ * B⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace := by
  rw [det_mul_sub_mul_fin_two, Matrix.SpecialLinearGroup.det_coe,
    Matrix.SpecialLinearGroup.det_coe, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_inv]
  ring

/-- If M v = 0 for a 2 × 2 matrix M, then det M kills each coordinate of v. -/
theorem det_mul_eq_zero_of_mulVec_eq_zero {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → R) (hv : M *ᵥ v = 0) (i : Fin 2) :
    M.det * v i = 0 := by
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h0 h1
  rw [Matrix.det_fin_two]
  fin_cases i
  · simp only [Fin.zero_eta]
    linear_combination M 1 1 * h0 - M 0 1 * h1
  · simp only [Fin.mk_one]
    linear_combination M 0 0 * h1 - M 1 0 * h0

/-- If M v = 0 and x v₀ + y v₁ = 1, then det M = 0: a vector completed by Bezout to a unimodular
basis forces the determinant to vanish. -/
theorem det_eq_zero_of_mulVec_eq_zero {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → R) (x y : R) (hxy : x * v 0 + y * v 1 = 1)
    (hv : M *ᵥ v = 0) : M.det = 0 := by
  have h0 := det_mul_eq_zero_of_mulVec_eq_zero M v hv 0
  have h1 := det_mul_eq_zero_of_mulVec_eq_zero M v hv 1
  linear_combination x * h0 + y * h1 - M.det * hxy

/-- A common eigenvector of A and B lies in the kernel of A B - B A. -/
theorem mul_sub_mul_mulVec_eq_zero {R : Type*} [CommRing R]
    (A B : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → R) (lam mu : R)
    (hA : A *ᵥ v = lam • v) (hB : B *ᵥ v = mu • v) : (A * B - B * A) *ᵥ v = 0 := by
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA, hB,
    Matrix.mulVec_smul, Matrix.mulVec_smul, hA, hB, smul_smul, smul_smul, mul_comm, sub_self]

/-- Integers with t ^ 2 - s ^ 2 = 4 have s = 0. -/
theorem eq_zero_of_sq_sub_sq_eq_four (t s : ℤ) (h : t ^ 2 - s ^ 2 = 4) : s = 0 := by
  by_contra hs
  have hw : 1 ≤ |s| := Int.one_le_abs hs
  have hu0 : 0 ≤ |t| := abs_nonneg t
  have e : |t| ^ 2 - |s| ^ 2 = 4 := by rw [sq_abs, sq_abs]; exact h
  have hlt : |s| < |t| := by nlinarith
  have hle : |s| + 1 ≤ |t| := hlt
  have hsq := mul_self_le_mul_self (by positivity : (0 : ℤ) ≤ |s| + 1) hle
  have h1 : |s| ≤ 1 := by nlinarith
  have hs1 : |s| = 1 := le_antisymm h1 hw
  rw [hs1] at e
  rcases le_or_gt |t| 2 with h2 | h2
  · nlinarith
  · have h3 : 3 ≤ |t| := h2
    nlinarith

/-- An integer matrix [[a, b], [c, d]] of determinant 1 with a nonzero integer vector (p, r) whose
image is parallel to it, c p ^ 2 - (a - d) p r - b r ^ 2 = 0, has discriminant
(a - d) ^ 2 + 4 b c = (a + d) ^ 2 - 4 equal to 0: the discriminant is a rational square, hence an
integer square, and (a + d) ^ 2 - 4 is a square only when it is 0. -/
theorem disc_eq_zero_of_parallel (a b c d p r : ℤ) (hdet : a * d - b * c = 1)
    (hpr : p ≠ 0 ∨ r ≠ 0) (hpar : c * p ^ 2 - (a - d) * p * r - b * r ^ 2 = 0) :
    (a - d) ^ 2 + 4 * b * c = 0 := by
  have key : ∃ j k : ℤ, k ≠ 0 ∧ ((a - d) ^ 2 + 4 * b * c) * k ^ 2 = j ^ 2 := by
    rcases hpr with hp | hr
    · exact ⟨2 * b * r + (a - d) * p, p, hp, by linear_combination (4 * b) * hpar⟩
    · exact ⟨2 * c * p - (a - d) * r, r, hr, by linear_combination (-4 * c) * hpar⟩
  obtain ⟨j, k, hk, hjk⟩ := key
  have hsq : IsSquare ((a - d) ^ 2 + 4 * b * c) := by
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨(j : ℚ) / k, ?_⟩
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    have hq : (((a - d) ^ 2 + 4 * b * c : ℤ) : ℚ) * (k : ℚ) ^ 2 = (j : ℚ) ^ 2 := by
      exact_mod_cast hjk
    calc (((a - d) ^ 2 + 4 * b * c : ℤ) : ℚ)
        = (((a - d) ^ 2 + 4 * b * c : ℤ) : ℚ) * (k : ℚ) ^ 2 / (k : ℚ) ^ 2 := by field_simp
      _ = (j : ℚ) ^ 2 / (k : ℚ) ^ 2 := by rw [hq]
      _ = (j : ℚ) / k * ((j : ℚ) / k) := by ring
  obtain ⟨s, hs⟩ := hsq
  have h4 : (a + d) ^ 2 - s ^ 2 = 4 := by linear_combination 4 * hdet + hs
  rw [hs, eq_zero_of_sq_sub_sq_eq_four (a + d) s h4, mul_zero]

/-- The entries of A B - B A for A = [[a, b], [c, d]], B = [[e, f], [g, h]] are
b g - c f, (a - d) f - (e - h) b and (a - d) g - (e - h) c up to sign. If both discriminants
vanish and det (A B - B A) = 0, then
4 det (A B - B A) = D_A D_B - P ^ 2 with P = (a - d)(e - h) + 2 (b g + c f) gives P = 0, and the
squares of the entries are combinations of D_A, D_B and P, so all entries vanish. -/
theorem commutator_entries_eq_zero_of_isotropic (a b c d e f g h : ℤ)
    (hDA : (a - d) ^ 2 + 4 * b * c = 0) (hDB : (e - h) ^ 2 + 4 * f * g = 0)
    (hC : ((a - d) * f - (e - h) * b) * ((a - d) * g - (e - h) * c) - (b * g - c * f) ^ 2 = 0) :
    b * g - c * f = 0 ∧ (a - d) * f - (e - h) * b = 0 ∧ (a - d) * g - (e - h) * c = 0 := by
  have hP2 : ((a - d) * (e - h) + 2 * (b * g + c * f)) ^ 2 = 0 := by
    linear_combination (-4) * hC + ((e - h) ^ 2 + 4 * f * g) * hDA
  have hP := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp hP2
  have h2 : ((a - d) * f - (e - h) * b) ^ 2 = 0 := by
    linear_combination f ^ 2 * hDA - 2 * b * f * hP + b ^ 2 * hDB
  have h3 : ((a - d) * g - (e - h) * c) ^ 2 = 0 := by
    linear_combination g ^ 2 * hDA - 2 * c * g * hP + c ^ 2 * hDB
  have h2' := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp h2
  have h3' := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp h3
  have h1 : (b * g - c * f) ^ 2 = 0 := by
    linear_combination -hC + ((a - d) * g - (e - h) * c) * h2'
  exact ⟨pow_eq_zero_iff (n := 2) two_ne_zero |>.mp h1, h2', h3'⟩

/-- Two integer matrices of determinant 1 with det (A B - B A) = 0 commute (entrywise form). The
matrix A B - B A is traceless with determinant 0; A (A B - B A) + (A B - B A) A = tr A (A B - B A),
so A and B map each column of A B - B A to a multiple of itself, and a nonzero column forces both
discriminants to vanish (disc_eq_zero_of_parallel). -/
theorem commutator_entries_eq_zero (a b c d e f g h : ℤ) (hA : a * d - b * c = 1)
    (hB : e * h - f * g = 1)
    (hC : ((a - d) * f - (e - h) * b) * ((a - d) * g - (e - h) * c) - (b * g - c * f) ^ 2 = 0) :
    b * g - c * f = 0 ∧ (a - d) * f - (e - h) * b = 0 ∧ (a - d) * g - (e - h) * c = 0 := by
  by_cases h0 : b * g - c * f = 0 ∧ (a - d) * g - (e - h) * c = 0
  · obtain ⟨h1, h3⟩ := h0
    by_cases h2 : (a - d) * f - (e - h) * b = 0
    · exact ⟨h1, h2, h3⟩
    · have hDA := disc_eq_zero_of_parallel a b c d ((a - d) * f - (e - h) * b)
        (-(b * g - c * f)) hA (Or.inl h2) (by linear_combination b * hC)
      have hDB := disc_eq_zero_of_parallel e f g h ((a - d) * f - (e - h) * b)
        (-(b * g - c * f)) hB (Or.inl h2) (by linear_combination f * hC)
      exact commutator_entries_eq_zero_of_isotropic a b c d e f g h hDA hDB hC
  · have hpr : b * g - c * f ≠ 0 ∨ -((a - d) * g - (e - h) * c) ≠ 0 := by
      rcases not_and_or.mp h0 with hn | hn
      · exact Or.inl hn
      · exact Or.inr (neg_ne_zero.mpr hn)
    have hDA := disc_eq_zero_of_parallel a b c d (b * g - c * f)
      (-((a - d) * g - (e - h) * c)) hA hpr (by linear_combination (-c) * hC)
    have hDB := disc_eq_zero_of_parallel e f g h (b * g - c * f)
      (-((a - d) * g - (e - h) * c)) hB hpr (by linear_combination (-g) * hC)
    exact commutator_entries_eq_zero_of_isotropic a b c d e f g h hDA hDB hC

/-- Two matrices of SL(2, ℤ) with det (A B - B A) = 0, that is with tr (A B A⁻¹ B⁻¹) = 2, commute.
In SL(2, ℤ) a hyperbolic and a parabolic matrix never share a fixed point: a rational eigenline
forces the trace to be ± 2. -/
theorem commute_of_det_mul_sub_mul_eq_zero (A B : SL(2, ℤ))
    (hC : ((A : Matrix (Fin 2) (Fin 2) ℤ) * B - B * A).det = 0) : A * B = B * A := by
  have dA := Matrix.SpecialLinearGroup.det_coe A
  have dB := Matrix.SpecialLinearGroup.det_coe B
  rw [Matrix.det_fin_two] at dA dB hC
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] at hC
  obtain ⟨h1, h2, h3⟩ := commutator_entries_eq_zero
    ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0) ((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1)
    ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0) ((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1)
    ((B : Matrix (Fin 2) (Fin 2) ℤ) 0 0) ((B : Matrix (Fin 2) (Fin 2) ℤ) 0 1)
    ((B : Matrix (Fin 2) (Fin 2) ℤ) 1 0) ((B : Matrix (Fin 2) (Fin 2) ℤ) 1 1) dA dB
    (by linear_combination hC)
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one] <;>
    first
    | linear_combination h1
    | linear_combination h2
    | linear_combination -h3
    | linear_combination -h1

/-- Two words in g, h of reduced length at most 2 l whose reductions modulo 7 ^ m fix one point of
the projective line over ℤ / 7 ^ m (a vector v with x v₀ + y v₁ = 1) commute in the free group,
when 2 · 2467 ^ (8 l) + 2 < 7 ^ m: the integer det (U U' - U' U) = 2 - tr [U, U'] is divisible
by 7 ^ m and smaller than 7 ^ m in absolute value. -/
theorem commute_of_wordRed_fix (m l : ℕ) (hl : 2 * 2467 ^ (8 * l) + 2 < 7 ^ m)
    (u u' : FreeGroup (Fin 2)) (hu : u.toWord.length ≤ 2 * l) (hu' : u'.toWord.length ≤ 2 * l)
    (v : Fin 2 → ZMod (7 ^ m)) (x y : ZMod (7 ^ m)) (hxy : x * v 0 + y * v 1 = 1)
    (lam mu : ZMod (7 ^ m))
    (h1 : ((wordRed m u : SL(2, ZMod (7 ^ m))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ m))) *ᵥ v =
      lam • v)
    (h2 : ((wordRed m u' : SL(2, ZMod (7 ^ m))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ m))) *ᵥ v =
      mu • v) :
    u * u' = u' * u := by
  have e1 : ((wordRed m u : SL(2, ZMod (7 ^ m))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ m))) =
      (Int.castRingHom (ZMod (7 ^ m))).mapMatrix
        ((FreeGroup.lift ![ellipticSL, parabolicSL] u : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) :=
    rfl
  have e2 : ((wordRed m u' : SL(2, ZMod (7 ^ m))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ m))) =
      (Int.castRingHom (ZMod (7 ^ m))).mapMatrix
        ((FreeGroup.lift ![ellipticSL, parabolicSL] u' : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) :=
    rfl
  have hz := det_eq_zero_of_mulVec_eq_zero _ v x y hxy
    (mul_sub_mul_mulVec_eq_zero _ _ v lam mu h1 h2)
  rw [e1, e2, ← map_mul, ← map_mul, ← map_sub, ← RingHom.map_det, eq_intCast] at hz
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (7 ^ m)).mp hz
  have htr := det_mul_sub_mul_eq_two_sub_trace (FreeGroup.lift ![ellipticSL, parabolicSL] u)
    (FreeGroup.lift ![ellipticSL, parabolicSL] u')
  have hc : FreeGroup.lift ![ellipticSL, parabolicSL] u *
      FreeGroup.lift ![ellipticSL, parabolicSL] u' *
      (FreeGroup.lift ![ellipticSL, parabolicSL] u)⁻¹ *
      (FreeGroup.lift ![ellipticSL, parabolicSL] u')⁻¹ =
      FreeGroup.lift ![ellipticSL, parabolicSL] (u * u' * u⁻¹ * u'⁻¹) := by
    simp only [map_mul, map_inv]
  rw [hc, Matrix.trace_fin_two] at htr
  have hb := rowBound_lift (u * u' * u⁻¹ * u'⁻¹)
  have b00 := abs_le.mp (abs_entry_le hb 0 0)
  have b11 := abs_le.mp (abs_entry_le hb 1 1)
  have hlen : (u * u' * u⁻¹ * u'⁻¹).toWord.length ≤ 8 * l := by
    have k1 := FreeGroup.norm_mul_le (u * u' * u⁻¹) u'⁻¹
    have k2 := FreeGroup.norm_mul_le (u * u') u⁻¹
    have k3 := FreeGroup.norm_mul_le u u'
    rw [FreeGroup.norm_inv_eq] at k1 k2
    simp only [FreeGroup.norm] at k1 k2 k3
    omega
  have hp : (2467 : ℤ) ^ (u * u' * u⁻¹ * u'⁻¹).toWord.length ≤ 2467 ^ (8 * l) :=
    pow_le_pow_right₀ (by norm_num) hlen
  have hl' : (2 * 2467 ^ (8 * l) + 2 : ℤ) < 7 ^ m := by exact_mod_cast hl
  have habs : |((FreeGroup.lift ![ellipticSL, parabolicSL] u : SL(2, ℤ)) *
      (FreeGroup.lift ![ellipticSL, parabolicSL] u' : SL(2, ℤ)) -
      (FreeGroup.lift ![ellipticSL, parabolicSL] u' : SL(2, ℤ)) *
      (FreeGroup.lift ![ellipticSL, parabolicSL] u : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).det| <
      7 ^ m := by
    rw [htr, abs_lt]
    constructor <;> linarith [b00.1, b00.2, b11.1, b11.2]
  have h0 := Int.eq_zero_of_abs_lt_dvd (by exact_mod_cast hdvd) habs
  apply quotientPair_free
  rw [map_mul, map_mul]
  exact commute_of_det_mul_sub_mul_eq_zero _ _ h0

/-- Words of reduced length at most l whose differences from one word of reduced length at most l
fix one point of the projective line modulo 7 ^ m are at most 4 l + 1, when
2 · 2467 ^ (8 l) + 2 < 7 ^ m. -/
theorem card_le_of_fixed_point_differences (m l : ℕ) (hl : 2 * 2467 ^ (8 * l) + 2 < 7 ^ m)
    (S : Finset (FreeGroup (Fin 2))) (hS : ∀ w ∈ S, w.toWord.length ≤ l)
    (w₀ : FreeGroup (Fin 2)) (hw₀ : w₀.toWord.length ≤ l)
    (v : Fin 2 → ZMod (7 ^ m)) (x y : ZMod (7 ^ m)) (hxy : x * v 0 + y * v 1 = 1)
    (hc : ∀ w ∈ S, ∃ μ : ZMod (7 ^ m), ((wordRed m (w₀⁻¹ * w) : SL(2, ZMod (7 ^ m))) :
      Matrix (Fin 2) (Fin 2) (ZMod (7 ^ m))) *ᵥ v = μ • v) :
    S.card ≤ 4 * l + 1 := by
  have hlen : ∀ w ∈ S, (w₀⁻¹ * w).toWord.length ≤ 2 * l := by
    intro w hw
    have h := FreeGroup.norm_mul_le w₀⁻¹ w
    rw [FreeGroup.norm_inv_eq] at h
    simp only [FreeGroup.norm] at h
    have h' := hS w hw
    omega
  obtain ⟨z, hz⟩ := exists_zpowers_of_pairwise_commute
    ((fun w => w₀⁻¹ * w) '' (S : Set (FreeGroup (Fin 2)))) (by
      rintro _ ⟨w₁, h₁, rfl⟩ _ ⟨w₂, h₂, rfl⟩
      obtain ⟨μ₁, hμ₁⟩ := hc w₁ h₁
      obtain ⟨μ₂, hμ₂⟩ := hc w₂ h₂
      exact commute_of_wordRed_fix m l hl _ _ (hlen w₁ h₁) (hlen w₂ h₂) v x y hxy μ₁ μ₂ hμ₁ hμ₂)
  exact card_le_of_subset_zpowers S l hS w₀ z hw₀ fun w hw => hz _ ⟨w, hw, rfl⟩

open Classical in
/-- In a coset of a subgroup H of SL(2, ℤ / 7 ^ (a + 1)) whose image modulo 7 ^ m fixes one point
of the projective line over ℤ / 7 ^ m, the reduced words of length l are at most 4 l + 1, when
2 · 2467 ^ (8 l) + 2 < 7 ^ m. -/
theorem card_coset_le_of_fixed_point_image (a m : ℕ) (hm : m ≤ a + 1) (l : ℕ)
    (hl : 2 * 2467 ^ (8 * l) + 2 < 7 ^ m) (H : Subgroup SL(2, ZMod (7 ^ (a + 1))))
    (v : Fin 2 → ZMod (7 ^ m)) (x y : ZMod (7 ^ m)) (hxy : x * v 0 + y * v 1 = 1)
    (hH : ∀ h ∈ H, ∃ μ : ZMod (7 ^ m), ((Matrix.SpecialLinearGroup.map
      (ZMod.castHom (pow_dvd_pow 7 hm) (ZMod (7 ^ m))) h : SL(2, ZMod (7 ^ m))) :
      Matrix (Fin 2) (Fin 2) (ZMod (7 ^ m))) *ᵥ v = μ • v)
    (z : SL(2, ZMod (7 ^ (a + 1)))) :
    ((wordSphere l).filter fun w =>
      wordRed (a + 1) w ∈ z • (H : Set SL(2, ZMod (7 ^ (a + 1))))).card ≤ 4 * l + 1 := by
  rcases ((wordSphere l).filter fun w =>
      wordRed (a + 1) w ∈ z • (H : Set SL(2, ZMod (7 ^ (a + 1))))).eq_empty_or_nonempty with
    he | ⟨w₀, hw₀⟩
  · rw [he, Finset.card_empty]
    exact Nat.zero_le _
  have hlen : ∀ w ∈ (wordSphere l).filter (fun w =>
      wordRed (a + 1) w ∈ z • (H : Set SL(2, ZMod (7 ^ (a + 1))))), w.toWord.length ≤ l :=
    fun w hw => ((mem_wordSphere _ _).mp (Finset.mem_filter.mp hw).1).le
  have hmem : ∀ w ∈ (wordSphere l).filter (fun w =>
      wordRed (a + 1) w ∈ z • (H : Set SL(2, ZMod (7 ^ (a + 1))))),
      z⁻¹ * wordRed (a + 1) w ∈ H := by
    intro w hw
    have h := (Finset.mem_filter.mp hw).2
    rw [mem_leftCoset_iff, SetLike.mem_coe] at h
    exact h
  refine card_le_of_fixed_point_differences m l hl _ hlen w₀ (hlen w₀ hw₀) v x y hxy
    fun w hw => ?_
  have h := H.mul_mem (H.inv_mem (hmem w₀ hw₀)) (hmem w hw)
  have he : (z⁻¹ * wordRed (a + 1) w₀)⁻¹ * (z⁻¹ * wordRed (a + 1) w) =
      wordRed (a + 1) (w₀⁻¹ * w) := by
    rw [map_mul, map_inv]
    group
  rw [he] at h
  have h3 := hH _ h
  rwa [map_castHom_wordRed a m hm] at h3

/-- A matrix M with y⁻¹ M y upper triangular fixes the line of the first column of y. -/
theorem mulVec_fix_of_conj_borel {R : Type*} [CommRing R] (y M : SL(2, R))
    (hM : y⁻¹ * M * y ∈ borelSubgroup R) :
    (M : Matrix (Fin 2) (Fin 2) R) *ᵥ ((y : Matrix (Fin 2) (Fin 2) R) *ᵥ ![1, 0]) =
      ((y⁻¹ * M * y : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) 0 0 •
        ((y : Matrix (Fin 2) (Fin 2) R) *ᵥ ![1, 0]) := by
  have hb : ((y⁻¹ * M * y : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := hM
  have e : (M : Matrix (Fin 2) (Fin 2) R) * y = y * ((y⁻¹ * M * y : SL(2, R)) :
      Matrix (Fin 2) (Fin 2) R) := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul]
    congr 1
    rw [mul_assoc y⁻¹ M y, mul_inv_cancel_left]
  have key : ∀ B : Matrix (Fin 2) (Fin 2) R, B 1 0 = 0 → B *ᵥ ![1, 0] = B 0 0 • ![1, 0] := by
    intro B hB
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hB]
  have hv := key _ hb
  rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]

/-- The first column of a matrix of SL(2, R) is completed to a unimodular basis by the second. -/
theorem primitive_mulVec_one_zero {R : Type*} [CommRing R] (y : SL(2, R)) :
    (y : Matrix (Fin 2) (Fin 2) R) 1 1 * ((y : Matrix (Fin 2) (Fin 2) R) *ᵥ ![1, 0]) 0 +
      -(y : Matrix (Fin 2) (Fin 2) R) 0 1 * ((y : Matrix (Fin 2) (Fin 2) R) *ᵥ ![1, 0]) 1 =
      1 := by
  have d := Matrix.SpecialLinearGroup.det_coe y
  rw [Matrix.det_fin_two] at d
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, add_zero]
  linear_combination d

open Classical in
/-- In a coset of a subgroup H whose image modulo 7 ^ m lies in a conjugate y B y⁻¹ of the upper
triangular subgroup, the reduced words of length l are at most 4 l + 1, when
2 · 2467 ^ (8 l) + 2 < 7 ^ m. -/
theorem card_coset_le_of_conj_borel_image (a m : ℕ) (hm : m ≤ a + 1) (l : ℕ)
    (hl : 2 * 2467 ^ (8 * l) + 2 < 7 ^ m) (H : Subgroup SL(2, ZMod (7 ^ (a + 1))))
    (y : SL(2, ZMod (7 ^ m)))
    (hH : ∀ h ∈ H, y⁻¹ * Matrix.SpecialLinearGroup.map
      (ZMod.castHom (pow_dvd_pow 7 hm) (ZMod (7 ^ m))) h * y ∈ borelSubgroup (ZMod (7 ^ m)))
    (z : SL(2, ZMod (7 ^ (a + 1)))) :
    ((wordSphere l).filter fun w =>
      wordRed (a + 1) w ∈ z • (H : Set SL(2, ZMod (7 ^ (a + 1))))).card ≤ 4 * l + 1 :=
  card_coset_le_of_fixed_point_image a m hm l hl H _ _ _ (primitive_mulVec_one_zero y)
    (fun h hh => ⟨_, mulVec_fix_of_conj_borel y _ (hH h hh)⟩) z

/-- The image modulo 7 ^ m of a conjugate y B y⁻¹ of the upper triangular subgroup lies in the
conjugate of the upper triangular subgroup by the image of y. -/
theorem conj_borel_map_mem (a m : ℕ) (hm : m ≤ a + 1) (y : SL(2, ZMod (7 ^ (a + 1))))
    (h : SL(2, ZMod (7 ^ (a + 1))))
    (hh : h ∈ (borelSubgroup (ZMod (7 ^ (a + 1)))).map
      ((MulAut.conj y : SL(2, ZMod (7 ^ (a + 1))) ≃* SL(2, ZMod (7 ^ (a + 1)))) :
        SL(2, ZMod (7 ^ (a + 1))) →* SL(2, ZMod (7 ^ (a + 1))))) :
    (Matrix.SpecialLinearGroup.map (ZMod.castHom (pow_dvd_pow 7 hm) (ZMod (7 ^ m))) y)⁻¹ *
      Matrix.SpecialLinearGroup.map (ZMod.castHom (pow_dvd_pow 7 hm) (ZMod (7 ^ m))) h *
      Matrix.SpecialLinearGroup.map (ZMod.castHom (pow_dvd_pow 7 hm) (ZMod (7 ^ m))) y ∈
      borelSubgroup (ZMod (7 ^ m)) := by
  obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hh
  have e : (Matrix.SpecialLinearGroup.map (ZMod.castHom (pow_dvd_pow 7 hm) (ZMod (7 ^ m))) y)⁻¹ *
      Matrix.SpecialLinearGroup.map (ZMod.castHom (pow_dvd_pow 7 hm) (ZMod (7 ^ m)))
        ((MulAut.conj y : SL(2, ZMod (7 ^ (a + 1))) ≃* SL(2, ZMod (7 ^ (a + 1)))) b) *
      Matrix.SpecialLinearGroup.map (ZMod.castHom (pow_dvd_pow 7 hm) (ZMod (7 ^ m))) y =
      Matrix.SpecialLinearGroup.map (ZMod.castHom (pow_dvd_pow 7 hm) (ZMod (7 ^ m))) b := by
    rw [MulAut.conj_apply, map_mul, map_mul, map_inv]
    group
  rw [MonoidHom.coe_coe, e]
  exact map_borelSubgroup_lower_left a m hm b hb

/-- Every conjugate of the upper triangular subgroup of SL(2, ℤ / 7 ^ n) has index at least
7 ^ n. -/
theorem seven_pow_le_index_conj_borel (n : ℕ) (y : SL(2, ZMod (7 ^ n))) :
    7 ^ n ≤ ((borelSubgroup (ZMod (7 ^ n))).map
      ((MulAut.conj y : SL(2, ZMod (7 ^ n)) ≃* SL(2, ZMod (7 ^ n))) :
        SL(2, ZMod (7 ^ n)) →* SL(2, ZMod (7 ^ n)))).index := by
  rw [Subgroup.index_map_equiv]
  exact seven_pow_le_index_borelSubgroup n

end StabiliserImageEscape

end ZarembaSeven
