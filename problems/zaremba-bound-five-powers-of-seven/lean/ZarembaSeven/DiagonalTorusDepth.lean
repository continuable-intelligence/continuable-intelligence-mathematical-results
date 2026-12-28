import ZarembaSeven.TracelessPowerLine

set_option autoImplicit false

namespace ZarembaSeven

open scoped MatrixGroups Matrix

/-! Depth of the lower-left entry under a diagonal element of level p.

Let H be a subgroup of SL(2, ℤ / 7 ^ (a + 1)) containing t = diag(λ, λ') with λ = 1 + 7 ^ p μ, μ a
unit, and suppose every digit of H at the levels 1 ≤ j ≤ q has lower-left entry zero. For g in H
in the congruence kernel of level 1 write T = tr g, s = g₀₀ - g₁₁, X = T + s (1 - λ ^ 2) and
e = λ ^ 2 T X⁻¹. A power g' = g ^ n has traceless coordinate e times that of g
(exists_pow_tracelessCoord_eq_smul_of_mem_one), and then Z₁ = t g t⁻¹ g'⁻¹ is lower triangular
(two_mul_torusConj_entry_zero_one); its lower-left entry is 7 ^ p g₁₀ times a unit
(two_mul_torusConj_entry_one_zero) and the difference of its diagonal entries lies in 7 ^ p
(torusConj_diagonal_sub). The diagonal matrix D = diag((Z₁)₁₁, (Z₁)₀₀) lies on the line of the
traceless coordinate of t, so D is a power of t and lies in H; Z = Z₁ D = 1 + c E₂₁ with c of
valuation exactly v(g₁₀) + p. Its digit at that level has a nonzero lower-left entry, so
v(g₁₀) + p > q (lt_add_of_lowerLeft_eq_seven_pow_mul) and 7 ^ (q - p + 1) divides g₁₀
(pow_dvd_val_lowerLeft_of_mem_one). For x in H with x₁₀ divisible by 7, the lower-left entry of
x t x⁻¹ is x₁₀ x₁₁ (λ - λ'), so 7 ^ (q - 2 p + 1) divides x₁₀ (pow_dvd_val_lowerLeft_of_mem). -/

section DiagonalTorusDepth

section CommRing

variable {R : Type*} [CommRing R]

/-- The upper-right entry of t g t⁻¹ g'⁻¹ vanishes when the traceless coordinate of g' is e times
that of g and e X = λ ^ 2 T. -/
theorem two_mul_torusConj_entry_zero_one (α β δ α' β' δ' lam lam' e T T' s X : R)
    (hT : T = α + δ) (hs : s = α - δ) (hT' : T' = α' + δ') (hX : X = T + s * (1 - lam ^ 2))
    (Hl : lam * lam' = 1) (E0 : e * X = lam ^ 2 * T) (E1 : T * (α' - δ') = e * T' * s)
    (E2 : T * (2 * β') = e * T' * (2 * β)) :
    2 * T * (lam ^ 2 * β * α' - lam * lam' * α * β') = 0 := by
  subst hT hs hT' hX
  linear_combination lam ^ 2 * β * E1 - lam * lam' * α * E2 - β * (α' + δ') * E0 -
    2 * α * β * (α' + δ') * e * Hl

/-- The lower-left entry of t g t⁻¹ g'⁻¹ is P γ T' T B with B = ν (-(λ + λ') T + P s ν) when
λ - λ' = P ν. -/
theorem two_mul_torusConj_entry_one_zero (α γ δ α' γ' δ' lam lam' e T T' s X P ν B : R)
    (hT : T = α + δ) (hs : s = α - δ) (hT' : T' = α' + δ') (hX : X = T + s * (1 - lam ^ 2))
    (hB : B = ν * (-(lam + lam') * T + P * s * ν)) (Hl : lam * lam' = 1) (Hd : lam - lam' = P * ν)
    (E0 : e * X = lam ^ 2 * T) (E1 : T * (α' - δ') = e * T' * s)
    (E3 : T * (2 * γ') = e * T' * (2 * γ)) :
    2 * T * X * (lam' ^ 2 * γ * δ' - lam * lam' * δ * γ') = P * (γ * T' * T * B) := by
  subst hT hs hT' hX hB
  have h1 : 2 * (α + δ) * δ' = (α + δ) * (α' + δ') - e * (α' + δ') * (α - δ) := by
    linear_combination -E1
  have h2 : 2 * (α + δ) * (lam' ^ 2 * γ * δ' - lam * lam' * δ * γ') =
      γ * (α' + δ') * (lam' ^ 2 * (α + δ) - e * ((α + δ) + (α - δ) * (lam' ^ 2 - 1))) := by
    linear_combination lam' ^ 2 * γ * h1 - lam * lam' * δ * E3 -
      2 * γ * (α' + δ') * e * δ * Hl
  have h3 : 2 * (α + δ) * ((α + δ) + (α - δ) * (1 - lam ^ 2)) *
      (lam' ^ 2 * γ * δ' - lam * lam' * δ * γ') =
      γ * (α' + δ') * (α + δ) *
        ((lam' ^ 2 - lam ^ 2) * (α + δ) + (α - δ) * (lam - lam') ^ 2) := by
    linear_combination ((α + δ) + (α - δ) * (1 - lam ^ 2)) * h2 -
      γ * (α' + δ') * ((α + δ) + (α - δ) * (lam' ^ 2 - 1)) * E0 -
      2 * γ * (α' + δ') * (α + δ) * (α - δ) * lam * lam' * Hl
  have h4 : (lam' ^ 2 - lam ^ 2) * (α + δ) + (α - δ) * (lam - lam') ^ 2 =
      P * (ν * (-(lam + lam') * (α + δ) + P * (α - δ) * ν)) := by
    linear_combination (-(lam + lam') * (α + δ) + (α - δ) * ((lam - lam') + P * ν)) * Hd
  linear_combination h3 + γ * (α' + δ') * (α + δ) * h4

/-- The difference of the diagonal entries of t g t⁻¹ g'⁻¹ lies in P when λ = 1 + P μ and
λ - λ' = P ν. -/
theorem torusConj_diagonal_sub (α β γ δ α' β' γ' δ' lam lam' e T T' s X P μ ν : R)
    (hT : T = α + δ) (hs : s = α - δ) (hT' : T' = α' + δ') (hX : X = T + s * (1 - lam ^ 2))
    (Ha : lam = 1 + P * μ) (Hd : lam - lam' = P * ν) (E0 : e * X = lam ^ 2 * T)
    (E1 : T * (α' - δ') = e * T' * s) (E2 : T * (2 * β') = e * T' * (2 * β))
    (E3 : T * (2 * γ') = e * T' * (2 * γ)) :
    4 * T * X *
        ((lam * lam' * δ * α' - lam' ^ 2 * γ * β') - (lam * lam' * α * δ' - lam ^ 2 * β * γ')) =
      P * (2 * lam * lam' * T * T' * s * μ * (lam + 1) * (T + s) +
        4 * lam ^ 2 * T * T' * β * γ * ν * (lam + lam')) := by
  subst hT hs hT' hX
  have k1 : 2 * (α + δ) * α' = (α + δ) * (α' + δ') + e * (α' + δ') * (α - δ) := by
    linear_combination E1
  have k2 : 2 * (α + δ) * δ' = (α + δ) * (α' + δ') - e * (α' + δ') * (α - δ) := by
    linear_combination -E1
  have k3 : 4 * (α + δ) *
      ((lam * lam' * δ * α' - lam' ^ 2 * γ * β') - (lam * lam' * α * δ' - lam ^ 2 * β * γ')) =
      lam * lam' * (2 * (α + δ) * (α' + δ') * (α - δ) * (e - 1)) +
        4 * e * (α' + δ') * β * γ * (lam ^ 2 - lam' ^ 2) := by
    linear_combination 2 * lam * lam' * δ * k1 - 2 * lam * lam' * α * k2 + 2 * lam ^ 2 * β * E3 -
      2 * lam' ^ 2 * γ * E2
  linear_combination ((α + δ) + (α - δ) * (1 - lam ^ 2)) * k3 +
    (lam * lam' * 2 * (α + δ) * (α' + δ') * (α - δ) +
      4 * (α' + δ') * β * γ * (lam ^ 2 - lam' ^ 2)) * E0 +
    lam * lam' * 2 * (α + δ) * (α' + δ') * (α - δ) * (lam + 1) * ((α + δ) + (α - δ)) * Ha +
    4 * lam ^ 2 * (α + δ) * (α' + δ') * β * γ * (lam + lam') * Hd

/-- The entries of t g t⁻¹ g'⁻¹ for a diagonal t. -/
theorem coe_torusConj_mul_inv (t g g' : SL(2, R))
    (ht01 : (t : Matrix (Fin 2) (Fin 2) R) 0 1 = 0)
    (ht10 : (t : Matrix (Fin 2) (Fin 2) R) 1 0 = 0) :
    ((t * g * t⁻¹ * g'⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      !![(t : Matrix (Fin 2) (Fin 2) R) 0 0 * (t : Matrix (Fin 2) (Fin 2) R) 1 1 *
            (g : Matrix (Fin 2) (Fin 2) R) 0 0 * (g' : Matrix (Fin 2) (Fin 2) R) 1 1 -
          (t : Matrix (Fin 2) (Fin 2) R) 0 0 ^ 2 * (g : Matrix (Fin 2) (Fin 2) R) 0 1 *
            (g' : Matrix (Fin 2) (Fin 2) R) 1 0,
        (t : Matrix (Fin 2) (Fin 2) R) 0 0 ^ 2 * (g : Matrix (Fin 2) (Fin 2) R) 0 1 *
            (g' : Matrix (Fin 2) (Fin 2) R) 0 0 -
          (t : Matrix (Fin 2) (Fin 2) R) 0 0 * (t : Matrix (Fin 2) (Fin 2) R) 1 1 *
            (g : Matrix (Fin 2) (Fin 2) R) 0 0 * (g' : Matrix (Fin 2) (Fin 2) R) 0 1;
        (t : Matrix (Fin 2) (Fin 2) R) 1 1 ^ 2 * (g : Matrix (Fin 2) (Fin 2) R) 1 0 *
            (g' : Matrix (Fin 2) (Fin 2) R) 1 1 -
          (t : Matrix (Fin 2) (Fin 2) R) 0 0 * (t : Matrix (Fin 2) (Fin 2) R) 1 1 *
            (g : Matrix (Fin 2) (Fin 2) R) 1 1 * (g' : Matrix (Fin 2) (Fin 2) R) 1 0,
        (t : Matrix (Fin 2) (Fin 2) R) 0 0 * (t : Matrix (Fin 2) (Fin 2) R) 1 1 *
            (g : Matrix (Fin 2) (Fin 2) R) 1 1 * (g' : Matrix (Fin 2) (Fin 2) R) 0 0 -
          (t : Matrix (Fin 2) (Fin 2) R) 1 1 ^ 2 * (g : Matrix (Fin 2) (Fin 2) R) 1 0 *
            (g' : Matrix (Fin 2) (Fin 2) R) 0 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, ht01, ht10] <;> ring

/-- The lower-left entry of x t x⁻¹ for a diagonal t is x₁₀ x₁₁ (t₀₀ - t₁₁). -/
theorem coe_conj_torus_one_zero (x t : SL(2, R))
    (ht01 : (t : Matrix (Fin 2) (Fin 2) R) 0 1 = 0)
    (ht10 : (t : Matrix (Fin 2) (Fin 2) R) 1 0 = 0) :
    ((x * t * x⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) 1 0 =
      (x : Matrix (Fin 2) (Fin 2) R) 1 0 * (x : Matrix (Fin 2) (Fin 2) R) 1 1 *
        ((t : Matrix (Fin 2) (Fin 2) R) 0 0 - (t : Matrix (Fin 2) (Fin 2) R) 1 1) := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, ht01, ht10]
  ring

end CommRing

/-- If c is a unit and c x = P y, then x = P ρ for some ρ. -/
theorem exists_eq_mul_of_isUnit_mul_eq {n : ℕ} (c x P y : ZMod n) (hc : IsUnit c)
    (h : c * x = P * y) : ∃ ρ, x = P * ρ :=
  ⟨c⁻¹ * y, by linear_combination c⁻¹ * h - x * ZMod.inv_mul_of_unit c hc⟩

/-- A residue whose value is not divisible by 7 ^ m is 7 ^ k w with k < m and w of nonzero residue
modulo 7. -/
theorem exists_eq_seven_pow_mul_of_not_dvd_val (a m : ℕ) (z : ZMod (7 ^ (a + 1)))
    (h : ¬ 7 ^ m ∣ z.val) :
    ∃ k < m, ∃ w : ZMod (7 ^ (a + 1)), residueSeven a w ≠ 0 ∧ z = 7 ^ k * w := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hz : z.val ≠ 0 := by
    intro h0
    rw [h0] at h
    exact h (dvd_zero _)
  refine ⟨padicValNat 7 z.val, ?_, ((z.val / 7 ^ padicValNat 7 z.val : ℕ) : ZMod (7 ^ (a + 1))), ?_,
    eq_pow_mul_of_dvd_val a _ z pow_padicValNat_dvd⟩
  · by_contra hk
    exact h ((pow_dvd_pow 7 (not_lt.mp hk)).trans pow_padicValNat_dvd)
  · rw [map_natCast]
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact pow_succ_padicValNat_not_dvd (p := 7) hz
      (by rw [pow_succ]; exact Nat.mul_dvd_of_dvd_div pow_padicValNat_dvd h0)

/-- A diagonal element t of SL(2, ℤ / 7 ^ (a + 1)) with t₀₀ = 1 + 7 ^ p μ has
(1 + 7 ^ p μ) t₁₁ = 1 and lies in the congruence kernel of level p. -/
theorem mem_congruenceKernel_of_diagonal (a p : ℕ) (hpa : p ≤ a + 1) (t : SL(2, ZMod (7 ^ (a + 1))))
    (μ : ZMod (7 ^ (a + 1)))
    (ht00 : (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 = 1 + 7 ^ p * μ)
    (ht01 : (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 1 = 0)
    (ht10 : (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 0 = 0) :
    (1 + 7 ^ p * μ) * (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1 = 1 ∧
      t ∈ congruenceKernel a p hpa := by
  have hdt := Matrix.SpecialLinearGroup.det_coe t
  rw [Matrix.det_fin_two, ht01, ht10, ht00] at hdt
  have Hl : (1 + 7 ^ p * μ) * (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1 = 1 := by
    linear_combination hdt
  have h11 : (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1 - 1 =
      7 ^ p * -(μ * (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1) := by
    linear_combination Hl
  refine ⟨Hl, (mem_congruenceKernel_iff a p hpa t).mpr
    ⟨!![μ, 0; 0, -(μ * (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1)], ?_⟩⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp [ht00]
  · simp [ht01]
  · simp [ht10]
  · simpa using h11

/-- The core step. Let t = diag(1 + 7 ^ p μ, λ') lie in H with μ of nonzero residue, and let every
digit of H at the levels 1 ≤ j ≤ q have lower-left entry zero. If g in H lies in the congruence
kernel of level 1 and g₁₀ = 7 ^ k w with w of nonzero residue, then q < k + p. -/
theorem lt_add_of_lowerLeft_eq_seven_pow_mul (a p q : ℕ) (hp : 1 ≤ p) (hqa : q < a + 1)
    (H : Subgroup SL(2, ZMod (7 ^ (a + 1))))
    (hdig : ∀ j, 1 ≤ j → j ≤ q → ∀ X ∈ gradedPiece a j H, X 1 0 = 0)
    (t : SL(2, ZMod (7 ^ (a + 1)))) (ht : t ∈ H) (μ : ZMod (7 ^ (a + 1)))
    (hμ : residueSeven a μ ≠ 0)
    (ht00 : (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 = 1 + 7 ^ p * μ)
    (ht01 : (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 1 = 0)
    (ht10 : (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 0 = 0)
(g : SL(2, ZMod (7 ^ (a + 1)))) (hg : g ∈ H)
    (hg1 : g ∈ congruenceKernel a 1 (by omega)) (k : ℕ) (w : ZMod (7 ^ (a + 1)))
    (hw : residueSeven a w ≠ 0)
    (hgk : (g : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 0 = 7 ^ k * w) : q < k + p := by
  by_contra hlt
  have hle := not_lt.mp hlt
  have hkpa : k + p < a + 1 := by omega
  have h7p : residueSeven a ((7 : ZMod (7 ^ (a + 1))) ^ p) = 0 := residueSeven_seven_pow a p hp
  obtain ⟨Hl, htp⟩ := mem_congruenceKernel_of_diagonal a p (by omega) t μ ht00 ht01 ht10
  have ht1 := mem_congruenceKernel_one_of_le a p hp (by omega) t htp
  obtain ⟨lam', hlam'⟩ : ∃ x, (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1 = x := ⟨_, rfl⟩
  rw [hlam'] at Hl
  have hrl : residueSeven a (1 + 7 ^ p * μ) = 1 := by
    rw [map_add, map_one, map_mul, h7p, zero_mul, add_zero]
  have hrl' : residueSeven a lam' = 1 := by
    have h := congrArg (residueSeven a) Hl
    rw [map_mul, hrl, one_mul, map_one] at h
    exact h
  have Hd : (1 + 7 ^ p * μ) - lam' = 7 ^ p * (μ * (1 + lam')) := by linear_combination -Hl
  have htm : (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) = !![1 + 7 ^ p * μ, 0; 0, lam'] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [ht00]
    · simp [ht01]
    · simp [ht10]
    · simp [hlam']
  have h2 : IsUnit (2 : ZMod (7 ^ (a + 1))) :=
    isUnit_of_residueSeven_ne_zero a 2 (by rw [map_ofNat]; decide)
  have h4 : IsUnit (4 : ZMod (7 ^ (a + 1))) :=
    isUnit_of_residueSeven_ne_zero a 4 (by rw [map_ofNat]; decide)
  have hνu : IsUnit (μ * (1 + lam')) :=
    (isUnit_of_residueSeven_ne_zero a μ hμ).mul
      (isUnit_of_residueSeven_ne_zero a _ (by rw [map_add, map_one, hrl']; decide))
  have hLu : IsUnit (1 + 7 ^ p * μ + lam') := by
    apply isUnit_of_residueSeven_ne_zero
    rw [map_add, hrl, hrl']
    decide
  -- the entries of g
  obtain ⟨Y, hY⟩ := (mem_congruenceKernel_iff a 1 (by omega) g).mp hg1
  obtain ⟨α, hα⟩ : ∃ x, (g : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 = x := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ x, (g : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 1 = x := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ x, (g : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 0 = x := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ x, (g : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1 = x := ⟨_, rfl⟩
  rw [hγ] at hgk
  have hYα : α - 1 = 7 * Y 0 0 := by
    have h := congrFun (congrFun hY 0) 0
    simpa [hα] using h
  have hYδ : δ - 1 = 7 * Y 1 1 := by
    have h := congrFun (congrFun hY 1) 1
    simpa [hδ] using h
  have hrα : residueSeven a α = 1 := by
    rw [show α = 1 + 7 ^ 1 * Y 0 0 by linear_combination hYα, map_add, map_one, map_mul,
      residueSeven_seven_pow a 1 le_rfl, zero_mul, add_zero]
  have hrδ : residueSeven a δ = 1 := by
    rw [show δ = 1 + 7 ^ 1 * Y 1 1 by linear_combination hYδ, map_add, map_one, map_mul,
      residueSeven_seven_pow a 1 le_rfl, zero_mul, add_zero]
  have hTu : IsUnit (α + δ) := by
    apply isUnit_of_residueSeven_ne_zero
    rw [map_add, hrα, hrδ]
    decide
  obtain ⟨X, hX⟩ : ∃ x : ZMod (7 ^ (a + 1)), x = (α + δ) + (α - δ) * (1 - (1 + 7 ^ p * μ) ^ 2) :=
    ⟨_, rfl⟩
  have hXu : IsUnit X := by
    apply isUnit_of_residueSeven_ne_zero
    rw [hX]
    simp only [map_add, map_mul, map_sub, hrα, hrδ, sub_self, zero_mul, add_zero]
    decide
  obtain ⟨e, he⟩ : ∃ x : ZMod (7 ^ (a + 1)), x = (1 + 7 ^ p * μ) ^ 2 * (α + δ) * X⁻¹ := ⟨_, rfl⟩
  have E0 : e * X = (1 + 7 ^ p * μ) ^ 2 * (α + δ) := by
    rw [he, mul_assoc, ZMod.inv_mul_of_unit X hXu, mul_one]
  -- the power g ^ n on the line of e
  obtain ⟨n, hn⟩ := exists_pow_tracelessCoord_eq_smul_of_mem_one a g hg1 e
  have hgn1 : g ^ n ∈ congruenceKernel a 1 (by omega) := Subgroup.pow_mem _ hg1 n
  obtain ⟨α', hα'⟩ : ∃ x,
      ((g ^ n : SL(2, ZMod (7 ^ (a + 1)))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 = x :=
    ⟨_, rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ x,
      ((g ^ n : SL(2, ZMod (7 ^ (a + 1)))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 1 = x :=
    ⟨_, rfl⟩
  obtain ⟨γ', hγ'⟩ : ∃ x,
      ((g ^ n : SL(2, ZMod (7 ^ (a + 1)))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 0 = x :=
    ⟨_, rfl⟩
  obtain ⟨δ', hδ'⟩ : ∃ x,
      ((g ^ n : SL(2, ZMod (7 ^ (a + 1)))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1 = x :=
    ⟨_, rfl⟩
  have hT'u : IsUnit (α' + δ') := by
    have h := isUnit_trace_of_mem_one a (g ^ n) hgn1
    rwa [Matrix.trace_fin_two, hα', hδ'] at h
  have hTi : (α + δ) * (α + δ)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hTu
  have hT'i : (α' + δ') * (α' + δ')⁻¹ = 1 := ZMod.mul_inv_of_unit _ hT'u
  have n00 := congrFun (congrFun hn 0) 0
  have n01 := congrFun (congrFun hn 0) 1
  have n10 := congrFun (congrFun hn 1) 0
  simp only [tracelessCoord, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    Matrix.trace_fin_two, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
    one_ne_zero, not_false_eq_true, mul_one, mul_zero, sub_zero, hα, hβ, hγ, hδ, hα', hβ', hγ',
    hδ'] at n00 n01 n10
  have E1 : (α + δ) * (α' - δ') = e * (α' + δ') * (α - δ) := by
    linear_combination (α + δ) * (α' + δ') * n00 - (α + δ) * (α' - δ') * hT'i +
      e * (α' + δ') * (α - δ) * hTi
  have E2 : (α + δ) * (2 * β') = e * (α' + δ') * (2 * β) := by
    linear_combination (α + δ) * (α' + δ') * n01 - (α + δ) * (2 * β') * hT'i +
      e * (α' + δ') * (2 * β) * hTi
  have E3 : (α + δ) * (2 * γ') = e * (α' + δ') * (2 * γ) := by
    linear_combination (α + δ) * (α' + δ') * n10 - (α + δ) * (2 * γ') * hT'i +
      e * (α' + δ') * (2 * γ) * hTi
  -- the element Z₁ = t g t⁻¹ (g ^ n)⁻¹
  have hZ := coe_torusConj_mul_inv t g (g ^ n) ht01 ht10
  rw [ht00, hlam', hα, hβ, hγ, hδ, hα', hβ', hγ', hδ'] at hZ
  obtain ⟨Z1, hZ1⟩ : ∃ z : SL(2, ZMod (7 ^ (a + 1))), t * g * t⁻¹ * (g ^ n)⁻¹ = z := ⟨_, rfl⟩
  have hZ1H : Z1 ∈ H := by
    rw [← hZ1]
    exact H.mul_mem (H.mul_mem (H.mul_mem ht hg) (H.inv_mem ht)) (H.inv_mem (H.pow_mem hg n))
  have hZ1K : Z1 ∈ congruenceKernel a 1 (by omega) := by
    rw [← hZ1]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ht1 hg1)
      (Subgroup.inv_mem _ ht1)) (Subgroup.inv_mem _ hgn1)
  rw [hZ1] at hZ
  have z00 : (Z1 : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 =
      (1 + 7 ^ p * μ) * lam' * α * δ' - (1 + 7 ^ p * μ) ^ 2 * β * γ' := by
    rw [hZ]
    simp
  have z01 : (Z1 : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 1 =
      (1 + 7 ^ p * μ) ^ 2 * β * α' - (1 + 7 ^ p * μ) * lam' * α * β' := by
    rw [hZ]
    simp
  have z10 : (Z1 : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 0 =
      lam' ^ 2 * γ * δ' - (1 + 7 ^ p * μ) * lam' * δ * γ' := by
    rw [hZ]
    simp
  have z11 : (Z1 : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1 =
      (1 + 7 ^ p * μ) * lam' * δ * α' - lam' ^ 2 * γ * β' := by
    rw [hZ]
    simp
  have hz01 : (Z1 : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 1 = 0 := by
    have h := two_mul_torusConj_entry_zero_one α β δ α' β' δ' (1 + 7 ^ p * μ) lam' e (α + δ)
      (α' + δ') (α - δ) X rfl rfl rfl hX Hl E0 E1 E2
    rw [z01]
    exact ((h2.mul hTu).mul_right_eq_zero).mp h
  have hdZ := Matrix.SpecialLinearGroup.det_coe Z1
  rw [Matrix.det_fin_two, hz01, zero_mul, sub_zero] at hdZ
  obtain ⟨u0, hu0⟩ : ∃ x, (Z1 : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 = x := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ x, (Z1 : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1 = x := ⟨_, rfl⟩
  obtain ⟨c10, hc10⟩ : ∃ x, (Z1 : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 0 = x := ⟨_, rfl⟩
  rw [hu0, hu1] at hdZ
  rw [hu0] at z00
  rw [hu1] at z11
  rw [hc10] at z10
  obtain ⟨V, hV⟩ := (mem_congruenceKernel_iff a 1 (by omega) Z1).mp hZ1K
  have hV0 : u0 - 1 = 7 * V 0 0 := by
    have h := congrFun (congrFun hV 0) 0
    simpa [hu0] using h
  have hV1 : u1 - 1 = 7 * V 1 1 := by
    have h := congrFun (congrFun hV 1) 1
    simpa [hu1] using h
  have hru0 : residueSeven a u0 = 1 := by
    rw [show u0 = 1 + 7 ^ 1 * V 0 0 by linear_combination hV0, map_add, map_one, map_mul,
      residueSeven_seven_pow a 1 le_rfl, zero_mul, add_zero]
  have hru1 : residueSeven a u1 = 1 := by
    rw [show u1 = 1 + 7 ^ 1 * V 1 1 by linear_combination hV1, map_add, map_one, map_mul,
      residueSeven_seven_pow a 1 le_rfl, zero_mul, add_zero]
  -- the diagonal element D = diag(u1, u0) is a power of t
  obtain ⟨D, hD⟩ : ∃ D : SL(2, ZMod (7 ^ (a + 1))),
      (D : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) = !![u1, 0; 0, u0] :=
    ⟨⟨!![u1, 0; 0, u0], by rw [Matrix.det_fin_two_of]; linear_combination hdZ⟩, rfl⟩
  have hD1 : D ∈ congruenceKernel a 1 (by omega) := by
    refine (mem_congruenceKernel_iff a 1 (by omega) D).mpr ⟨!![V 1 1, 0; 0, V 0 0], ?_⟩
    rw [hD]
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using hV1
    · simp
    · simp
    · simpa using hV0
  have hdiag := torusConj_diagonal_sub α β γ δ α' β' γ' δ' (1 + 7 ^ p * μ) lam' e (α + δ)
    (α' + δ') (α - δ) X (7 ^ p) μ (μ * (1 + lam')) rfl rfl rfl hX rfl Hd E0 E1 E2 E3
  obtain ⟨ρ, hρ0⟩ := exists_eq_mul_of_isUnit_mul_eq _ _ _ _ ((h4.mul hTu).mul hXu) hdiag
  have hρ : u1 - u0 = 7 ^ p * ρ := by
    rw [z11, z00]
    exact hρ0
  have hTDu : IsUnit (u1 + u0) := by
    apply isUnit_of_residueSeven_ne_zero
    rw [map_add, hru1, hru0]
    decide
  have hL := ZMod.mul_inv_of_unit _ hLu
  have hν := ZMod.mul_inv_of_unit _ hνu
  have e00 : (u1 + u0)⁻¹ * (2 * u1 - (u1 + u0)) =
      (1 + 7 ^ p * μ + lam') * (u1 + u0)⁻¹ * ρ * (μ * (1 + lam'))⁻¹ *
        ((1 + 7 ^ p * μ + lam')⁻¹ * (2 * (1 + 7 ^ p * μ) - (1 + 7 ^ p * μ + lam'))) := by
    linear_combination (u1 + u0)⁻¹ * hρ -
      (1 + 7 ^ p * μ + lam') * (1 + 7 ^ p * μ + lam')⁻¹ * (u1 + u0)⁻¹ * ρ *
        (μ * (1 + lam'))⁻¹ * Hd - (u1 + u0)⁻¹ * 7 ^ p * ρ * hL -
      (u1 + u0)⁻¹ * 7 ^ p * ρ * (1 + 7 ^ p * μ + lam') * (1 + 7 ^ p * μ + lam')⁻¹ * hν
  have e11 : (u1 + u0)⁻¹ * (2 * u0 - (u1 + u0)) =
      (1 + 7 ^ p * μ + lam') * (u1 + u0)⁻¹ * ρ * (μ * (1 + lam'))⁻¹ *
        ((1 + 7 ^ p * μ + lam')⁻¹ * (2 * lam' - (1 + 7 ^ p * μ + lam'))) := by
    linear_combination -((u1 + u0)⁻¹ * hρ) +
      (1 + 7 ^ p * μ + lam') * (1 + 7 ^ p * μ + lam')⁻¹ * (u1 + u0)⁻¹ * ρ *
        (μ * (1 + lam'))⁻¹ * Hd + (u1 + u0)⁻¹ * 7 ^ p * ρ * hL +
      (u1 + u0)⁻¹ * 7 ^ p * ρ * (1 + 7 ^ p * μ + lam') * (1 + 7 ^ p * μ + lam')⁻¹ * hν
  have hline : tracelessCoord a D = ((1 + 7 ^ p * μ + lam') * (u1 + u0)⁻¹ * ρ *
      (μ * (1 + lam'))⁻¹) • tracelessCoord a t := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [tracelessCoord, hD, htm] using e00
    · simp [tracelessCoord, hD, htm]
    · simp [tracelessCoord, hD, htm]
    · simpa [tracelessCoord, hD, htm] using e11
  obtain ⟨y, hy⟩ := exists_pow_tracelessCoord_eq_smul_of_mem_one a t ht1
    ((1 + 7 ^ p * μ + lam') * (u1 + u0)⁻¹ * ρ * (μ * (1 + lam'))⁻¹)
  have htyD : t ^ y = D := eq_of_tracelessCoord_eq a (t ^ y) D (Subgroup.pow_mem _ ht1 y) hD1
    (hy.trans hline.symm)
  have hDH : D ∈ H := htyD ▸ H.pow_mem ht y
  -- the lower-left entry of Z₁
  obtain ⟨B, hB⟩ : ∃ x : ZMod (7 ^ (a + 1)), x = μ * (1 + lam') *
      (-(1 + 7 ^ p * μ + lam') * (α + δ) + 7 ^ p * (α - δ) * (μ * (1 + lam'))) := ⟨_, rfl⟩
  have hd10 := two_mul_torusConj_entry_one_zero α γ δ α' γ' δ' (1 + 7 ^ p * μ) lam' e (α + δ)
    (α' + δ') (α - δ) X (7 ^ p) (μ * (1 + lam')) B rfl rfl rfl hX hB Hl Hd E0 E1 E3
  have h2TXu : IsUnit (2 * (α + δ) * X) := (h2.mul hTu).mul hXu
  have hci := ZMod.inv_mul_of_unit _ h2TXu
  obtain ⟨W, hW⟩ : ∃ x : ZMod (7 ^ (a + 1)),
      x = (2 * (α + δ) * X)⁻¹ * (w * (α' + δ') * (α + δ) * B) := ⟨_, rfl⟩
  have hz10W : c10 = 7 ^ (k + p) * W := by
    rw [hW]
    linear_combination (2 * (α + δ) * X)⁻¹ * hd10 - c10 * hci +
      (2 * (α + δ) * X)⁻¹ * (2 * (α + δ) * X) * z10 +
      (2 * (α + δ) * X)⁻¹ * 7 ^ p * (α' + δ') * (α + δ) * B * hgk
  have hU : IsUnit (W * u1) := by
    have hCu : IsUnit (-(1 + 7 ^ p * μ + lam') * (α + δ) + 7 ^ p * (α - δ) * (μ * (1 + lam'))) := by
      apply isUnit_of_residueSeven_ne_zero
      simp only [map_add, map_mul, map_neg, map_one, h7p, zero_mul, add_zero, hrl', hrα, hrδ]
      decide
    have hBu : IsUnit B := by
      rw [hB]
      exact hνu.mul hCu
    have hci' : IsUnit (2 * (α + δ) * X)⁻¹ := isUnit_iff_exists_inv.mpr ⟨_, hci⟩
    have hu1u : IsUnit u1 := isUnit_of_residueSeven_ne_zero a u1 (by rw [hru1]; decide)
    rw [hW]
    exact (hci'.mul (((isUnit_of_residueSeven_ne_zero a w hw).mul hT'u).mul hTu |>.mul
      hBu)).mul hu1u
  -- Z = Z₁ D = 1 + 7 ^ (k + p) W u1 E₂₁
  have e3 : c10 * u1 = 7 ^ (k + p) * (W * u1) := by linear_combination u1 * hz10W
  have e0 : u0 * u1 - 1 = 0 := by linear_combination hdZ
  have e4 : u1 * u0 - 1 = 0 := by linear_combination hdZ
  have hZm : ((Z1 * D : SL(2, ZMod (7 ^ (a + 1)))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) -
      1 =
      (7 : ZMod (7 ^ (a + 1))) ^ (k + p) • !![0, 0; W * u1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hD, hu0]
        using e0
    · simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hD, hz01]
    · simpa [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hD, hc10]
        using e3
    · simpa [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hD, hu1]
        using e4
  have hZK : Z1 * D ∈ congruenceKernel a (k + p) hkpa.le :=
    (mem_congruenceKernel_iff a (k + p) hkpa.le _).mpr ⟨_, hZm⟩
  have hdigZ := levelDigit_eq_of_sub_one_eq a (k + p) hkpa (Z1 * D) _ hZm
  have hmem : levelDigit a (k + p) (Z1 * D) ∈ gradedPiece a (k + p) H :=
    (mem_gradedPiece_iff a (k + p) hkpa.le H _).mpr ⟨Z1 * D, H.mul_mem hZ1H hDH, hZK, rfl⟩
  have h0 := hdig (k + p) (by omega) hle _ hmem
  rw [hdigZ] at h0
  have h0' : residueSeven a (W * u1) = 0 := by simpa using h0
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hU
  have h01 := congrArg (residueSeven a) hv
  rw [map_mul, h0', zero_mul, map_one] at h01
  exact absurd h01 (by decide)

/-- Lower-left depth on the congruence kernel of level 1: under the hypotheses of the core step,
7 ^ (q - p + 1) divides the lower-left entry of every g in H in the congruence kernel of
level 1. -/
theorem pow_dvd_val_lowerLeft_of_mem_one (a p q : ℕ) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hqa : q < a + 1) (H : Subgroup SL(2, ZMod (7 ^ (a + 1))))
    (hdig : ∀ j, 1 ≤ j → j ≤ q → ∀ X ∈ gradedPiece a j H, X 1 0 = 0)
    (t : SL(2, ZMod (7 ^ (a + 1)))) (ht : t ∈ H) (μ : ZMod (7 ^ (a + 1)))
    (hμ : residueSeven a μ ≠ 0)
    (ht00 : (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 = 1 + 7 ^ p * μ)
    (ht01 : (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 1 = 0)
    (ht10 : (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 0 = 0)
(g : SL(2, ZMod (7 ^ (a + 1)))) (hg : g ∈ H)
    (hg1 : g ∈ congruenceKernel a 1 (by omega)) :
    7 ^ (q - p + 1) ∣ ((g : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 0).val := by
  by_contra h
  obtain ⟨k, hk, w, hw, hgk⟩ := exists_eq_seven_pow_mul_of_not_dvd_val a _ _ h
  have := lt_add_of_lowerLeft_eq_seven_pow_mul a p q hp hqa H hdig t ht μ hμ ht00 ht01 ht10 g
    hg hg1 k w hw hgk
  omega

/-- Lower-left depth on H: under the hypotheses of the core step with 2 p ≤ q, 7 ^ (q - 2 p + 1)
divides the lower-left entry of every x in H whose lower-left entry is divisible by 7. The
lower-left entry of x t x⁻¹ is x₁₀ x₁₁ (λ - λ'). -/
theorem pow_dvd_val_lowerLeft_of_mem (a p q : ℕ) (hp : 1 ≤ p) (h2pq : 2 * p ≤ q)
    (hqa : q < a + 1) (H : Subgroup SL(2, ZMod (7 ^ (a + 1))))
    (hdig : ∀ j, 1 ≤ j → j ≤ q → ∀ X ∈ gradedPiece a j H, X 1 0 = 0)
    (t : SL(2, ZMod (7 ^ (a + 1)))) (ht : t ∈ H) (μ : ZMod (7 ^ (a + 1)))
    (hμ : residueSeven a μ ≠ 0)
    (ht00 : (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 = 1 + 7 ^ p * μ)
    (ht01 : (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 1 = 0)
    (ht10 : (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 0 = 0)
(x : SL(2, ZMod (7 ^ (a + 1)))) (hx : x ∈ H)
    (hx10 : residueSeven a ((x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 0) = 0) :
    7 ^ (q - 2 * p + 1) ∣ ((x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 0).val := by
  have n11 : (1 + 1 : ZMod 7) ≠ 0 := by decide
  have n01 : (0 : ZMod 7) ≠ 1 := by decide
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  by_contra h
  obtain ⟨k, hk, w, hw, hxk⟩ := exists_eq_seven_pow_mul_of_not_dvd_val a _ _ h
  obtain ⟨Hl, htp⟩ := mem_congruenceKernel_of_diagonal a p (by omega) t μ ht00 ht01 ht10
  have ht1 := mem_congruenceKernel_one_of_le a p hp (by omega) t htp
  have hN : (congruenceKernel a 1 (by omega)).Normal := by
    unfold congruenceKernel
    infer_instance
  have hy10 := coe_conj_torus_one_zero x t ht01 ht10
  rw [ht00] at hy10
  have hdx := Matrix.SpecialLinearGroup.det_coe x
  rw [Matrix.det_fin_two] at hdx
  have hr11 : residueSeven a ((x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1) ≠ 0 := by
    intro h0
    have h1 := congrArg (residueSeven a) hdx
    rw [map_sub, map_mul, map_mul, hx10, h0, mul_zero, mul_zero, sub_zero, map_one] at h1
    exact n01 h1
  have hrl' : residueSeven a ((t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1) = 1 := by
    have h1 := congrArg (residueSeven a) Hl
    rw [map_mul, map_add, map_one, map_mul, residueSeven_seven_pow a p hp, zero_mul, add_zero,
      one_mul] at h1
    exact h1
  have hw' : residueSeven a (w * (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1 *
      (μ * (1 + (t : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1))) ≠ 0 := by
    rw [map_mul, map_mul, map_mul, map_add, map_one, hrl']
    exact mul_ne_zero (mul_ne_zero hw hr11) (mul_ne_zero hμ n11)
  have := lt_add_of_lowerLeft_eq_seven_pow_mul a p q hp hqa H hdig t ht μ hμ ht00 ht01 ht10
    (x * t * x⁻¹) (H.mul_mem (H.mul_mem hx ht) (H.inv_mem hx)) (hN.conj_mem t ht1 x) (k + p)
    _ hw' (by
      rw [hy10, hxk]
      linear_combination
        (-(7 ^ k * w * (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1)) * Hl)
  omega

end DiagonalTorusDepth

end ZarembaSeven
