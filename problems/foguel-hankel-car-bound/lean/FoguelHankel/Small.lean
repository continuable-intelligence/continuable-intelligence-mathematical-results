import FoguelHankel.Sanity

set_option autoImplicit false

/-!
# Small parameters

The paragraph after `prop:dim`: for `B ≤ 2` and `L > 0`, and for `m ≤ 4`, the lower bounds of the
second and the fourth part of `Statement` are consequences of `IsSimilar.one_le`.
-/

namespace FoguelHankel

/-- `B/2 ≤ 1` for `B ≤ 2`. -/
theorem half_le_one : ∀ B : ℝ, B ≤ 2 → B / 2 ≤ 1 := fun B hB => by linarith

/-- `(√3/4) √(m+1) ≤ 1` for `m ≤ 4`: `3 (m+1) ≤ 15 ≤ 4²`. -/
theorem sqrt_three_mul_le_one : ∀ m : ℕ, m ≤ 4 → √3 / 4 * √((m : ℝ) + 1) ≤ 1 := fun m hm => by
  have hm' : (m : ℝ) ≤ 4 := by exact_mod_cast hm
  have h1 : √3 * √((m : ℝ) + 1) = √(3 * ((m : ℝ) + 1)) := (Real.sqrt_mul (by norm_num) _).symm
  have h2 : √(3 * ((m : ℝ) + 1)) ≤ √(4 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  rw [Real.sqrt_sq (by norm_num)] at h2
  have h3 : √3 / 4 * √((m : ℝ) + 1) = (√3 * √((m : ℝ) + 1)) / 4 := by ring
  rw [h3, h1]
  linarith

/-- For `L > 0` and a nonzero `H` the space `ℓ²_L(H) ⊕ ℓ²_L(H)` is nonzero. -/
theorem nontrivial_pair {L : ℕ∞} (hL : 0 < L) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] : Nontrivial (Pair L H) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨⟨WithLp.toLp 2 (lp.single 2 (⟨0, by exact_mod_cast hL⟩ : Idx L) v, 0), 0, fun h => hv ?_⟩⟩
  have h1 := congrArg (fun u : Pair L H => (WithLp.ofLp u).1 ⟨0, by exact_mod_cast hL⟩) h
  simpa [lp.single_apply_self] using h1

/-- `ℂ^D` is nonzero for nonempty `D`. -/
theorem nontrivial_euclidean (D : Type) [Nonempty D] : Nontrivial (EuclideanSpace ℂ D) := by
  classical
  obtain ⟨d⟩ := ‹Nonempty D›
  refine ⟨⟨EuclideanSpace.single d 1, 0, fun h => ?_⟩⟩
  have := congrArg (fun x : EuclideanSpace ℂ D => x d) h
  simp at this

/-- The paragraph after `prop:dim`, first half: for `B ≤ 2` and `L > 0` the conclusion of the second
part of `Statement` follows from `IsSimilar.one_le`, since `B/2 ≤ 1`. -/
theorem lower_via_one_le :
    ∀ (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (K : Finset ℕ)
      (c : ℕ → Matrix D D ℂ), IsCAR K c →
      ∀ (L : ℕ∞) (α : ℕ → ℂ), 0 < L → Fits L α → (∀ k, k ∉ K → α k = 0) → √(energy α) ≤ 2 →
        ∀ R : Pair L (EuclideanSpace ℂ D) →L[ℂ] Pair L (EuclideanSpace ℂ D),
          IsFoguelHankel (ops c) α R → ∀ κ : ℝ, IsSimilar R κ → √(energy α) / 2 ≤ κ := by
  intro D _ _ _ K c _ L α hL _ _ hB R _ κ hκ
  have := nontrivial_euclidean D
  have := nontrivial_pair hL (EuclideanSpace ℂ D)
  exact (half_le_one _ hB).trans hκ.one_le

/-- The paragraph after `prop:dim`, second half: for `m ≤ 4` the lower bound of the fourth part of
`Statement` follows from `IsSimilar.one_le`, for all coefficients, since `(√3/4) √(m+1) ≤ 1`. -/
theorem dyadic_lower_via_one_le :
    ∀ (m : ℕ), m ≤ 4 → ∀ (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (K : Finset ℕ)
      (c : ℕ → Matrix D D ℂ), IsCAR K c → K ⊆ Finset.range (2 ^ m) →
      ∀ L : ℕ∞, ((2 ^ m : ℕ) : ℕ∞) < L → dyadicSet m ⊆ K →
        ∀ α : ℕ → ℂ, (∀ k, k ∉ K → α k = 0) → TailLe α →
          ∀ R : Pair L (EuclideanSpace ℂ D) →L[ℂ] Pair L (EuclideanSpace ℂ D),
            IsFoguelHankel (ops c) α R → ∀ κ : ℝ, IsSimilar R κ → √3 / 4 * √(m + 1) ≤ κ := by
  intro m hm D _ _ _ K c _ _ L hL _ α _ _ R _ κ hκ
  have := nontrivial_euclidean D
  have := nontrivial_pair (lt_of_le_of_lt zero_le hL) (EuclideanSpace ℂ D)
  exact (sqrt_three_mul_le_one m hm).trans hκ.one_le

/-- The hypothesis of `half_le_one` is satisfiable. -/
theorem half_le_one_witness : ∃ B : ℝ, ∃ (_ : B ≤ 2), True := ⟨0, by norm_num, trivial⟩

/-- The hypothesis of `sqrt_three_mul_le_one` is satisfiable. -/
theorem sqrt_three_mul_le_one_witness : ∃ m : ℕ, ∃ (_ : m ≤ 4), True := ⟨0, by norm_num, trivial⟩

/-- The hypotheses of `lower_via_one_le` are satisfiable: CAR matrices with the indices `0, 1`,
infinite length and the dyadic coefficients, `B² = 3/2`. -/
theorem lower_via_one_le_witness :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D) (K : Finset ℕ)
      (c : ℕ → Matrix D D ℂ) (_ : IsCAR K c) (L : ℕ∞) (α : ℕ → ℂ) (_ : 0 < L) (_ : Fits L α)
      (_ : ∀ k, k ∉ K → α k = 0) (_ : √(energy α) ≤ 2)
      (R : Pair L (EuclideanSpace ℂ D) →L[ℂ] Pair L (EuclideanSpace ℂ D))
      (_ : IsFoguelHankel (ops c) α R) (κ : ℝ) (_ : IsSimilar R κ), True := by
  obtain ⟨c, hc⟩ := exists_car (dyadicSet 1)
  have hs := summable_of_support (dyadic_support 1)
  obtain ⟨⟨R, hR, -⟩, hsim⟩ := upper (L := ⊤) hc.isRow (fits_top (dyadic 1)) hs
  have hd : ∀ k, k ∉ dyadicSet 1 → dyadic 1 k = 0 := fun k hk => dyadic_notMem hk
  have hB : √(energy (dyadic 1)) ≤ 2 := by
    rw [energy_dyadic, show (2 : ℝ) = √(2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact ⟨_, _, _, inferInstance, _, c, hc, ⊤, dyadic 1, ENat.top_pos, fits_top _, hd, hB, R, hR, _,
    hsim R hR, trivial⟩

/-- The hypotheses of `dyadic_lower_via_one_le` are satisfiable: `m = 1`, CAR matrices with the
indices `0, 1`, infinite length and the dyadic coefficients. -/
theorem dyadic_lower_via_one_le_witness :
    ∃ (m : ℕ) (_ : m ≤ 4) (D : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D)
      (K : Finset ℕ) (c : ℕ → Matrix D D ℂ) (_ : IsCAR K c) (_ : K ⊆ Finset.range (2 ^ m))
      (L : ℕ∞) (_ : ((2 ^ m : ℕ) : ℕ∞) < L) (_ : dyadicSet m ⊆ K) (α : ℕ → ℂ)
      (_ : ∀ k, k ∉ K → α k = 0) (_ : TailLe α)
      (R : Pair L (EuclideanSpace ℂ D) →L[ℂ] Pair L (EuclideanSpace ℂ D))
      (_ : IsFoguelHankel (ops c) α R) (κ : ℝ) (_ : IsSimilar R κ), True := by
  obtain ⟨c, hc⟩ := exists_car (dyadicSet 1)
  have hs := summable_of_support (dyadic_support 1)
  obtain ⟨⟨R, hR, -⟩, hsim⟩ := upper (L := ⊤) hc.isRow (fits_top (dyadic 1)) hs
  have hd : ∀ k, k ∉ dyadicSet 1 → dyadic 1 k = 0 := fun k hk => dyadic_notMem hk
  have hK : dyadicSet 1 ⊆ Finset.range (2 ^ 1) := by decide
  exact ⟨1, by norm_num, _, _, _, inferInstance, _, c, hc, hK, ⊤, ENat.natCast_lt_top _, subset_rfl,
    dyadic 1, hd, tailLe_dyadic 1, R, hR, _, hsim R hR, trivial⟩

end FoguelHankel
