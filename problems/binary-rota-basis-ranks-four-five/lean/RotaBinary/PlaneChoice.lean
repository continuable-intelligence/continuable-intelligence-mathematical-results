import RotaBinary.UFrame

/-!
# The shared-plane choice lemma

`exU`: for every basis `m` of `𝔽₂⁴` and every `y`, `y'` there is an ordering `ρ` of `m`
such that the first two vectors have independent `{2, 3}`-parts and the projections
`proj2 y (m (ρ 2))`,
`proj3 y' (m (ρ 3))` onto `U = span (e 0, e 1)` are independent. With `uFrame_good` this is the
choice of the third row on the one-shared-plane stratum of `R2' 3`.

Certificate (no listing of bases, of `y`, `y'`, or of orderings). Write
`X i j = d01 (proj2 y (m i)) (proj3 y' (m j))` and `D p q = d23 (m p) (m q)`; an ordering
`(p, q, i, j)` succeeds when `D p q * X i j ≠ 0`.

* If some `m i` lies in `U` (index `0` after reordering), the Laplace expansion of `det m` along
  the coordinate pairs `{0, 1}`, `{2, 3}` reads
  `det m = D 2 3 * X 0 1 - D 1 3 * X 0 2 + D 1 2 * X 0 3` (`det_eq_of_inU`): a nonzero
  determinant has a nonzero term.
* Otherwise the four `{2, 3}`-parts are nonzero vectors of `𝔽₂²`, two of them coincide
  (pigeonhole over the three nonzero vectors), say those of `m 0`, `m 1`. Then
  `det m = D 2 3 * (X 0 0 - X 1 0) + D 0 3 * (X 1 2 - X 0 2) + D 0 2 * (X 0 3 - X 1 3)`
  (`det_eq_of_pair`, the expansion of `det (m 1 - m 0, m 0, m 2, m 3)`), and three Cramer identities
  in `𝔽₂²` turn the failure of the nine orderings named in `exU_pair` into `(det m) ^ 2 = 0`.

The hypotheses `y 3 = 1`, `y' 2 = 1` of the stratum are not used: the choice exists for all
`y`, `y'`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- A quadruple of pairwise distinct indices is an injective vector. -/
theorem injective_vec4 (p q i j : Fin 4) (hpq : p ≠ q) (hpi : p ≠ i) (hpj : p ≠ j) (hqi : q ≠ i)
    (hqj : q ≠ j) (hij : i ≠ j) : Function.Injective ![p, q, i, j] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [eq_comm]

/-- If no ordering succeeds, every quadruple of distinct indices gives a zero product. -/
theorem exU_fail_mul (m : Fin 4 → Fin 4 → ZMod 2) (y y' : Fin 4 → ZMod 2)
    (H : ∀ ρ : Equiv.Perm (Fin 4),
      ¬ (d23 (m (ρ 0)) (m (ρ 1)) ≠ 0 ∧ d01 (proj2 y (m (ρ 2))) (proj3 y' (m (ρ 3))) ≠ 0))
    (p q i j : Fin 4) (hinj : Function.Injective ![p, q, i, j]) :
    d23 (m p) (m q) * d01 (proj2 y (m i)) (proj3 y' (m j)) = 0 := by
  set ρ : Equiv.Perm (Fin 4) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  have h0 : ρ 0 = p := rfl
  have h1 : ρ 1 = q := rfl
  have h2 : ρ 2 = i := rfl
  have h3 : ρ 3 = j := rfl
  by_contra hne
  exact H ρ ⟨by rw [h0, h1]; exact left_ne_zero_of_mul hne,
    by rw [h2, h3]; exact right_ne_zero_of_mul hne⟩

/-- Laplace expansion when `m 0` lies in `U`. -/
theorem det_eq_of_inU (m : Fin 4 → Fin 4 → ZMod 2) (y y' : Fin 4 → ZMod 2) (h2 : m 0 2 = 0)
    (h3 : m 0 3 = 0) :
    (Matrix.of m).det =
      d23 (m 2) (m 3) * d01 (proj2 y (m 0)) (proj3 y' (m 1)) -
        d23 (m 1) (m 3) * d01 (proj2 y (m 0)) (proj3 y' (m 2)) +
          d23 (m 1) (m 2) * d01 (proj2 y (m 0)) (proj3 y' (m 3)) := by
  rw [det_laplace_four]
  simp only [d01, d23, proj2, proj3, Matrix.cons_val_zero, Matrix.cons_val_one, h2, h3]
  ring

/-- Laplace expansion of `det (m 1 - m 0, m 0, m 2, m 3)` when `m 0`, `m 1` have the same
`{2, 3}`-part. -/
theorem det_eq_of_pair (m : Fin 4 → Fin 4 → ZMod 2) (y y' : Fin 4 → ZMod 2) (h2 : m 1 2 = m 0 2)
    (h3 : m 1 3 = m 0 3) :
    (Matrix.of m).det =
      d23 (m 2) (m 3) * (d01 (proj2 y (m 0)) (proj3 y' (m 0)) -
          d01 (proj2 y (m 1)) (proj3 y' (m 0))) +
        d23 (m 0) (m 3) * (d01 (proj2 y (m 1)) (proj3 y' (m 2)) -
          d01 (proj2 y (m 0)) (proj3 y' (m 2))) +
          d23 (m 0) (m 2) * (d01 (proj2 y (m 0)) (proj3 y' (m 3)) -
            d01 (proj2 y (m 1)) (proj3 y' (m 3))) := by
  rw [det_laplace_four]
  simp only [d01, d23, proj2, proj3, Matrix.cons_val_zero, Matrix.cons_val_one, h2, h3]
  ring

/-- Cramer's rule for the difference `proj3 y' w - proj2 y w`, which is linear in the
`{2, 3}`-part of `w`. -/
theorem cramer_delta (w0 w2 w3 y y' : Fin 4 → ZMod 2) :
    d23 w2 w3 * d01 (proj2 y w0) (proj3 y' w0) =
      d23 w0 w3 * (d01 (proj2 y w0) (proj3 y' w2) - d01 (proj2 y w0) (proj2 y w2)) -
        d23 w0 w2 * (d01 (proj2 y w0) (proj3 y' w3) - d01 (proj2 y w0) (proj2 y w3)) := by
  simp only [d01, d23, proj2, proj3, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Cramer's rule in the coordinates `0, 1`. -/
theorem cramer_two (c0 c1 a0 a2 : Fin 4 → ZMod 2) :
    d01 c0 c1 * d01 a0 a2 = d01 a2 c1 * d01 a0 c0 - d01 a2 c0 * d01 a0 c1 := by
  simp only [d01]
  ring

/-- Two vectors with the same `{2, 3}`-part: the minor of their `proj3`-images. -/
theorem d01_proj3_pair (m : Fin 4 → Fin 4 → ZMod 2) (y y' : Fin 4 → ZMod 2)
    (h2 : m 1 2 = m 0 2) (h3 : m 1 3 = m 0 3) :
    d01 (proj3 y' (m 0)) (proj3 y' (m 1)) =
      d01 (proj2 y (m 0)) (proj3 y' (m 0)) - d01 (proj2 y (m 1)) (proj3 y' (m 0)) := by
  simp only [d01, proj2, proj3, Matrix.cons_val_zero, Matrix.cons_val_one, h2, h3]
  ring

/-- Failure products for the quadruples of distinct indices. -/
theorem exU_fail (m : Fin 4 → Fin 4 → ZMod 2) (y y' : Fin 4 → ZMod 2)
    (H : ¬ ∃ ρ : Equiv.Perm (Fin 4),
      d23 (m (ρ 0)) (m (ρ 1)) ≠ 0 ∧ d01 (proj2 y (m (ρ 2))) (proj3 y' (m (ρ 3))) ≠ 0)
    (p q i j : Fin 4) (hpq : p ≠ q) (hpi : p ≠ i) (hpj : p ≠ j) (hqi : q ≠ i)
    (hqj : q ≠ j) (hij : i ≠ j) :
    d23 (m p) (m q) * d01 (proj2 y (m i)) (proj3 y' (m j)) = 0 :=
  exU_fail_mul m y y' (not_exists.1 H) p q i j (injective_vec4 p q i j hpq hpi hpj hqi hqj hij)

/-- **ExU when `m 0` lies in `U`.** -/
theorem exU_inU (m : Fin 4 → Fin 4 → ZMod 2) (y y' : Fin 4 → ZMod 2) (h2 : m 0 2 = 0)
    (h3 : m 0 3 = 0) (hm : (Matrix.of m).det ≠ 0) :
    ∃ ρ : Equiv.Perm (Fin 4),
      d23 (m (ρ 0)) (m (ρ 1)) ≠ 0 ∧ d01 (proj2 y (m (ρ 2))) (proj3 y' (m (ρ 3))) ≠ 0 := by
  by_contra H
  have f1 := exU_fail m y y' H 2 3 0 1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have f2 := exU_fail m y y' H 1 3 0 2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have f3 := exU_fail m y y' H 1 2 0 3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  exact hm (by rw [det_eq_of_inU m y y' h2 h3]; linear_combination f1 - f2 + f3)

/-- **ExU when `m 0`, `m 1` have the same `{2, 3}`-part.** -/
theorem exU_pair (m : Fin 4 → Fin 4 → ZMod 2) (y y' : Fin 4 → ZMod 2) (h2 : m 1 2 = m 0 2)
    (h3 : m 1 3 = m 0 3) (hm : (Matrix.of m).det ≠ 0) :
    ∃ ρ : Equiv.Perm (Fin 4),
      d23 (m (ρ 0)) (m (ρ 1)) ≠ 0 ∧ d01 (proj2 y (m (ρ 2))) (proj3 y' (m (ρ 3))) ≠ 0 := by
  by_contra H
  have hD13 : d23 (m 1) (m 3) = d23 (m 0) (m 3) := by simp only [d23, h2, h3]
  have hD12 : d23 (m 1) (m 2) = d23 (m 0) (m 2) := by simp only [d23, h2, h3]
  have f1 := exU_fail m y y' H 2 3 1 0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have f3 := exU_fail m y y' H 1 3 0 2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have f4 := exU_fail m y y' H 0 3 1 2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have f5 := exU_fail m y y' H 1 3 2 0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have f6 := exU_fail m y y' H 0 3 2 1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have f7 := exU_fail m y y' H 1 2 0 3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have f8 := exU_fail m y y' H 0 2 1 3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have f9 := exU_fail m y y' H 1 2 3 0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have f10 := exU_fail m y y' H 0 2 3 1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  rw [hD13] at f3 f5
  rw [hD12] at f7 f9
  have E := det_eq_of_pair m y y' h2 h3
  have T1 := cramer_delta (m 0) (m 2) (m 3) y y'
  have T2 := cramer_two (proj3 y' (m 0)) (proj3 y' (m 1)) (proj2 y (m 0)) (proj2 y (m 2))
  have T3 := cramer_two (proj3 y' (m 0)) (proj3 y' (m 1)) (proj2 y (m 0)) (proj2 y (m 3))
  have T4 := d01_proj3_pair m y y' h2 h3
  set D23 := d23 (m 2) (m 3)
  set D03 := d23 (m 0) (m 3)
  set D02 := d23 (m 0) (m 2)
  set X00 := d01 (proj2 y (m 0)) (proj3 y' (m 0))
  set X10 := d01 (proj2 y (m 1)) (proj3 y' (m 0))
  set X01 := d01 (proj2 y (m 0)) (proj3 y' (m 1))
  set C := d01 (proj3 y' (m 0)) (proj3 y' (m 1))
  set P2 := d01 (proj2 y (m 0)) (proj2 y (m 2))
  set P3 := d01 (proj2 y (m 0)) (proj2 y (m 3))
  have hdet : (Matrix.of m).det = D23 * X00 := by
    linear_combination E - f1 + f4 - f3 + f7 - f8
  have h5 : D23 * X00 = -(D03 * P2) + D02 * P3 := by linear_combination T1 + f3 - f7
  have h6 : C * (D23 * X00) = 0 := by
    linear_combination C * h5 - D03 * T2 + D02 * T3 - X00 * f6 + X01 * f5 + X00 * f10 - X01 * f9
  have h7 : D23 * X00 ^ 2 = 0 := by linear_combination h6 - D23 * X00 * T4 + X00 * f1
  have h8 : (Matrix.of m).det ^ 2 = 0 := by
    linear_combination ((Matrix.of m).det + D23 * X00) * hdet + D23 * h7
  exact hm (by simpa using h8)

/-- Reordering the rows keeps the determinant nonzero. -/
theorem det_comp_ne_zero (m : Fin 4 → Fin 4 → ZMod 2) (hm : (Matrix.of m).det ≠ 0)
    (τ : Equiv.Perm (Fin 4)) : (Matrix.of (m ∘ τ)).det ≠ 0 := by
  have h : Matrix.of (m ∘ τ) = (Matrix.of m).submatrix τ id := by
    ext i j
    rfl
  rw [h, Matrix.det_permute]
  refine mul_ne_zero ?_ hm
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]

/-- A permutation of `Fin 4` sending `0, 1` to two given distinct indices. -/
theorem exists_perm_zero_one (k l : Fin 4) (hkl : k ≠ l) :
    ∃ τ : Equiv.Perm (Fin 4), τ 0 = k ∧ τ 1 = l := by
  set σ := Equiv.swap (0 : Fin 4) k with hσ
  have hσk : σ k = 0 := by simp [hσ]
  have hl : σ l ≠ 0 := by
    intro h0
    exact hkl (σ.injective (by rw [h0, hσk]))
  refine ⟨σ * Equiv.swap 1 (σ l), ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (Ne.symm hl)]
    simp [hσ]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hσ, Equiv.swap_apply_self]

/-- ExU for every `y`, `y'`. -/
theorem exU_any (m : Fin 4 → Fin 4 → ZMod 2) (hm : (Matrix.of m).det ≠ 0)
    (y y' : Fin 4 → ZMod 2) :
    ∃ ρ : Equiv.Perm (Fin 4),
      d23 (m (ρ 0)) (m (ρ 1)) ≠ 0 ∧ d01 (proj2 y (m (ρ 2))) (proj3 y' (m (ρ 3))) ≠ 0 := by
  have lift : ∀ τ : Equiv.Perm (Fin 4), (∃ ρ : Equiv.Perm (Fin 4),
      d23 ((m ∘ τ) (ρ 0)) ((m ∘ τ) (ρ 1)) ≠ 0 ∧
        d01 (proj2 y ((m ∘ τ) (ρ 2))) (proj3 y' ((m ∘ τ) (ρ 3))) ≠ 0) →
      ∃ ρ : Equiv.Perm (Fin 4),
        d23 (m (ρ 0)) (m (ρ 1)) ≠ 0 ∧ d01 (proj2 y (m (ρ 2))) (proj3 y' (m (ρ 3))) ≠ 0 := by
    rintro τ ⟨ρ, hρ⟩
    exact ⟨τ * ρ, hρ⟩
  by_cases hz : ∃ i, m i 2 = 0 ∧ m i 3 = 0
  · obtain ⟨i, hi2, hi3⟩ := hz
    refine lift (Equiv.swap 0 i) (exU_inU _ y y' ?_ ?_ (det_comp_ne_zero m hm _))
    · simpa using hi2
    · simpa using hi3
  · push Not at hz
    let f : Fin 4 → {p : ZMod 2 × ZMod 2 // p ≠ 0} := fun k =>
      ⟨(m k 2, m k 3), fun h => hz k (congrArg Prod.fst h) (congrArg Prod.snd h)⟩
    have hcard : Fintype.card {p : ZMod 2 × ZMod 2 // p ≠ 0} < Fintype.card (Fin 4) := by
      simp [Fintype.card_subtype_compl]
    obtain ⟨k, l, hkl, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have h2 : m l 2 = m k 2 := (congrArg (fun p => p.1.1) hf).symm
    have h3 : m l 3 = m k 3 := (congrArg (fun p => p.1.2) hf).symm
    obtain ⟨τ, hτ0, hτ1⟩ := exists_perm_zero_one k l hkl
    refine lift τ (exU_pair _ y y' ?_ ?_ (det_comp_ne_zero m hm _))
    · simpa [hτ0, hτ1] using h2
    · simpa [hτ0, hτ1] using h3

/-- **ExU, the shared-plane choice lemma**. -/
theorem exU : ∀ m : Fin 4 → Fin 4 → ZMod 2, (Matrix.of m).det ≠ 0 →
    ∀ y y' : Fin 4 → ZMod 2, y 3 = 1 → y' 2 = 1 →
      ∃ ρ : Equiv.Perm (Fin 4),
        d23 (m (ρ 0)) (m (ρ 1)) ≠ 0 ∧ d01 (proj2 y (m (ρ 2))) (proj3 y' (m (ρ 3))) ≠ 0 :=
  fun m hm y y' _ _ => exU_any m hm y y'

end RotaBinary
