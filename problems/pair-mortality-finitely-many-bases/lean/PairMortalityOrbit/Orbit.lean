import PairMortalityOrbit.Statement
import PairMortalityThree.Transfer

/-!
# The orbit form of the pairs `{diag(1, 1, ρ), pairB H}`

* `pairB_eq`, `plane_eq`: `pairB H = C L` and `L (pairA ρ)ᵏ C = D(1 - ρᵏ) H` (`member`).
* `mortal_iff_member`: through the copied transfer (`mortal_pair_iff`, CHHN Lemma 6 in rank
  two), the pair is mortal iff a nonempty product of members vanishes.
* `mortal_of_orbit`: a word `H ∏ (D(1 - ρʲ) H)` with zero upper-left entry gives the null product
  `D(0) H ∏ (D(1 - ρʲ) H) D(0) H` (no hypothesis on `H`).
* `orbit_of_row_zero`, `orbit_of_mortal`: for `det H ≠ 0` a null product is cut at its singular
  members (those with `ρᵏ = 1`); a segment between two of them has a zero upper-left entry.
-/

set_option autoImplicit false

namespace PairMortalityOrbit

open Matrix PairMortalityThree

/-- The column factor of `pairB H`. -/
def factorC (H : Matrix (Fin 2) (Fin 2) ℚ) : Matrix (Fin 3) (Fin 2) ℚ :=
  !![H 0 0, H 0 1; H 1 0, H 1 1; -H 1 0, -H 1 1]

/-- The row factor of `pairB H`. -/
def factorL : Matrix (Fin 2) (Fin 3) ℚ :=
  !![1, 0, 0; 0, 1, 1]

/-- A member of the plane family: `D(1 - ρᵏ) H`. -/
def member (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  diagStep (1 - ρ ^ k) * H

theorem pairB_eq (H : Matrix (Fin 2) (Fin 2) ℚ) : pairB H = factorC H * factorL := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairB, factorC, factorL, Matrix.mul_apply, Fin.sum_univ_two]

theorem pairA_pow (ρ : ℚ) (k : ℕ) : pairA ρ ^ k = !![1, 0, 0; 0, 1, 0; 0, 0, ρ ^ k] := by
  have h : pairA ρ = diagonal ![1, 1, ρ] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pairA, diagonal]
  rw [h, diagonal_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal]

theorem plane_eq (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ) (k : ℕ) :
    factorL * pairA ρ ^ k * factorC H = member ρ H k := by
  rw [pairA_pow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [factorL, factorC, member, diagStep, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    ring

theorem mortal_iff_member (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ) :
    Mortal ({pairA ρ, pairB H} : Set (Matrix (Fin 3) (Fin 3) ℚ)) ↔
      ∃ ks : List ℕ, ks ≠ [] ∧ (ks.map (member ρ H)).prod = 0 := by
  rw [pairB_eq, mortal_pair_iff, mortal_range_iff]
  simp only [plane_eq]

/-- `X D(0) Y` keeps only `X₁₁ Y₁ⱼ`. -/
theorem mul_diagStep_zero_mul_apply (X Y : Matrix (Fin 2) (Fin 2) ℚ) (c : Fin 2) :
    (X * (diagStep 0 * Y)) 0 c = X 0 0 * Y 0 c := by
  simp [diagStep, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]

theorem diagStep_zero_sandwich (X Y : Matrix (Fin 2) (Fin 2) ℚ) :
    diagStep 0 * X * (diagStep 0 * Y) = X 0 0 • (diagStep 0 * Y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagStep, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]

theorem member_zero (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ) : member ρ H 0 = diagStep 0 * H := by
  simp [member]

theorem mortal_of_orbit (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ) (h : orbitHitsZero ρ H) :
    Mortal ({pairA ρ, pairB H} : Set (Matrix (Fin 3) (Fin 3) ℚ)) := by
  obtain ⟨js, -, h0⟩ := h
  rw [mortal_iff_member]
  refine ⟨0 :: (js ++ [0]), by simp, ?_⟩
  have hm : (js.map fun j => diagStep (1 - ρ ^ j) * H) = js.map (member ρ H) := rfl
  rw [hm] at h0
  simp only [List.map_cons, List.map_append, List.prod_cons, List.prod_append, List.map_nil,
    List.prod_nil, Matrix.mul_one, member_zero]
  have h := diagStep_zero_sandwich (H * (js.map (member ρ H)).prod) H
  rw [h0, zero_smul] at h
  simpa only [Matrix.mul_assoc] using h

theorem det_member_prod (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ) (hH : H.det ≠ 0) :
    ∀ a : List ℕ, (∀ j ∈ a, 1 - ρ ^ j ≠ 0) → ((a.map (member ρ H)).prod).det ≠ 0 := by
  intro a
  induction a with
  | nil => simp
  | cons k a ih =>
    intro ha
    rw [List.map_cons, List.prod_cons, det_mul]
    refine mul_ne_zero ?_ (ih fun j hj => ha j (List.mem_cons_of_mem k hj))
    rw [member, det_mul]
    refine mul_ne_zero ?_ hH
    simpa [diagStep, det_fin_two] using ha k List.mem_cons_self

theorem orbit_of_row_zero (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ) (hH : H.det ≠ 0) :
    ∀ ks a : List ℕ, (∀ j ∈ a, 1 - ρ ^ j ≠ 0) →
      (∀ c, (H * (a.map (member ρ H)).prod * (ks.map (member ρ H)).prod) 0 c = 0) →
        orbitHitsZero ρ H := by
  intro ks
  induction ks with
  | nil =>
    intro a ha hrow
    exfalso
    have hdet : (H * (a.map (member ρ H)).prod).det ≠ 0 := by
      rw [det_mul]
      exact mul_ne_zero hH (det_member_prod ρ H hH a ha)
    apply hdet
    have h0 := hrow 0
    have h1 := hrow 1
    simp only [List.map_nil, List.prod_nil, Matrix.mul_one] at h0 h1
    rw [det_fin_two, h0, h1]
    ring
  | cons k ks ih =>
    intro a ha hrow
    by_cases hk : 1 - ρ ^ k = 0
    · set X := H * (a.map (member ρ H)).prod with hX
      have hrow' : ∀ c, X 0 0 * (H * (ks.map (member ρ H)).prod) 0 c = 0 := by
        intro c
        rw [← mul_diagStep_zero_mul_apply]
        have h := hrow c
        simp only [List.map_cons, List.prod_cons, member, hk] at h
        simpa only [Matrix.mul_assoc] using h
      by_cases h00 : X 0 0 = 0
      · refine ⟨a, fun j hj => ?_, h00⟩
        by_contra hj1
        have : j = 0 := by omega
        exact ha j hj (by simp [this])
      · refine ih [] (by simp) fun c => ?_
        have := hrow' c
        simp only [List.map_nil, List.prod_nil, Matrix.mul_one]
        exact (mul_eq_zero.1 this).resolve_left h00
    · refine ih (a ++ [k]) (fun j hj => ?_) fun c => ?_
      · rcases List.mem_append.1 hj with hj | hj
        · exact ha j hj
        · rw [List.mem_singleton.1 hj]; exact hk
      · have h := hrow c
        simpa only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, Matrix.mul_one, Matrix.mul_assoc] using h

theorem orbit_of_mortal (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ) (hH : H.det ≠ 0)
    (h : Mortal ({pairA ρ, pairB H} : Set (Matrix (Fin 3) (Fin 3) ℚ))) : orbitHitsZero ρ H := by
  obtain ⟨ks, -, h0⟩ := (mortal_iff_member ρ H).1 h
  refine orbit_of_row_zero ρ H hH ks [] (by simp) fun c => ?_
  simp [h0]

end PairMortalityOrbit
