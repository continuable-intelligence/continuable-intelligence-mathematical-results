import CptpBridgeFour.Support

/-!
# Congruences: PPT is kept under pre- and post-composition, entanglement breaking under
pre-composition
-/

set_option autoImplicit false

namespace CptpBridgeFour

open Matrix
open scoped ComplexOrder

/-- The congruence `X ↦ M X Mᴴ`. -/
def adMap (M : Mat) : Mat →ₗ[ℂ] Mat where
  toFun X := M * X * Mᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem adMap_apply (M X : Mat) : adMap M X = M * X * Mᴴ := rfl

theorem ad_single_apply (N : Mat) (i j a b : Fin 4) :
    (N * (Matrix.single i j (1 : ℂ) : Mat) * Nᴴ) a b = N a i * star (N b j) := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and]

theorem choi_comp_adMap (Φ : Mat →ₗ[ℂ] Mat) (N : Mat) (i k j l : Fin 4) :
    choi (Φ ∘ₗ adMap N) (i, k) (j, l) =
      ∑ a, ∑ b, N a i * star (N b j) * choi Φ (a, k) (b, l) := by
  rw [choi, Matrix.of_apply, LinearMap.comp_apply, adMap_apply, map_apply_choi]
  simp only [ad_single_apply]

theorem choi_adMap_comp (Φ : Mat →ₗ[ℂ] Mat) (B : Mat) (i k j l : Fin 4) :
    choi (adMap B ∘ₗ Φ) (i, k) (j, l) =
      ∑ c, ∑ d, B k c * choi Φ (i, c) (j, d) * star (B l d) := by
  simp only [choi, Matrix.of_apply, LinearMap.comp_apply, adMap_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem conj_apply (K Y : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) (x y : Fin 4 × Fin 4) :
    (K * Y * Kᴴ) x y = ∑ p, ∑ q, K x p * Y p q * star (K y q) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- `Nᵀ ⊗ 1`. -/
def liftIn (N : Mat) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  Matrix.of fun x y => if x.2 = y.2 then N y.1 x.1 else 0

/-- `1 ⊗ B`. -/
def liftOut (B : Mat) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then B x.2 y.2 else 0

theorem liftIn_conj_apply (N : Mat) (Y : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ)
    (i k j l : Fin 4) :
    (liftIn N * Y * (liftIn N)ᴴ) (i, k) (j, l) =
      ∑ a, ∑ b, N a i * star (N b j) * Y (a, k) (b, l) := by
  rw [conj_apply]
  simp only [liftIn, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    apply_ite (star : ℂ → ℂ), star_zero, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem liftOut_conj_apply (B : Mat) (Y : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ)
    (i k j l : Fin 4) :
    (liftOut B * Y * (liftOut B)ᴴ) (i, k) (j, l) =
      ∑ c, ∑ d, B k c * Y (i, c) (j, d) * star (B l d) := by
  rw [conj_apply]
  simp only [liftOut, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    apply_ite (star : ℂ → ℂ), star_zero, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- Pre-composition with a congruence keeps PPT. -/
theorem ppt_comp_adMap (Φ : Mat →ₗ[ℂ] Mat) (N : Mat) (h : IsPPT Φ) :
    IsPPT (Φ ∘ₗ adMap N) := by
  have e1 : choi (Φ ∘ₗ adMap N) = liftIn N * choi Φ * (liftIn N)ᴴ := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rw [choi_comp_adMap, liftIn_conj_apply]
  have e2 : partialTranspose (choi (Φ ∘ₗ adMap N)) =
      liftIn N * partialTranspose (choi Φ) * (liftIn N)ᴴ := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rw [liftIn_conj_apply]
    simp only [partialTranspose, Matrix.of_apply]
    exact choi_comp_adMap Φ N i l j k
  exact ⟨e1 ▸ h.1.mul_mul_conjTranspose_same _, e2 ▸ h.2.mul_mul_conjTranspose_same _⟩

/-- Post-composition with a congruence keeps PPT. -/
theorem ppt_adMap_comp (Φ : Mat →ₗ[ℂ] Mat) (B : Mat) (h : IsPPT Φ) :
    IsPPT (adMap B ∘ₗ Φ) := by
  have e1 : choi (adMap B ∘ₗ Φ) = liftOut B * choi Φ * (liftOut B)ᴴ := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rw [choi_adMap_comp, liftOut_conj_apply]
  have e2 : partialTranspose (choi (adMap B ∘ₗ Φ)) =
      liftOut (B.map star) * partialTranspose (choi Φ) * (liftOut (B.map star))ᴴ := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rw [liftOut_conj_apply]
    simp only [partialTranspose, Matrix.of_apply, Matrix.map_apply, star_star]
    rw [choi_adMap_comp, Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  exact ⟨e1 ▸ h.1.mul_mul_conjTranspose_same _, e2 ▸ h.2.mul_mul_conjTranspose_same _⟩

/-- Pre-composition with any congruence keeps entanglement breaking: `v_r ↦ Mᵀ v_r`. -/
theorem eb_comp_adMap (T : Mat →ₗ[ℂ] Mat) (M : Mat) (h : EntanglementBreaking T) :
    EntanglementBreaking (T ∘ₗ adMap M) := by
  obtain ⟨n, v, w, hT⟩ := h
  refine ⟨n, fun r i => ∑ a, M a i * v r a, w, fun i k j l => ?_⟩
  rw [choi_comp_adMap]
  simp only [hT, star_mul, star_sum, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end CptpBridgeFour
