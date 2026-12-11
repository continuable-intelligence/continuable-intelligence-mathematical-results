import GaussianRidge.Rank
import GaussianRidge.Radial
import GaussianRidge.Density

set_option autoImplicit false

/-!
# The ridge inequality, chaos by chaos
-/

namespace GaussianRidge

open MeasureTheory Polynomial

variable {d : ℕ}

/-- Bessel's inequality in the form that is used. -/
theorem bessel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (E : H) (s : Finset ℕ)
    (T : ℕ → H) (β τ : ℕ → ℝ) (horth : ∀ m l, m ≠ l → inner ℝ (T m) (T l) = 0)
    (hT : ∀ m, inner ℝ (T m) (T m) = τ m) (hE : ∀ m, inner ℝ E (T m) = β m * τ m) :
    ∑ m ∈ s, β m ^ 2 * τ m ≤ inner ℝ E E := by
  set Y : H := ∑ m ∈ s, β m • T m with hY
  have h1 : inner ℝ E Y = ∑ m ∈ s, β m ^ 2 * τ m := by
    rw [hY, inner_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [real_inner_smul_right, hE]; ring
  have h2 : inner ℝ Y Y = ∑ m ∈ s, β m ^ 2 * τ m := by
    conv_lhs => rw [hY, sum_inner]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [inner_sum, Finset.sum_eq_single m]
    · rw [real_inner_smul_left, real_inner_smul_right, hT]; ring
    · intro l _ hl
      rw [real_inner_smul_left, real_inner_smul_right, horth m l hl.symm]; ring
    · exact fun h => absurd hm h
  have h3 : 0 ≤ inner ℝ (E - Y) (E - Y) := real_inner_self_nonneg
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm E Y, h1, h2] at h3
  linarith

theorem integral_her_mul_her {n k : ℕ} (h : n ≠ k) {v : Space d}
    (hv : ‖v‖ = 1) :
    ∫ x, (her n).eval (inner ℝ v x) * (her k).eval (inner ℝ v x) ∂gauss d = 0 := by
  have h1 := integral_inner hv (her n * her k)
  simp only [eval_mul] at h1
  rw [h1]
  rcases lt_or_gt_of_ne h with h | h
  · rw [← integral_her_mul_of_lt (n := k) (q := her n)]
    · congr 1 with s; ring
    · rw [degree_eq_natDegree (her_monic n).ne_zero, natDegree_her]; exact_mod_cast h
  · refine integral_her_mul_of_lt ?_
    rw [degree_eq_natDegree (her_monic k).ne_zero, natDegree_her]; exact_mod_cast h

theorem integral_her_sq' {v : Space d} (hv : ‖v‖ = 1) (n : ℕ) :
    ∫ x, (her n).eval (inner ℝ v x) * (her n).eval (inner ℝ v x) ∂gauss d = n.factorial := by
  have h1 := integral_inner hv (her n * her n)
  simp only [eval_mul] at h1
  rw [h1, integral_her_sq]

/-- The Hermite coefficient of a radial function, not normalised. -/
noncomputable def coef (d : ℕ) (φ : ℝ → ℝ) (m : ℕ) : ℝ :=
  ∫ x : Space d, φ ‖x‖ * (rad d m).eval (‖x‖ ^ 2) ∂gauss d

theorem integral_rad_sq (hd : 1 ≤ d) (m : ℕ) :
    ∫ x : Space d, (rad d m).eval (‖x‖ ^ 2) * (rad d m).eval (‖x‖ ^ 2) ∂gauss d =
      sphereMoment d m * (2 * m).factorial := by
  set v : Space d := EuclideanSpace.single ⟨0, hd⟩ 1 with hvd
  have hv : ‖v‖ = 1 := by simp [hvd]
  have h1 := integral_radial_her hd (φ := fun r => (rad d m).eval (r ^ 2))
    (memLp_radial_poly _) hv m
  have h2 := integral_ridge_rad hd hv m (g := fun s => (her (2 * m)).eval s) (memLp_ridge_poly v _)
  rw [integral_her_sq' hv] at h2
  rw [← h1, ← h2]
  congr 1 with x; ring

/-- The ridge inequality for unit directions, chaos by chaos. -/
theorem energy_le (hd : 1 ≤ d) {φ : ℝ → ℝ} (hφ : MemLp (fun x : Space d => φ ‖x‖) 2 (gauss d))
    {r : ℕ} {v : Fin r → Space d} (hv : ∀ j, ‖v j‖ = 1) {g : Fin r → ℝ → ℝ}
    (hg : ∀ j, MemLp (fun x => g j (inner ℝ (v j) x)) 2 (gauss d)) (s : Finset ℕ) :
    ∑ m ∈ s, max 0 (1 - r * sphereMoment d m) *
        (coef d φ m ^ 2 / (sphereMoment d m * (2 * m).factorial)) ≤
      ∫ x, (φ ‖x‖ - ∑ j, g j (inner ℝ (v j) x)) ^ 2 ∂gauss d := by
  have hK := sphereMoment_pos hd
  have hh : ∀ m : ℕ, (0 : ℝ) < (2 * m).factorial := fun m => by positivity
  have hG : ∀ m, MemLp (fun x : Space d => (rad d m).eval (‖x‖ ^ 2)) 2 (gauss d) :=
    fun m => memLp_radial_poly _
  have hΦ : ∀ n j, MemLp (fun x : Space d => (her n).eval (inner ℝ (v j) x)) 2 (gauss d) :=
    fun n j => memLp_ridge_poly _ _
  set G : ℕ → Lp ℝ 2 (gauss d) := fun m => (hG m).toLp _ with hGd
  set Φ : ℕ → Fin r → Lp ℝ 2 (gauss d) := fun n j => (hΦ n j).toLp _ with hΦd
  have iΦΦ : ∀ n i j, inner ℝ (Φ n i) (Φ n j) = n.factorial * inner ℝ (v i) (v j) ^ n := by
    intro n i j
    rw [hΦd, inner_toLp, integral_ridge_her (hv j) (hv i) n
      (g := fun s => (her n).eval s) (hΦ n i), integral_her_sq' (hv i), real_inner_comm]
    ring
  have iΦΦ0 : ∀ n k i j, n ≠ k → inner ℝ (Φ n i) (Φ k j) = 0 := by
    intro n k i j h
    rw [hΦd, inner_toLp, integral_ridge_her (hv j) (hv i) k
      (g := fun s => (her n).eval s) (hΦ n i), integral_her_mul_her h (hv i), mul_zero]
  have iΦG : ∀ m j, inner ℝ (Φ (2 * m) j) (G m) = sphereMoment d m * (2 * m).factorial := by
    intro m j
    rw [hΦd, hGd, inner_toLp, integral_ridge_rad hd (hv j) m
      (g := fun s => (her (2 * m)).eval s) (hΦ _ j), integral_her_sq' (hv j)]
  have iΦG0 : ∀ m l j, m ≠ l → inner ℝ (Φ (2 * m) j) (G l) = 0 := by
    intro m l j h
    rw [hΦd, hGd, inner_toLp, integral_ridge_rad hd (hv j) l
      (g := fun s => (her (2 * m)).eval s) (hΦ _ j),
      integral_her_mul_her (by omega) (hv j), mul_zero]
  have iGG : ∀ m, inner ℝ (G m) (G m) = sphereMoment d m * (2 * m).factorial := fun m => by
    rw [hGd, inner_toLp, integral_rad_sq hd]
  have iGG0 : ∀ m l, m < l → inner ℝ (G m) (G l) = 0 := fun m l h => by
    rw [hGd, inner_toLp]
    refine integral_poly_rad hd ?_
    exact (degree_le_of_natDegree_le (natDegree_rad_le d m)).trans_lt (by exact_mod_cast h)
  have hpart : ∀ m, ∃ a : Fin r → ℝ,
      (∀ j, inner ℝ (Φ (2 * m) j) (G m - ∑ i, a i • Φ (2 * m) i) = 0) ∧
      inner ℝ (G m - ∑ i, a i • Φ (2 * m) i) (G m - ∑ i, a i • Φ (2 * m) i) =
        sphereMoment d m * (2 * m).factorial * (1 - ∑ i, a i) ∧
      1 - r * sphereMoment d m ≤ 1 - ∑ i, a i ∧ 0 ≤ 1 - ∑ i, a i := by
    intro m
    have hB : ((m.factorial : ℝ)⁻¹ • Matrix.gram ℝ (Φ m)).PosSemidef :=
      (Matrix.posSemidef_gram ℝ (Φ m)).smul (by positivity)
    have hBe : ∀ i j, ((m.factorial : ℝ)⁻¹ • Matrix.gram ℝ (Φ m)) i j =
        inner ℝ (v i) (v j) ^ m := fun i j => by
      rw [Matrix.smul_apply, Matrix.gram_apply, iΦΦ, smul_eq_mul, inv_mul_cancel_left₀]
      positivity
    refine exists_orthogonal_part (G m) (Φ (2 * m)) (hh m) (hK m) (iGG m) (iΦG m) hB
      (fun i => ?_) fun i j => ?_
    · rw [hBe, real_inner_self_eq_norm_sq, hv]; simp
    · rw [hBe, iΦΦ, ← pow_mul, mul_comm m 2]
  choose a ha1 ha2 ha3 ha4 using hpart
  let T : ℕ → Lp ℝ 2 (gauss d) := fun m => G m - ∑ i, a m i • Φ (2 * m) i
  have hT : ∀ m, T m = G m - ∑ i, a m i • Φ (2 * m) i := fun _ => rfl
  have iΦT0 : ∀ m l j, m ≠ l → inner ℝ (Φ (2 * m) j) (T l) = 0 := fun m l j h => by
    rw [hT, inner_sub_right, iΦG0 m l j h, inner_sum, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [real_inner_smul_right, iΦΦ0 _ _ _ _ (by omega), mul_zero]
  have horth : ∀ m l, m ≠ l → inner ℝ (T m) (T l) = 0 := by
    have hlt : ∀ m l, m < l → inner ℝ (T m) (T l) = 0 := fun m l h => by
      have h1 : inner ℝ (T m) (T l) = inner ℝ (G m) (T l) := by
        conv_lhs => rw [hT]
        rw [inner_sub_left, sum_inner, sub_eq_self]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [real_inner_smul_left]
        erw [iΦT0 m l i h.ne]
        rw [mul_zero]
      rw [h1, hT, inner_sub_right, iGG0 m l h, inner_sum, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [real_inner_smul_right, real_inner_comm, iΦG0 l m i h.ne', mul_zero]
    intro m l h
    rcases lt_or_gt_of_ne h with h | h
    · exact hlt m l h
    · rw [real_inner_comm]; exact hlt l m h
  have hE : MemLp (fun x => φ ‖x‖ - ∑ j, g j (inner ℝ (v j) x)) 2 (gauss d) :=
    hφ.sub (memLp_finsetSum _ fun j _ => hg j)
  -- the pairing with a fixed square integrable function
  have hpair : ∀ (f : Space d → ℝ) (hf : MemLp f 2 (gauss d)) m, inner ℝ (hf.toLp f) (T m) =
      ∫ x, f x * (rad d m).eval (‖x‖ ^ 2) ∂gauss d -
        ∑ i, a m i * ∫ x, f x * (her (2 * m)).eval (inner ℝ (v i) x) ∂gauss d := fun f hf m => by
    rw [hT, inner_sub_right, inner_sum]
    congr 1
    · exact inner_toLp hf (hG m)
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_right]
      congr 1
      exact inner_toLp hf (hΦ _ i)
  have hridge : ∀ j m, inner ℝ ((hg j).toLp _) (T m) = 0 := fun j m => by
    have h1 := ha1 m j
    rw [inner_sub_right, iΦG, inner_sum] at h1
    simp only [real_inner_smul_right, iΦΦ] at h1
    rw [hpair, integral_ridge_rad hd (hv j) m (hg j)]
    rw [Finset.sum_congr rfl fun i _ => congrArg (a m i * ·)
      (integral_ridge_her (hv i) (hv j) (2 * m) (hg j))]
    set c := ∫ x, g j (inner ℝ (v j) x) * (her (2 * m)).eval (inner ℝ (v j) x) ∂gauss d
    have h2 : (2 * m).factorial * (sphereMoment d m * c -
        ∑ i, a m i * (inner ℝ (v i) (v j) ^ (2 * m) * c)) = 0 := by
      calc _ = c * (sphereMoment d m * (2 * m).factorial -
            ∑ i, a m i * ((2 * m).factorial * inner ℝ (v j) (v i) ^ (2 * m))) := by
            rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [real_inner_comm]; ring
        _ = 0 := by rw [h1, mul_zero]
    exact (mul_eq_zero.1 h2).resolve_left (hh m).ne'
  have hsplit : ∀ p : Space d → ℝ, MemLp p 2 (gauss d) →
      ∫ x, (φ ‖x‖ - ∑ j, g j (inner ℝ (v j) x)) * p x ∂gauss d =
        ∫ x, φ ‖x‖ * p x ∂gauss d - ∑ j, ∫ x, g j (inner ℝ (v j) x) * p x ∂gauss d := by
    intro p hp
    simp only [sub_mul, Finset.sum_mul]
    rw [integral_sub (int_mul hφ hp) (integrable_finsetSum _ fun j _ => int_mul (hg j) hp),
      integral_finsetSum _ fun j _ => int_mul (hg j) hp]
  have hrad : ∀ m, inner ℝ (hE.toLp _) (T m) =
      coef d φ m / (sphereMoment d m * (2 * m).factorial) *
        (sphereMoment d m * (2 * m).factorial * (1 - ∑ i, a m i)) := fun m => by
    have h0 : sphereMoment d m * (2 * m).factorial ≠ 0 := (mul_pos (hK m) (hh m)).ne'
    have h1 : ∑ j, (∫ x, g j (inner ℝ (v j) x) * (rad d m).eval (‖x‖ ^ 2) ∂gauss d -
        ∑ i, a m i * ∫ x, g j (inner ℝ (v j) x) * (her (2 * m)).eval (inner ℝ (v i) x) ∂gauss d) =
        0 := Finset.sum_eq_zero fun j _ => (hpair _ (hg j) m).symm.trans (hridge j m)
    rw [Finset.sum_sub_distrib, Finset.sum_comm] at h1
    rw [← mul_assoc, div_mul_cancel₀ _ h0, hpair, hsplit _ (hG m)]
    simp only [hsplit _ (hΦ _ _), integral_radial_her hd hφ (hv _) m, mul_sub, Finset.mul_sum,
      Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have h2 : coef d φ m = ∫ x : Space d, φ ‖x‖ * (rad d m).eval (‖x‖ ^ 2) ∂gauss d := rfl
    rw [← h2]
    linarith
  have hb := bessel (hE.toLp _) s T
    (fun m => coef d φ m / (sphereMoment d m * (2 * m).factorial)) _ horth ha2 hrad
  rw [inner_toLp] at hb
  refine le_trans (Finset.sum_le_sum fun m _ => ?_) (hb.trans_eq (by congr 1 with x; ring))
  have h0 : 0 < sphereMoment d m * (2 * m).factorial := mul_pos (hK m) (hh m)
  have e : (coef d φ m / (sphereMoment d m * (2 * m).factorial)) ^ 2 *
      (sphereMoment d m * (2 * m).factorial * (1 - ∑ i, a m i)) =
      (1 - ∑ i, a m i) * (coef d φ m ^ 2 / (sphereMoment d m * (2 * m).factorial)) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (max_le (ha4 m) (ha3 m)) (by positivity)

end GaussianRidge
