import G1AbsExact.Family.Checks

set_option autoImplicit false

/-!
# The strict LMI (7) and `X ⪰ 0` along the family

For `0 ≤ s ≤ 1` and `1/κ = 34/73 + η₀ s`:

* `hS_family`: `vᵀ (-L(s) - c s I) v ≥ 0` for every `v`, where `L(s)` is the matrix of (7) with
  `Π(s) = Π₀ + s Π₁`, `X(s) = X₀ + s X₁`. The matrix Lukács form gives
  `vᵀ(-L(s) - c s I)v = s Uᵀ A₁ U + (1 - s) Uᵀ A₀ U` with `U = (v, s v)` (coefficient identities
  `lukOK`, the cubic `lmi7_family`), and `A₀, A₁ ⪰ 0` (`a0OK`, `a1OK`).
* `hX_family`: `X(s) = (1 - s) X₀ + s (X₀ + X₁) ⪰ 0` (`x0OK`, `xeOK`).
-/

namespace G1AbsExact.Family

open Matrix G1AbsStability G1AbsStability.ExactPsd G1AbsExact.CertK0

/-! ### Reading computed products back -/

/-- `Aᵀ X B` computed by `tm` in reindexed coordinates is the matrix product. -/
theorem tm_eq {α β : Type*} [Fintype α] {m n : ℕ} (eα : Fin m ≃ α) (eβ : Fin n ≃ β)
    (A B : Matrix α β ℚ) (X : Matrix α α ℚ) (AF BF : Fin m → Fin n → ℚ)
    (XF : Fin m → Fin m → ℚ) (hA : ∀ a i, AF a i = A (eα a) (eβ i))
    (hB : ∀ a i, BF a i = B (eα a) (eβ i))
    (hX : ∀ a b, XF a b = X (eα a) (eα b)) (i j : Fin n) :
    tm AF XF BF i j = (Aᵀ * X * B) (eβ i) (eβ j) := by
  rw [tm, Matrix.mul_assoc, Matrix.mul_apply, ← eα.sum_comp, mulF_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mulF_apply, Matrix.mul_apply, ← eα.sum_comp, transpose_apply, hA]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by rw [hX, hB]

theorem phiSF_eq (a : Fin 10) (i : Fin 11) : phiSF a i = phiS (e10 a) (e11 i) := by
  rw [phiSF, memo2_eq]

theorem i0SF_eq (a : Fin 10) (i : Fin 11) : i0SF a i = i0S (e10 a) (e11 i) := by
  rw [i0SF, memo2_eq]

theorem omSF_eq (a : Fin 10) (i : Fin 11) : omSF a i = omegaS (e5 a) (e11 i) := by
  rw [omSF, memo2_eq]

theorem ePhiF_eq (a : Fin 10) (i : Fin 11) : ePhiF a i = ePhiQ (e10 a) (e11 i) := by
  rw [ePhiF, memo2_eq]

theorem eOmF_eq (a : Fin 10) (i : Fin 11) : eOmF a i = eOmQ (e5 a) (e11 i) := by
  rw [eOmF, memo2_eq]

theorem piF0_eq (a b : Fin 10) : piF0 a b = pi0Q (e5 a) (e5 b) := by simp [pi0Q]
theorem piF1_eq (a b : Fin 10) : piF1 a b = pi1Q (e5 a) (e5 b) := by simp [pi1Q]
theorem xF0_eq (a b : Fin 10) : xF0 a b = x0Q (e10 a) (e10 b) := by simp [x0Q]
theorem xF1_eq (a b : Fin 10) : xF1 a b = x1Q (e10 a) (e10 b) := by simp [x1Q]

/-- The computed coefficients are the entries of `coefL`. -/
theorem coefF_eq (d : Fin 4) (i j : Fin 11) :
    coefF d i j = coefL pi0Q pi1Q x0Q x1Q d (e11 i) (e11 j) := by
  have tPP := fun (X : Matrix (SIdx 4) (SIdx 4) ℚ) (XF : Fin 10 → Fin 10 → ℚ) hX =>
    tm_eq e10 e11 phiS phiS X phiSF phiSF XF phiSF_eq phiSF_eq hX
  have tII := fun (X : Matrix (SIdx 4) (SIdx 4) ℚ) (XF : Fin 10 → Fin 10 → ℚ) hX =>
    tm_eq e10 e11 i0S i0S X i0SF i0SF XF i0SF_eq i0SF_eq hX
  have tEP := fun (X : Matrix (SIdx 4) (SIdx 4) ℚ) (XF : Fin 10 → Fin 10 → ℚ) hX =>
    tm_eq e10 e11 ePhiQ phiS X ePhiF phiSF XF ePhiF_eq phiSF_eq hX
  have tPE := fun (X : Matrix (SIdx 4) (SIdx 4) ℚ) (XF : Fin 10 → Fin 10 → ℚ) hX =>
    tm_eq e10 e11 phiS ePhiQ X phiSF ePhiF XF phiSF_eq ePhiF_eq hX
  have tEE := fun (X : Matrix (SIdx 4) (SIdx 4) ℚ) (XF : Fin 10 → Fin 10 → ℚ) hX =>
    tm_eq e10 e11 ePhiQ ePhiQ X ePhiF ePhiF XF ePhiF_eq ePhiF_eq hX
  have tOO := fun (X : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℚ) (XF : Fin 10 → Fin 10 → ℚ) hX =>
    tm_eq e5 e11 omegaS omegaS X omSF omSF XF omSF_eq omSF_eq hX
  have tFO := fun (X : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℚ) (XF : Fin 10 → Fin 10 → ℚ) hX =>
    tm_eq e5 e11 eOmQ omegaS X eOmF omSF XF eOmF_eq omSF_eq hX
  have tOF := fun (X : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℚ) (XF : Fin 10 → Fin 10 → ℚ) hX =>
    tm_eq e5 e11 omegaS eOmQ X omSF eOmF XF omSF_eq eOmF_eq hX
  have tFF := fun (X : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℚ) (XF : Fin 10 → Fin 10 → ℚ) hX =>
    tm_eq e5 e11 eOmQ eOmQ X eOmF eOmF XF eOmF_eq eOmF_eq hX
  fin_cases d <;>
    simp only [coefF, coefL, memo2_eq, Matrix.add_apply, Matrix.sub_apply, tPP x0Q xF0 xF0_eq,
      tPP x1Q xF1 xF1_eq, tII x0Q xF0 xF0_eq, tII x1Q xF1 xF1_eq, tOO pi0Q piF0 piF0_eq,
      tOO pi1Q piF1 piF1_eq, tEP x0Q xF0 xF0_eq,
      tEP x1Q xF1 xF1_eq, tPE x0Q xF0 xF0_eq, tPE x1Q xF1 xF1_eq, tEE x0Q xF0 xF0_eq,
      tEE x1Q xF1 xF1_eq, tFO pi0Q piF0 piF0_eq, tFO pi1Q piF1 piF1_eq, tOF pi0Q piF0 piF0_eq,
      tOF pi1Q piF1 piF1_eq, tFF pi0Q piF0 piF0_eq, tFF pi1Q piF1 piF1_eq]

/-- The form of a cast rational matrix in the coordinates `e11`. -/
theorem vform_rc (M : Matrix (VIdx 4) (VIdx 4) ℚ) (v : VIdx 4 → ℝ) :
    vform (rc M) v = ∑ i, ∑ j, v (e11 i) * (M (e11 i) (e11 j) : ℝ) * v (e11 j) := by
  simp only [vform, dotProduct, mulVec, Matrix.map_apply]
  rw [← e11.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← e11.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The symmetric part has the same form. -/
theorem quad_symF {n : ℕ} (B : Fin n → Fin n → ℚ) (U : Fin n → ℝ) :
    ∑ i, ∑ j, U i * (symF B i j : ℝ) * U j = ∑ i, ∑ j, U i * (B i j : ℝ) * U j := by
  have hc : ∑ i, ∑ j, U i * (B j i : ℝ) * U j = ∑ i, ∑ j, U i * (B i j : ℝ) * U j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  calc ∑ i, ∑ j, U i * (symF B i j : ℝ) * U j
      = (∑ i, ∑ j, U i * (B i j : ℝ) * U j + ∑ i, ∑ j, U i * (B j i : ℝ) * U j) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [symF]
        push_cast
        ring
    _ = _ := by rw [hc]; ring

theorem quad_nonneg0 {n : ℕ} (B : Fin n → Fin n → ℚ) (h : psdCheck0 n (symF B) = true)
    (U : Fin n → ℝ) : 0 ≤ ∑ i, ∑ j, U i * (B i j : ℝ) * U j := by
  rw [← quad_symF]
  exact psdCheck0_sound n (symF B) (fun i j => by simp only [symF]; ring) h U

/-- The form of a `22 × 22` matrix on `U = (u, s u)`. -/
theorem quad22 (B : Fin 22 → Fin 22 → ℚ) (u : Fin 11 → ℝ) (s : ℝ) :
    ∑ p : Fin 22, ∑ q : Fin 22, Fin.append u (fun i => s * u i) p * (B p q : ℝ) *
        Fin.append u (fun i => s * u i) q =
      ∑ i, ∑ j, (u i * (B (Fin.castAdd 11 i) (Fin.castAdd 11 j) : ℝ) * u j +
        u i * (B (Fin.castAdd 11 i) (Fin.natAdd 11 j) : ℝ) * (s * u j) +
        s * u i * (B (Fin.natAdd 11 i) (Fin.castAdd 11 j) : ℝ) * u j +
        s * u i * (B (Fin.natAdd 11 i) (Fin.natAdd 11 j) : ℝ) * (s * u j)) := by
  change ∑ p : Fin (11 + 11), ∑ q : Fin (11 + 11), _ = _
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.sum_add_distrib]
  ring

/-- The four coefficient identities at one entry, over `ℝ`. -/
theorem luk_entry (i j : Fin 11) :
    -(coefF 0 i j : ℝ) = (a0F (Fin.castAdd 11 i) (Fin.castAdd 11 j) : ℝ) ∧
    -(coefF 1 i j : ℝ) - ((if i = j then cQ else 0 : ℚ) : ℝ) =
      (a1F (Fin.castAdd 11 i) (Fin.castAdd 11 j) : ℝ) +
        ((a0F (Fin.castAdd 11 i) (Fin.natAdd 11 j) : ℝ) +
          (a0F (Fin.natAdd 11 i) (Fin.castAdd 11 j) : ℝ)) -
        (a0F (Fin.castAdd 11 i) (Fin.castAdd 11 j) : ℝ) ∧
    -(coefF 2 i j : ℝ) =
      ((a1F (Fin.castAdd 11 i) (Fin.natAdd 11 j) : ℝ) +
          (a1F (Fin.natAdd 11 i) (Fin.castAdd 11 j) : ℝ)) +
        (a0F (Fin.natAdd 11 i) (Fin.natAdd 11 j) : ℝ) -
        ((a0F (Fin.castAdd 11 i) (Fin.natAdd 11 j) : ℝ) +
          (a0F (Fin.natAdd 11 i) (Fin.castAdd 11 j) : ℝ)) ∧
    -(coefF 3 i j : ℝ) =
      (a1F (Fin.natAdd 11 i) (Fin.natAdd 11 j) : ℝ) -
        (a0F (Fin.natAdd 11 i) (Fin.natAdd 11 j) : ℝ) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp lukOK_true i (List.mem_finRange i)) j
    (List.mem_finRange j)
  simp only [lukEntry, Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  refine ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- **(7) along the family.** -/
theorem hS_family {κ s : ℝ} (hκ : κ⁻¹ = 34 / 73 + (12 / 7811) * s) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (v : VIdx 4 → ℝ) :
    0 ≤ vform (-lmi7 4 κ (rc pi0Q + s • rc pi1Q) (rc x0Q + s • rc x1Q) -
      ((cQ : ℝ) * s) • (1 : Matrix (VIdx 4) (VIdx 4) ℝ)) v := by
  set u : Fin 11 → ℝ := fun i => v (e11 i) with hu
  have hA0 := quad_nonneg0 a0F a0OK_true (Fin.append u (fun i => s * u i))
  have hA1 := quad_nonneg0 a1F a1OK_true (Fin.append u (fun i => s * u i))
  rw [quad22] at hA0 hA1
  have hv : v ⬝ᵥ v = ∑ i, ∑ j, u i * ((if i = j then 1 else 0 : ℚ) : ℝ) * u j := by
    have hd : ∀ i, ∑ j, u i * ((if i = j then 1 else 0 : ℚ) : ℝ) * u j = u i * u i := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    rw [Finset.sum_congr rfl fun i _ => hd i]
    simp only [dotProduct, hu]
    exact (e11.sum_comp fun x => v x * v x).symm
  have hexp : vform (-lmi7 4 κ (rc pi0Q + s • rc pi1Q) (rc x0Q + s • rc x1Q) -
      ((cQ : ℝ) * s) • (1 : Matrix (VIdx 4) (VIdx 4) ℝ)) v =
      -(vform (rc (coefL pi0Q pi1Q x0Q x1Q 0)) v + s * vform (rc (coefL pi0Q pi1Q x0Q x1Q 1)) v +
        s ^ 2 * vform (rc (coefL pi0Q pi1Q x0Q x1Q 2)) v +
        s ^ 3 * vform (rc (coefL pi0Q pi1Q x0Q x1Q 3)) v) - (cQ : ℝ) * s * (v ⬝ᵥ v) := by
    rw [lmi7_family hκ]
    simp only [vform, sub_mulVec, neg_mulVec, add_mulVec, smul_mulVec, one_mulVec,
      dotProduct_sub, dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hexp, hv, vform_rc, vform_rc, vform_rc, vform_rc]
  simp only [← coefF_eq]
  have key : ∀ i j : Fin 11,
      -(u i * (coefF 0 i j : ℝ) * u j + s * (u i * (coefF 1 i j : ℝ) * u j) +
        s ^ 2 * (u i * (coefF 2 i j : ℝ) * u j) + s ^ 3 * (u i * (coefF 3 i j : ℝ) * u j)) -
        (cQ : ℝ) * s * (u i * ((if i = j then 1 else 0 : ℚ) : ℝ) * u j) =
      s * (u i * (a1F (Fin.castAdd 11 i) (Fin.castAdd 11 j) : ℝ) * u j +
        u i * (a1F (Fin.castAdd 11 i) (Fin.natAdd 11 j) : ℝ) * (s * u j) +
        s * u i * (a1F (Fin.natAdd 11 i) (Fin.castAdd 11 j) : ℝ) * u j +
        s * u i * (a1F (Fin.natAdd 11 i) (Fin.natAdd 11 j) : ℝ) * (s * u j)) +
      (1 - s) * (u i * (a0F (Fin.castAdd 11 i) (Fin.castAdd 11 j) : ℝ) * u j +
        u i * (a0F (Fin.castAdd 11 i) (Fin.natAdd 11 j) : ℝ) * (s * u j) +
        s * u i * (a0F (Fin.natAdd 11 i) (Fin.castAdd 11 j) : ℝ) * u j +
        s * u i * (a0F (Fin.natAdd 11 i) (Fin.natAdd 11 j) : ℝ) * (s * u j)) := by
    intro i j
    obtain ⟨h0, h1, h2, h3⟩ := luk_entry i j
    have hδ : ((if i = j then cQ else 0 : ℚ) : ℝ) =
        (cQ : ℝ) * ((if i = j then 1 else 0 : ℚ) : ℝ) := by
      split_ifs <;> simp
    rw [hδ] at h1
    linear_combination (u i * u j) * (h0 + s * h1 + s ^ 2 * h2 + s ^ 3 * h3)
  have hsum : -(∑ i, ∑ j, u i * (coefF 0 i j : ℝ) * u j +
        s * ∑ i, ∑ j, u i * (coefF 1 i j : ℝ) * u j +
        s ^ 2 * ∑ i, ∑ j, u i * (coefF 2 i j : ℝ) * u j +
        s ^ 3 * ∑ i, ∑ j, u i * (coefF 3 i j : ℝ) * u j) -
      (cQ : ℝ) * s * ∑ i, ∑ j, u i * ((if i = j then 1 else 0 : ℚ) : ℝ) * u j =
      ∑ i, ∑ j, (-(u i * (coefF 0 i j : ℝ) * u j + s * (u i * (coefF 1 i j : ℝ) * u j) +
        s ^ 2 * (u i * (coefF 2 i j : ℝ) * u j) + s ^ 3 * (u i * (coefF 3 i j : ℝ) * u j)) -
        (cQ : ℝ) * s * (u i * ((if i = j then 1 else 0 : ℚ) : ℝ) * u j)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      Finset.mul_sum]
  rw [hsum, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1s : 0 ≤ 1 - s := by linarith
  simp only [Finset.sum_add_distrib] at hA0 hA1
  exact add_nonneg (mul_nonneg hs0 hA1) (mul_nonneg h1s hA0)

/-- **`X(s) ⪰ 0` along the family.** -/
theorem hX_family {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (v : SIdx 4 → ℝ) :
    0 ≤ vform (rc x0Q + s • rc x1Q) v := by
  have h0 := vform_nonneg_of_check0 e10 x0Q xF0 xF0_eq x0OK_true v
  have he := vform_nonneg_of_check0 e10 (x0Q + x1Q) (fun i j => xF0 i j + xF1 i j)
    (fun i j => by simp [xF0_eq, xF1_eq]) xeOK_true v
  have hexp : vform (rc x0Q + s • rc x1Q) v =
      (1 - s) * (v ⬝ᵥ (rc x0Q) *ᵥ v) + s * (v ⬝ᵥ (rc (x0Q + x1Q)) *ᵥ v) := by
    simp only [vform, rc_add, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    ring
  rw [hexp]
  have h1s : 0 ≤ 1 - s := by linarith
  exact add_nonneg (mul_nonneg h1s h0) (mul_nonneg hs0 he)

end G1AbsExact.Family
