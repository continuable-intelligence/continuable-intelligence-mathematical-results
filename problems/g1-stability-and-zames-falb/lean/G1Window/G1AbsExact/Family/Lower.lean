import G1AbsExact.Family.All
import G1AbsExact.Family.Form

set_option autoImplicit false

/-!
# `RobustlyStable κ` for every `κ ∈ [107/50, 73/34)`: one family of certificates

The parameter is fixed by the law `1/κ = 34/73 + η₀ s`, `η₀ = 12/7811` (`s ∈ (0, 1]` exactly for
`κ ∈ [107/50, 73/34)`). At `s` the certificate of Corollary 1 of arXiv:2607.23599v1 with (9) is
`Π(s) = Π₀ + s Π₁`, `X(s) = X₀ + s X₁`, `ε = c s`, and for every representative `σ`
`K_σᵀ Π(s) K_σ = P(s) + Nn(s)` with `P(s) = (1 - s) P₀ + s Pₑ`, `Nn(s) = (1 - s) Nn₀ + s Nnₑ`:
* the strict LMI (7): `hS_family` (the matrix Lukács form);
* `X(s) ⪰ 0`: `hX_family`;
* (9): `P₀, Pₑ ⪰ 0` and `Nn₀, Nnₑ ≥ 0` are the kernel checks `fallCones_ok` at the two ends;
  convexity gives every `s ∈ [0, 1]` (`hcert_family`);
* the representatives are those of `CertK0` (`fsigma_eq`), so every sign pair is met (`hSpair5`).
No mesh in `κ`: one certificate, affine in the parameter, covers the interval.
-/

namespace G1AbsExact.Family

open Matrix G1AbsStability G1AbsStability.ExactPsd G1AbsExact.CertK0

/-- `Nn` on the gaps from a flat list. -/
def nnQP (nn : List ℕ) : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℚ :=
  fun x y => nnP nn (e5.symm x) (e5.symm y)

theorem nnQP_nonneg (nn : List ℕ) (a b : Fin 5 ⊕ Fin 5) : (0 : ℝ) ≤ rc (nnQP nn) a b := by
  simp only [rc, Matrix.map_apply, nnQP, nnP, ofN, Rat.mkRat_eq_div]
  split_ifs <;> positivity

theorem pcP_eq (l : List ℕ) (P : Fin 10 → Fin 10 → ℚ)
    (Pm : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℚ) (hP : ∀ a b, P a b = Pm (e5 a) (e5 b))
    (nn : List ℕ) (i j : Fin 10) :
    pcP l P nn i j = ((kQ l)ᵀ * Pm * kQ l - nnQP nn) (e5 i) (e5 j) := by
  rw [pcP, Matrix.sub_apply,
    tm_eq e5 e5 (kQ l) (kQ l) Pm (kF l) (kF l) P (fun a b => by rw [kF, memo2_eq])
      (fun a b => by rw [kF, memo2_eq]) hP]
  simp [nnQP]

theorem piFe_eq (a b : Fin 10) : piFe a b = (pi0Q + pi1Q) (e5 a) (e5 b) := by
  rw [piFe, memo2_eq, Matrix.add_apply, piF0_eq, piF1_eq]

/-- The set of representatives of the family certificate. -/
def FS : Set (Equiv.Perm (Fin 6)) := {σ | permList σ ∈ fallCones.map Prod.fst}

/-- Its permutations are those of `CertK0` (two fixed lists compared by the kernel). -/
theorem fsigma_eq : fallCones.map Prod.fst = allCones.map Prod.fst := by decide +kernel

theorem hSpairF : ∀ σ, σ ∈ FS ∨ partner σ ∈ FS := by
  intro σ
  have h : FS = S5 := by
    ext τ
    change permList τ ∈ fallCones.map Prod.fst ↔ permList τ ∈ allCones.map Prod.fst
    rw [fsigma_eq]
  rw [h]
  exact hSpair5 σ

/-- **(9) along the family.** -/
theorem hcert_family {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∀ σ ∈ FS, ∃ P Nn : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ,
      (Kmat σ)ᵀ * (rc pi0Q + s • rc pi1Q) * Kmat σ = P + Nn ∧ (∀ w, 0 ≤ w ⬝ᵥ P *ᵥ w) ∧
        ∀ a b, 0 ≤ Nn a b := by
  intro σ hσ
  obtain ⟨⟨l, nn0, nne⟩, hc, hl⟩ := List.mem_map.mp hσ
  simp only at hl
  subst hl
  have hok : fconeOK (permList σ, nn0, nne) = true := List.all_eq_true.mp fallCones_ok _ hc
  simp only [fconeOK, Bool.and_eq_true, memo2_eq] at hok
  obtain ⟨h0, he⟩ := hok
  set K := kQ (permList σ)
  have hK : Kmat σ = rc K := (kQ_perm σ).symm
  set P0 := Kᵀ * pi0Q * K - nnQP nn0
  set Pe := Kᵀ * (pi0Q + pi1Q) * K - nnQP nne
  have hP0 := vform_nonneg_of_check0 e5 P0 (pcP (permList σ) piF0 nn0)
    (pcP_eq _ _ _ piF0_eq _) h0
  have hPe := vform_nonneg_of_check0 e5 Pe (pcP (permList σ) piFe nne)
    (pcP_eq _ _ _ piFe_eq _) he
  have h1s : 0 ≤ 1 - s := by linarith
  refine ⟨(1 - s) • rc P0 + s • rc Pe, (1 - s) • rc (nnQP nn0) + s • rc (nnQP nne), ?_, ?_, ?_⟩
  · rw [hK]
    simp only [P0, Pe, rc_add, rc_sub, rc_mul, rc_transpose, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul]
    module
  · intro w
    have e : w ⬝ᵥ ((1 - s) • rc P0 + s • rc Pe) *ᵥ w =
        (1 - s) * (w ⬝ᵥ rc P0 *ᵥ w) + s * (w ⬝ᵥ rc Pe *ᵥ w) := by
      simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [e]
    exact add_nonneg (mul_nonneg h1s (hP0 w)) (mul_nonneg hs0 (hPe w))
  · intro a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg h1s (nnQP_nonneg _ a b)) (mul_nonneg hs0 (nnQP_nonneg _ a b))

/-- The loop of `G₁` is robustly stable for every
`κ ∈ [107/50, 73/34)`. -/
theorem robustlyStable_family {κ : ℝ} (h1 : 107 / 50 ≤ κ) (h2 : κ < 73 / 34) :
    RobustlyStable κ := by
  have hκ0 : 0 < κ := by linarith
  set s : ℝ := (κ⁻¹ - 34 / 73) * (7811 / 12) with hs
  have hinv1 : κ⁻¹ ≤ 50 / 107 := by
    rw [inv_le_comm₀ hκ0 (by norm_num)]
    linarith [show ((50 / 107 : ℝ))⁻¹ = 107 / 50 by norm_num]
  have hinv2 : 34 / 73 < κ⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hκ0]
    linarith [show ((34 / 73 : ℝ))⁻¹ = 73 / 34 by norm_num]
  have hs0 : 0 < s := by rw [hs]; nlinarith
  have hs1 : s ≤ 1 := by rw [hs]; nlinarith
  have hlaw : κ⁻¹ = 34 / 73 + (12 / 7811) * s := by rw [hs]; ring
  have hc : (0 : ℝ) < cQ := by
    have := of_decide_eq_true cOK_true
    exact_mod_cast this
  refine robustlyStable_of_cert9 (M := 4) hκ0 (rc pi0Q + s • rc pi1Q) (rc x0Q + s • rc x1Q)
    (ε := (cQ : ℝ) * s) (mul_pos hc hs0) ?_ (hX_family hs0.le hs1) FS hSpairF
    (hcert_family hs0.le hs1)
  exact hS_of_vform κ _ _ _ (hS_family hlaw hs0.le hs1)

end G1AbsExact.Family
