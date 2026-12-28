import HadwigerAndPlane.CapSectionPencil

set_option autoImplicit false

/-!
# The pencil law modulo `4` and a section of at most `21` points at `|P| = 144`

Let `ρ` be a ZMod 2-linear map of `W` with `ρ (ρ x) = ρ x + x`, `P` a cap of the projective space
of `W` over `F₄` and `k f = sectionCount ρ P f`.

* `sectionCount_pencil_add` (pencil law in functionals): for all functionals `g`, `h`,
  `k h + k (h + g) + k (h + g ∘ ρ) + k (h + (g + g ∘ ρ)) + k g = |P| + 4 t` with `t` the
  points of `P` on which `g` and `h` both vanish (with `ρ`); a point off the section of `g`
  is counted once, a point on it four times or not at all.
* `sum_residueWeight_nonneg`: if `|P| ≡ 0` and `k g ≡ 2 (mod 4)` for some `g`, the residue weight
  `3, 1, -1, 1` of `k f mod 4` has nonnegative sum over all functionals: the four values of each
  pencil sum to `2 (mod 4)`, and translation by `g`, `g ∘ ρ`, `g + g ∘ ρ` permutes the functionals.
* `residueWeight_le_cubic`: `255 (1 + w k) ≤ 2 (k - 22)(k - 38)(16 k - 609)` at every integer
  `k ≥ 22`, with equality at `22, 37, 38, 39`.
* `exists_sectionCount_le_twenty_one_of_card_eq`: at `|W| = 4096` every cap with `|P| = 144` has a
  section of a functional `f ≠ 0` with at most `21` points: otherwise a `22`-section exists
  (`CapSectionPencil`), the weight law holds, and the moments of degree `≤ 3` give
  `∑_(f ≠ 0) 2 (k - 22)(k - 38)(16 k - 609) = 667656 < 1043460 ≤ ∑_(f ≠ 0) 255 (1 + w k)`.
-/

namespace HadwigerAndPlane

open Finset

section SectionResidue

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- Pencil law in functionals: for all functionals `g`, `h`,
`k h + k (h + g) + k (h + g ∘ ρ) + k (h + (g + g ∘ ρ)) + k g = |P| + 4 t`. -/
theorem sectionCount_pencil_add (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (P : Finset W) (g h : Module.Dual (ZMod 2) W) :
    sectionCount ρ P h + sectionCount ρ P (h + g) + sectionCount ρ P (h + g ∘ₗ ρ) +
        sectionCount ρ P (h + (g + g ∘ₗ ρ)) + sectionCount ρ P g =
      P.card + 4 * (P.filter fun p => g p = 0 ∧ g (ρ p) = 0 ∧ h p = 0 ∧ h (ρ p) = 0).card := by
  have key : ∀ p ∈ P,
      ((if h p = 0 ∧ h (ρ p) = 0 then 1 else 0) +
        (if (h + g) p = 0 ∧ (h + g) (ρ p) = 0 then 1 else 0) +
        (if (h + g ∘ₗ ρ) p = 0 ∧ (h + g ∘ₗ ρ) (ρ p) = 0 then 1 else 0) +
        (if (h + (g + g ∘ₗ ρ)) p = 0 ∧ (h + (g + g ∘ₗ ρ)) (ρ p) = 0 then 1 else 0) +
        (if g p = 0 ∧ g (ρ p) = 0 then 1 else 0) : ℕ) =
      1 + 4 * (if g p = 0 ∧ g (ρ p) = 0 ∧ h p = 0 ∧ h (ρ p) = 0 then 1 else 0) := by
    intro p _
    have fin : ∀ a b u v : ZMod 2,
        ((if a = 0 ∧ b = 0 then 1 else 0) + (if a + u = 0 ∧ b + v = 0 then 1 else 0) +
          (if a + v = 0 ∧ b + (v + u) = 0 then 1 else 0) +
          (if a + (u + v) = 0 ∧ b + (v + (v + u)) = 0 then 1 else 0) +
          (if u = 0 ∧ v = 0 then 1 else 0) : ℕ) =
        1 + 4 * (if u = 0 ∧ v = 0 ∧ a = 0 ∧ b = 0 then 1 else 0) := by
      decide
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hρ p, map_add]
    exact fin (h p) (h (ρ p)) (g p) (g (ρ p))
  unfold sectionCount
  simp only [card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
    sum_congr rfl key, sum_add_distrib, ← mul_sum, card_eq_sum_ones]

/-- The weight `3, 1, -1, 1` of the residues `0, 1, 2, 3` modulo `4`. -/
def residueWeight (k : ℕ) : ℤ := if k % 4 = 0 then 3 else if k % 4 = 2 then -1 else 1

/-- Four residues with sum `2 (mod 4)` have nonnegative weight: at most `2 + c₀` of them are `2`. -/
theorem residueWeight_sum_nonneg_of_mod {k₁ k₂ k₃ k₄ : ℕ} (h : (k₁ + k₂ + k₃ + k₄) % 4 = 2) :
    0 ≤ residueWeight k₁ + residueWeight k₂ + residueWeight k₃ + residueWeight k₄ := by
  unfold residueWeight
  split_ifs <;> omega

/-- `255 (1 + w k) ≤ 2 (k - 22)(k - 38)(16 k - 609)` at every integer `k ≥ 22`. -/
theorem residueWeight_le_cubic {k : ℕ} (hk : 22 ≤ k) :
    255 * (1 + residueWeight k) ≤ 2 * ((k : ℤ) - 22) * ((k : ℤ) - 38) * (16 * (k : ℤ) - 609) := by
  unfold residueWeight
  split_ifs with h0 h2
  · rcases le_or_gt k 38 with hk' | hk'
    · have a1 : (24 : ℤ) ≤ k := by omega
      have a2 : (k : ℤ) ≤ 36 := by omega
      have A : (28 : ℤ) ≤ ((k : ℤ) - 22) * (38 - (k : ℤ)) := by
        nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2)]
      have B : (33 : ℤ) ≤ 609 - 16 * (k : ℤ) := by linarith
      nlinarith [mul_le_mul A B (by norm_num) (by linarith)]
    · have a1 : (40 : ℤ) ≤ k := by omega
      have A : (36 : ℤ) ≤ ((k : ℤ) - 22) * ((k : ℤ) - 38) := by
        nlinarith [mul_nonneg (sub_nonneg.2 a1) (by linarith : (0 : ℤ) ≤ (k : ℤ) - 20)]
      have B : (31 : ℤ) ≤ 16 * (k : ℤ) - 609 := by linarith
      nlinarith [mul_le_mul A B (by norm_num) (by linarith)]
  · rcases le_or_gt k 38 with hk' | hk'
    · have a1 : (22 : ℤ) ≤ k := by exact_mod_cast hk
      have a2 : (k : ℤ) ≤ 38 := by exact_mod_cast hk'
      have A : (0 : ℤ) ≤ ((k : ℤ) - 22) * (38 - (k : ℤ)) :=
        mul_nonneg (by linarith) (by linarith)
      have B : (0 : ℤ) ≤ 609 - 16 * (k : ℤ) := by linarith
      nlinarith [mul_nonneg A B]
    · have a1 : (42 : ℤ) ≤ k := by omega
      have A : (0 : ℤ) ≤ ((k : ℤ) - 22) * ((k : ℤ) - 38) :=
        mul_nonneg (by linarith) (by linarith)
      have B : (0 : ℤ) ≤ 16 * (k : ℤ) - 609 := by linarith
      nlinarith [mul_nonneg A B]
  · rcases le_or_gt k 38 with hk' | hk'
    · have a1 : (23 : ℤ) ≤ k := by omega
      have a2 : (k : ℤ) ≤ 37 := by omega
      have A : (15 : ℤ) ≤ ((k : ℤ) - 22) * (38 - (k : ℤ)) := by
        nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2)]
      have B : (17 : ℤ) ≤ 609 - 16 * (k : ℤ) := by linarith
      nlinarith [mul_le_mul A B (by norm_num) (by linarith)]
    · have a1 : (39 : ℤ) ≤ k := by omega
      have A : (17 : ℤ) ≤ ((k : ℤ) - 22) * ((k : ℤ) - 38) := by
        nlinarith [mul_nonneg (sub_nonneg.2 a1) (by linarith : (0 : ℤ) ≤ (k : ℤ) - 21)]
      have B : (15 : ℤ) ≤ 16 * (k : ℤ) - 609 := by linarith
      nlinarith [mul_le_mul A B (by norm_num) (by linarith)]

variable [Fintype W] [Fintype (Module.Dual (ZMod 2) W)]

omit [Fintype W] in
/-- Weight law: if `|P| ≡ 0` and `k g ≡ 2 (mod 4)`, then `∑_f w (k f) ≥ 0` over all functionals. -/
theorem sum_residueWeight_nonneg (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (P : Finset W) (hP : P.card % 4 = 0) (g : Module.Dual (ZMod 2) W)
    (hg : sectionCount ρ P g % 4 = 2) :
    0 ≤ ∑ f : Module.Dual (ZMod 2) W, residueWeight (sectionCount ρ P f) := by
  have hpt : ∀ h : Module.Dual (ZMod 2) W,
      0 ≤ residueWeight (sectionCount ρ P h) + residueWeight (sectionCount ρ P (h + g)) +
        residueWeight (sectionCount ρ P (h + g ∘ₗ ρ)) +
        residueWeight (sectionCount ρ P (h + (g + g ∘ₗ ρ))) := by
    intro h
    apply residueWeight_sum_nonneg_of_mod
    have := sectionCount_pencil_add ρ hρ P g h
    omega
  have ht : ∀ a : Module.Dual (ZMod 2) W,
      ∑ h : Module.Dual (ZMod 2) W, residueWeight (sectionCount ρ P (h + a)) =
        ∑ f : Module.Dual (ZMod 2) W, residueWeight (sectionCount ρ P f) :=
    fun a => Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
  have hs := sum_nonneg fun h (_ : h ∈ (univ : Finset (Module.Dual (ZMod 2) W))) => hpt h
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ht, ht, ht] at hs
  linarith

omit [Fintype (Module.Dual (ZMod 2) W)] in
/-- At `|W| = 4096` (the space of `PG(5, 4)`): every cap `P` with `|P| = 144` has a functional
`f ≠ 0` with `sectionCount ρ P f ≤ 21`. -/
theorem exists_sectionCount_le_twenty_one_of_card_eq (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hW : Fintype.card W = 4096) (hP : P.card = 144) :
    ∃ f : Module.Dual (ZMod 2) W, f ≠ 0 ∧ sectionCount ρ P f ≤ 21 := by
  have : Finite (Module.Dual (ZMod 2) W) :=
    Finite.of_injective (fun g : Module.Dual (ZMod 2) W => (g : W → ZMod 2))
      fun a b h => LinearMap.ext (congrFun h)
  let _ : Fintype (Module.Dual (ZMod 2) W) := Fintype.ofFinite _
  by_contra hno
  push Not at hno
  obtain ⟨g, hg0, hg⟩ :=
    exists_sectionCount_le_twenty_two ρ hρ hP0 hPdist hPcap hW (by omega) (by omega)
  have hg22 : sectionCount ρ P g = 22 := by
    have := hno g hg0
    omega
  have hWt := sum_residueWeight_nonneg ρ hρ P (by omega) g (by omega)
  set K : Module.Dual (ZMod 2) W → ℤ := fun f => (sectionCount ρ P f : ℤ) with hK
  have hK0 : K 0 = P.card := by
    simp only [hK, sectionCount, LinearMap.zero_apply, and_self, filter_true_of_mem,
      implies_true]
  have hx : (P.card : ℤ) = 144 := by exact_mod_cast hP
  have hW' : (Fintype.card W : ℤ) = 4096 := by exact_mod_cast hW
  have c0 : ∑ _f : Module.Dual (ZMod 2) W, (1 : ℤ) = Fintype.card W := by
    rw [sum_const, card_univ_dual, nsmul_eq_mul, mul_one]
  have c1 : 4 * ∑ f : Module.Dual (ZMod 2) W, K f = (P.card : ℤ) * Fintype.card W := by
    have := sum_sectionCount ρ hρ hP0
    have h := congrArg (fun n : ℕ => (n : ℤ)) this
    push_cast at h
    simp only [hK]
    linarith
  have c2 : 16 * ∑ f : Module.Dual (ZMod 2) W, K f * (K f - 1) =
      (P.card : ℤ) * (P.card - 1) * Fintype.card W := by
    have := sum_sectionCount_pair ρ hρ hP0 hPdist
    have h := congrArg (fun n : ℕ => (n : ℤ)) this
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at h
    rw [← cast_mul_sub_one P.card]
    simp only [hK, ← cast_mul_sub_one]
    push_cast at h ⊢
    linarith
  have c3 : 64 * ∑ f : Module.Dual (ZMod 2) W, K f * (K f - 1) * (K f - 2) =
      (P.card : ℤ) * (P.card - 1) * (P.card - 2) * Fintype.card W := by
    have := sum_sectionCount_triple ρ hρ hP0 hPdist hPcap
    have h := congrArg (fun n : ℕ => (n : ℤ)) this
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at h
    rw [← cast_mul_sub_one_mul_sub_two P.card]
    simp only [hK, ← cast_mul_sub_one_mul_sub_two]
    push_cast at h ⊢
    linarith
  rw [hx, hW'] at c1 c2 c3
  rw [hW'] at c0
  rw [hx] at hK0
  have hexp : ∑ f : Module.Dual (ZMod 2) W, 2 * (K f - 22) * (K f - 38) * (16 * K f - 609) =
      32 * ∑ f : Module.Dual (ZMod 2) W, K f * (K f - 1) * (K f - 2) -
        3042 * ∑ f : Module.Dual (ZMod 2) W, K f * (K f - 1) +
        96726 * ∑ f : Module.Dual (ZMod 2) W, K f -
        1018248 * ∑ _f : Module.Dual (ZMod 2) W, (1 : ℤ) := by
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib,
      ← sum_sub_distrib]
    exact sum_congr rfl fun f _ => by ring
  have e1 : ∑ f : Module.Dual (ZMod 2) W, 2 * (K f - 22) * (K f - 38) * (16 * K f - 609) =
      2 * (K 0 - 22) * (K 0 - 38) * (16 * K 0 - 609) +
        ∑ f ∈ univ.erase (0 : Module.Dual (ZMod 2) W),
          2 * (K f - 22) * (K f - 38) * (16 * K f - 609) :=
    (add_sum_erase _ _ (mem_univ _)).symm
  have hw0 : residueWeight (sectionCount ρ P 0) = 3 := by
    have h0 : sectionCount ρ P 0 = 144 := by
      have := hK0
      simp only [hK] at this
      exact_mod_cast this
    rw [h0]
    decide
  have e2 : ∑ f : Module.Dual (ZMod 2) W, 255 * (1 + residueWeight (sectionCount ρ P f)) =
      255 * (1 + residueWeight (sectionCount ρ P 0)) +
        ∑ f ∈ univ.erase (0 : Module.Dual (ZMod 2) W),
          255 * (1 + residueWeight (sectionCount ρ P f)) :=
    (add_sum_erase _ _ (mem_univ _)).symm
  have e3 : ∑ f : Module.Dual (ZMod 2) W, 255 * (1 + residueWeight (sectionCount ρ P f)) =
      255 * ∑ _f : Module.Dual (ZMod 2) W, (1 : ℤ) +
        255 * ∑ f : Module.Dual (ZMod 2) W, residueWeight (sectionCount ρ P f) := by
    rw [← mul_sum, sum_add_distrib, mul_add]
  have hle : ∑ f ∈ univ.erase (0 : Module.Dual (ZMod 2) W),
        255 * (1 + residueWeight (sectionCount ρ P f)) ≤
      ∑ f ∈ univ.erase (0 : Module.Dual (ZMod 2) W),
        2 * (K f - 22) * (K f - 38) * (16 * K f - 609) := by
    apply sum_le_sum
    intro f hf
    have h22 : 22 ≤ sectionCount ρ P f := hno f (mem_erase.1 hf).1
    exact residueWeight_le_cubic h22
  rw [hK0] at e1
  rw [hw0] at e2
  linarith

end SectionResidue

end HadwigerAndPlane
