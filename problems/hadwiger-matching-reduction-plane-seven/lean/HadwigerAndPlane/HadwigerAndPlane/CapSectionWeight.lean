import HadwigerAndPlane.CapSectionResidue

set_option autoImplicit false

/-!
# Weight certificates of the pencil law and the cap size `145`

Let `ρ` be a ZMod 2-linear map of `W` with `ρ (ρ x) = ρ x + x`, `P` a cap of the projective space
of `W` over `F₄` and `k f = sectionCount ρ P f`.

* `sum_weight_nonneg_of_pencil` (weight law): a weight `v` with nonnegative sum on every pencil
  `h, h + g, h + g ∘ ρ, h + (g + g ∘ ρ)` has nonnegative sum over all functionals.
* `exists_sectionCount_lt_of_weight` (certificate law): a weight law at `g`, a cubic
  `Φ k = α (k)₃ + β (k)₂ + γ k + δ` with `v ≤ Φ` at every `k f ≥ m`, `f ≠ 0`, and
  `|W| (α (x)₃ + 4 β (x)₂ + 16 γ x + 64 δ) < 64 (Φ x - v x)` at `x = |P|` give a functional
  `f ≠ 0` with `k f < m`: the moments of degree `≤ 3` give `∑_f Φ (k f)`, and
  `∑_(f ≠ 0) Φ ≥ ∑_(f ≠ 0) v ≥ - v x`.
* `residueWeightOne`: the weight `3` at the residue `1` modulo `4` and `-1` elsewhere;
  four residues off `3` with sum `3 (mod 4)` contain a `1`
  (`residueWeightOne_sum_nonneg_of_mod`), and `45 (1 + w k) ≤ 4 (k - 22)(k - 38)(k - 40)` at
  `k ≥ 22` off the residue `3` (`residueWeightOne_le_cubic`).
* `exists_sectionCount_le_twenty_one_of_card_eq_one_forty_five`: at `|W| = 4096` every cap
  with `|P| = 145` has a section of a functional `f ≠ 0` with at most `21` points. If a section
  has residue `3`, the pencils through it sum to `2 (mod 4)`, and the weight `3, 1, -1, 1` with
  `2 (k - 22)(k - 38)(16 k - 609)` gives `754290 < 1043970`; otherwise the pencils through a
  `22`-section sum to `3 (mod 4)` with residues in `{0, 1, 2}`, and `residueWeightOne` with
  `4 (k - 22)(k - 38)(k - 40)` gives `124860 < 184140`.
-/

namespace HadwigerAndPlane

open Finset

section SectionWeight

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- The weight `3` at the residue `1` modulo `4` and `-1` at the other residues. -/
def residueWeightOne (k : ℕ) : ℤ := if k % 4 = 1 then 3 else -1

/-- Four residues off `3` with sum `3 (mod 4)` contain a `1`, so their weight sum is `≥ 0`. -/
theorem residueWeightOne_sum_nonneg_of_mod {k₁ k₂ k₃ k₄ : ℕ}
    (h : (k₁ + k₂ + k₃ + k₄) % 4 = 3) (h₁ : k₁ % 4 ≠ 3) (h₂ : k₂ % 4 ≠ 3) (h₃ : k₃ % 4 ≠ 3)
    (h₄ : k₄ % 4 ≠ 3) :
    0 ≤ residueWeightOne k₁ + residueWeightOne k₂ + residueWeightOne k₃ +
      residueWeightOne k₄ := by
  unfold residueWeightOne
  split_ifs <;> omega

/-- `45 (1 + w k) ≤ 4 (k - 22)(k - 38)(k - 40)` at every integer `k ≥ 22` off the residue `3`,
with equality at `22, 37, 38, 40`. -/
theorem residueWeightOne_le_cubic {k : ℕ} (hk : 22 ≤ k) (h3 : k % 4 ≠ 3) :
    45 * (1 + residueWeightOne k) ≤
      4 * ((k : ℤ) - 22) * ((k : ℤ) - 38) * ((k : ℤ) - 40) := by
  unfold residueWeightOne
  split_ifs with h1
  · rcases le_or_gt k 37 with hk' | hk'
    · have a1 : (0 : ℤ) ≤ (k : ℤ) - 25 := by omega
      have a2 : (0 : ℤ) ≤ 37 - (k : ℤ) := by omega
      have a3 : (0 : ℤ) ≤ 38 - (k : ℤ) := by omega
      nlinarith [mul_nonneg (mul_nonneg a2 a3) a1]
    · have a1 : (0 : ℤ) ≤ (k : ℤ) - 41 := by omega
      nlinarith [mul_nonneg (mul_nonneg a1 a1) a1, mul_nonneg a1 a1]
  · rcases le_or_gt k 38 with hk' | hk'
    · have a1 : (0 : ℤ) ≤ (k : ℤ) - 22 := by omega
      have a2 : (0 : ℤ) ≤ 38 - (k : ℤ) := by omega
      have a3 : (0 : ℤ) ≤ 40 - (k : ℤ) := by omega
      nlinarith [mul_nonneg (mul_nonneg a1 a2) a3]
    · have a1 : (0 : ℤ) ≤ (k : ℤ) - 22 := by omega
      have a2 : (0 : ℤ) ≤ (k : ℤ) - 38 := by omega
      have a3 : (0 : ℤ) ≤ (k : ℤ) - 40 := by omega
      nlinarith [mul_nonneg (mul_nonneg a1 a2) a3]

variable [Fintype W] [Fintype (Module.Dual (ZMod 2) W)]

omit [Fintype W] in
/-- Weight law: a weight with nonnegative sum on every pencil `h + ⟨g⟩` has nonnegative sum over
all functionals; translation by `g`, `g ∘ ρ`, `g + g ∘ ρ` permutes the functionals. -/
theorem sum_weight_nonneg_of_pencil (ρ : W →ₗ[ZMod 2] W) (P : Finset W)
    (g : Module.Dual (ZMod 2) W) (v : ℕ → ℤ)
    (hv : ∀ h : Module.Dual (ZMod 2) W,
      0 ≤ v (sectionCount ρ P h) + v (sectionCount ρ P (h + g)) +
        v (sectionCount ρ P (h + g ∘ₗ ρ)) + v (sectionCount ρ P (h + (g + g ∘ₗ ρ)))) :
    0 ≤ ∑ f : Module.Dual (ZMod 2) W, v (sectionCount ρ P f) := by
  have ht : ∀ a : Module.Dual (ZMod 2) W,
      ∑ h : Module.Dual (ZMod 2) W, v (sectionCount ρ P (h + a)) =
        ∑ f : Module.Dual (ZMod 2) W, v (sectionCount ρ P f) :=
    fun a => Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
  have hs := sum_nonneg fun h (_ : h ∈ (univ : Finset (Module.Dual (ZMod 2) W))) => hv h
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ht, ht, ht] at hs
  linarith

omit [Fintype (Module.Dual (ZMod 2) W)] in
/-- Certificate law: a weight law at `g`, a cubic `Φ k = α (k)₃ + β (k)₂ + γ k + δ` with
`v (k f) ≤ Φ (k f)` at every `f ≠ 0` with `k f ≥ m`, and
`|W| (α (x)₃ + 4 β (x)₂ + 16 γ x + 64 δ) < 64 (Φ x - v x)` at `x = |P|` give a functional
`f ≠ 0` with `sectionCount ρ P f < m`. -/
theorem exists_sectionCount_lt_of_weight (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (g : Module.Dual (ZMod 2) W) (v Φ : ℕ → ℤ) (α β γ δ : ℤ) (m : ℕ)
    (hv : ∀ h : Module.Dual (ZMod 2) W,
      0 ≤ v (sectionCount ρ P h) + v (sectionCount ρ P (h + g)) +
        v (sectionCount ρ P (h + g ∘ₗ ρ)) + v (sectionCount ρ P (h + (g + g ∘ₗ ρ))))
    (hΦ : ∀ k : ℕ, Φ k = α * (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) +
      β * (k : ℤ) * ((k : ℤ) - 1) + γ * (k : ℤ) + δ)
    (hle : ∀ f : Module.Dual (ZMod 2) W, f ≠ 0 → m ≤ sectionCount ρ P f →
      v (sectionCount ρ P f) ≤ Φ (sectionCount ρ P f))
    (hnum : (Fintype.card W : ℤ) * (α * (P.card : ℤ) * ((P.card : ℤ) - 1) * ((P.card : ℤ) - 2) +
      4 * β * (P.card : ℤ) * ((P.card : ℤ) - 1) + 16 * γ * (P.card : ℤ) + 64 * δ) <
        64 * (Φ P.card - v P.card)) :
    ∃ f : Module.Dual (ZMod 2) W, f ≠ 0 ∧ sectionCount ρ P f < m := by
  have : Finite (Module.Dual (ZMod 2) W) :=
    Finite.of_injective (fun g : Module.Dual (ZMod 2) W => (g : W → ZMod 2))
      fun a b h => LinearMap.ext (congrFun h)
  let _ : Fintype (Module.Dual (ZMod 2) W) := Fintype.ofFinite _
  by_contra hno
  push Not at hno
  have hw := sum_weight_nonneg_of_pencil ρ P g v hv
  have hK0 : sectionCount ρ P 0 = P.card := by
    simp only [sectionCount, LinearMap.zero_apply, and_self, filter_true_of_mem, implies_true]
  have c0 : ∑ _f : Module.Dual (ZMod 2) W, (1 : ℤ) = Fintype.card W := by
    rw [sum_const, card_univ_dual, nsmul_eq_mul, mul_one]
  have c1 : 4 * ∑ f : Module.Dual (ZMod 2) W, (sectionCount ρ P f : ℤ) =
      (P.card : ℤ) * Fintype.card W := by
    have := sum_sectionCount ρ hρ hP0
    have h := congrArg (fun n : ℕ => (n : ℤ)) this
    push_cast at h
    linarith
  have c2 : 16 * ∑ f : Module.Dual (ZMod 2) W,
      (sectionCount ρ P f : ℤ) * ((sectionCount ρ P f : ℤ) - 1) =
      (P.card : ℤ) * ((P.card : ℤ) - 1) * Fintype.card W := by
    have := sum_sectionCount_pair ρ hρ hP0 hPdist
    have h := congrArg (fun n : ℕ => (n : ℤ)) this
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at h
    rw [← cast_mul_sub_one P.card]
    simp only [← cast_mul_sub_one]
    push_cast at h ⊢
    linarith
  have c3 : 64 * ∑ f : Module.Dual (ZMod 2) W,
      (sectionCount ρ P f : ℤ) * ((sectionCount ρ P f : ℤ) - 1) *
        ((sectionCount ρ P f : ℤ) - 2) =
      (P.card : ℤ) * ((P.card : ℤ) - 1) * ((P.card : ℤ) - 2) * Fintype.card W := by
    have := sum_sectionCount_triple ρ hρ hP0 hPdist hPcap
    have h := congrArg (fun n : ℕ => (n : ℤ)) this
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at h
    rw [← cast_mul_sub_one_mul_sub_two P.card]
    simp only [← cast_mul_sub_one_mul_sub_two]
    push_cast at h ⊢
    linarith
  have hexp : ∑ f : Module.Dual (ZMod 2) W, Φ (sectionCount ρ P f) =
      α * ∑ f : Module.Dual (ZMod 2) W, (sectionCount ρ P f : ℤ) *
        ((sectionCount ρ P f : ℤ) - 1) * ((sectionCount ρ P f : ℤ) - 2) +
      β * ∑ f : Module.Dual (ZMod 2) W,
        (sectionCount ρ P f : ℤ) * ((sectionCount ρ P f : ℤ) - 1) +
      γ * ∑ f : Module.Dual (ZMod 2) W, (sectionCount ρ P f : ℤ) +
      δ * ∑ _f : Module.Dual (ZMod 2) W, (1 : ℤ) := by
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun f _ => by rw [hΦ]; ring
  have key : 64 * ∑ f : Module.Dual (ZMod 2) W, Φ (sectionCount ρ P f) =
      (Fintype.card W : ℤ) * (α * (P.card : ℤ) * ((P.card : ℤ) - 1) * ((P.card : ℤ) - 2) +
        4 * β * (P.card : ℤ) * ((P.card : ℤ) - 1) + 16 * γ * (P.card : ℤ) + 64 * δ) := by
    rw [hexp]
    linear_combination α * c3 + 4 * β * c2 + 16 * γ * c1 + 64 * δ * c0
  have e1 : ∑ f : Module.Dual (ZMod 2) W, Φ (sectionCount ρ P f) =
      Φ (sectionCount ρ P 0) +
        ∑ f ∈ univ.erase (0 : Module.Dual (ZMod 2) W), Φ (sectionCount ρ P f) :=
    (add_sum_erase _ _ (mem_univ _)).symm
  have e2 : ∑ f : Module.Dual (ZMod 2) W, v (sectionCount ρ P f) =
      v (sectionCount ρ P 0) +
        ∑ f ∈ univ.erase (0 : Module.Dual (ZMod 2) W), v (sectionCount ρ P f) :=
    (add_sum_erase _ _ (mem_univ _)).symm
  have hle' : ∑ f ∈ univ.erase (0 : Module.Dual (ZMod 2) W), v (sectionCount ρ P f) ≤
      ∑ f ∈ univ.erase (0 : Module.Dual (ZMod 2) W), Φ (sectionCount ρ P f) :=
    sum_le_sum fun f hf => hle f (mem_erase.1 hf).1 (hno f (mem_erase.1 hf).1)
  rw [hK0] at e1 e2
  linarith

omit [Fintype (Module.Dual (ZMod 2) W)] in
/-- At `|W| = 4096` (the space of `PG(5, 4)`): every cap `P` with `|P| = 145` has a functional
`f ≠ 0` with `sectionCount ρ P f ≤ 21`. -/
theorem exists_sectionCount_le_twenty_one_of_card_eq_one_forty_five (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hW : Fintype.card W = 4096) (hP : P.card = 145) :
    ∃ f : Module.Dual (ZMod 2) W, f ≠ 0 ∧ sectionCount ρ P f ≤ 21 := by
  have : Finite (Module.Dual (ZMod 2) W) :=
    Finite.of_injective (fun g : Module.Dual (ZMod 2) W => (g : W → ZMod 2))
      fun a b h => LinearMap.ext (congrFun h)
  let _ : Fintype (Module.Dual (ZMod 2) W) := Fintype.ofFinite _
  by_contra hno
  push Not at hno
  have hK0 : sectionCount ρ P 0 = P.card := by
    simp only [sectionCount, LinearMap.zero_apply, and_self, filter_true_of_mem, implies_true]
  by_cases h3 : ∃ g : Module.Dual (ZMod 2) W, g ≠ 0 ∧ sectionCount ρ P g % 4 = 3
  · obtain ⟨g, -, hg⟩ := h3
    obtain ⟨f, hf, hlt⟩ := exists_sectionCount_lt_of_weight ρ hρ hP0 hPdist hPcap g
      (fun k => 255 * residueWeight k)
      (fun k => 2 * ((k : ℤ) - 22) * ((k : ℤ) - 38) * (16 * (k : ℤ) - 609) - 255)
      32 (-3042) 96726 (-1018503) 22
      (fun h => by
        have hp := sectionCount_pencil_add ρ hρ P g h
        have := residueWeight_sum_nonneg_of_mod (k₁ := sectionCount ρ P h)
          (k₂ := sectionCount ρ P (h + g)) (k₃ := sectionCount ρ P (h + g ∘ₗ ρ))
          (k₄ := sectionCount ρ P (h + (g + g ∘ₗ ρ))) (by omega)
        linarith)
      (fun k => by ring)
      (fun f _ hm => by
        have := residueWeight_le_cubic hm
        linarith)
      (by rw [hW, hP]; norm_num [residueWeight])
    have := hno f hf
    omega
  · push Not at h3
    obtain ⟨g, hg0, hg⟩ :=
      exists_sectionCount_le_twenty_two ρ hρ hP0 hPdist hPcap hW (by omega) (by omega)
    have hg22 : sectionCount ρ P g = 22 := by
      have := hno g hg0
      omega
    have hr : ∀ f : Module.Dual (ZMod 2) W, sectionCount ρ P f % 4 ≠ 3 := by
      intro f
      by_cases hf : f = 0
      · rw [hf, hK0, hP]
        omega
      · exact h3 f hf
    obtain ⟨f, hf, hlt⟩ := exists_sectionCount_lt_of_weight ρ hρ hP0 hPdist hPcap g
      (fun k => 45 * residueWeightOne k)
      (fun k => 4 * ((k : ℤ) - 22) * ((k : ℤ) - 38) * ((k : ℤ) - 40) - 45)
      4 (-388) 12548 (-133805) 22
      (fun h => by
        have hp := sectionCount_pencil_add ρ hρ P g h
        have := residueWeightOne_sum_nonneg_of_mod (k₁ := sectionCount ρ P h)
          (k₂ := sectionCount ρ P (h + g)) (k₃ := sectionCount ρ P (h + g ∘ₗ ρ))
          (k₄ := sectionCount ρ P (h + (g + g ∘ₗ ρ))) (by omega) (hr _) (hr _) (hr _) (hr _)
        linarith)
      (fun k => by ring)
      (fun f _ hm => by
        have := residueWeightOne_le_cubic hm (hr f)
        linarith)
      (by rw [hW, hP]; norm_num [residueWeightOne])
    have := hno f hf
    omega

end SectionWeight

end HadwigerAndPlane
