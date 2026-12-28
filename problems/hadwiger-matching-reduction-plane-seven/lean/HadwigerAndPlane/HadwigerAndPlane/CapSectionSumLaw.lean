import HadwigerAndPlane.CapSectionWeight

set_option autoImplicit false

/-!
# The exact pencil sum law and the residues of the sections of a cap of size 146

Let `ρ` be a ZMod 2-linear map of `W` with `ρ (ρ x) = ρ x + x`, `P` a cap of the projective space
of `W` over `F₄` and `k f = sectionCount ρ P f`. For a functional `g` let `P_g` be the points of
`P` on the hyperplane of `g` and `t h = sectionCount ρ P_g h`, the points of `P` on the
codimension-two space of `g` and `h`.

* `sectionCount_pencil_add_section` (exact pencil sum law): for all functionals `g`, `h`,
  `k h + k (h + g) + k (h + g ∘ ρ) + k (h + (g + g ∘ ρ)) + k g = |P| + 4 t h`.
* `sum_cubic_sectionCount`: `64 ∑_f Φ (k f) = |W| (α (x)₃ + 4 β (x)₂ + 16 γ x + 64 δ)` for a cubic
  `Φ` in falling factorials and `x = |P|`.
* `sum_pencil_section_le` (weight law with a cubic in `t`): if `ψ (t h)` is at most the weight sum
  of the pencil `h + ⟨g⟩` for every `h`, then
  `|W| (a (y)₃ + 4 b (y)₂ + 16 c y + 64 d) ≤ 256 ∑_f v (k f)` with `y = k g`: the moments of the
  cap `P_g`.
* `exists_sectionCount_lt_of_sum` (certificate law from a lower bound): `L ≤ 256 ∑_f v (k f)`,
  `v ≤ Φ` at every `f ≠ 0` with `k f ≥ m`, and
  `4 |W| (α (x)₃ + 4 β (x)₂ + 16 γ x + 64 δ) + 256 (v x - Φ x) < L` give `f ≠ 0` with `k f < m`.
* `sectionCount_residues_of_card_eq_one_forty_six`: at `|W| = 4096` every cap with `|P| = 146`
  all of whose sections of functionals `f ≠ 0` have at least `22` points has no section with
  `k f ≡ 0 (mod 4)`, a section with `k f ≡ 1` and a section with `k f ≡ 3`. A residue-`0` section:
  the weight `3, 1, -1, 1` and `2 (k - 22)(k - 38)(16 k - 609)`; residues in `{2, 3}` with a `3`:
  the weight `1, -3` at residues `3, 2` and `2 (k - 22)(k - 37)(k - 38)`; residues in `{1, 2}`
  with a `1`: the weight `1, -3` at residues `1, 2` and `2 (k - 22)(k - 38)(k - 39)`; residue `2`
  only: the cubic `(k - 22)(k - 38)(k - 42)`, nonnegative on residue `2`.
-/

namespace HadwigerAndPlane

open Finset

section SectionSumLaw

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- Exact pencil sum law:
`k h + k (h + g) + k (h + g ∘ ρ) + k (h + (g + g ∘ ρ)) + k g = |P| + 4 t h`,
`t h` the section count of `h` on the points of `P` in the hyperplane of `g`. -/
theorem sectionCount_pencil_add_section (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (P : Finset W) (g h : Module.Dual (ZMod 2) W) :
    sectionCount ρ P h + sectionCount ρ P (h + g) + sectionCount ρ P (h + g ∘ₗ ρ) +
        sectionCount ρ P (h + (g + g ∘ₗ ρ)) + sectionCount ρ P g =
      P.card + 4 * sectionCount ρ (P.filter fun p => g p = 0 ∧ g (ρ p) = 0) h := by
  have e : (P.filter fun p => g p = 0 ∧ g (ρ p) = 0 ∧ h p = 0 ∧ h (ρ p) = 0) =
      ((P.filter fun p => g p = 0 ∧ g (ρ p) = 0).filter fun p => h p = 0 ∧ h (ρ p) = 0) := by
    ext p
    simp only [mem_filter, and_assoc]
  rw [sectionCount_pencil_add ρ hρ P g h, e]
  rfl

/-- The weight `1` at the residue `1` modulo `4` and `-3` elsewhere. -/
def pencilWeightOne (k : ℕ) : ℤ := if k % 4 = 1 then 1 else -3

/-- The weight `1` at the residue `3` modulo `4` and `-3` elsewhere. -/
def pencilWeightThree (k : ℕ) : ℤ := if k % 4 = 3 then 1 else -3

/-- Four residues in `{1, 2}` with sum `1 (mod 4)` are three `1` and one `2`: weight sum `0`. -/
theorem pencilWeightOne_sum_nonneg_of_mod {k₁ k₂ k₃ k₄ : ℕ}
    (h : (k₁ + k₂ + k₃ + k₄) % 4 = 1) (h₁ : k₁ % 4 = 1 ∨ k₁ % 4 = 2)
    (h₂ : k₂ % 4 = 1 ∨ k₂ % 4 = 2) (h₃ : k₃ % 4 = 1 ∨ k₃ % 4 = 2)
    (h₄ : k₄ % 4 = 1 ∨ k₄ % 4 = 2) :
    0 ≤ pencilWeightOne k₁ + pencilWeightOne k₂ + pencilWeightOne k₃ + pencilWeightOne k₄ := by
  unfold pencilWeightOne
  split_ifs <;> omega

/-- Four residues in `{2, 3}` with sum `3 (mod 4)` are three `3` and one `2`: weight sum `0`. -/
theorem pencilWeightThree_sum_nonneg_of_mod {k₁ k₂ k₃ k₄ : ℕ}
    (h : (k₁ + k₂ + k₃ + k₄) % 4 = 3) (h₁ : k₁ % 4 = 2 ∨ k₁ % 4 = 3)
    (h₂ : k₂ % 4 = 2 ∨ k₂ % 4 = 3) (h₃ : k₃ % 4 = 2 ∨ k₃ % 4 = 3)
    (h₄ : k₄ % 4 = 2 ∨ k₄ % 4 = 3) :
    0 ≤ pencilWeightThree k₁ + pencilWeightThree k₂ + pencilWeightThree k₃ +
      pencilWeightThree k₄ := by
  unfold pencilWeightThree
  split_ifs <;> omega

/-- `15 w k ≤ 2 (k - 22)(k - 38)(k - 39) - 45` at every integer `k ≥ 22`, with equality at
`22, 37, 38, 39`. -/
theorem pencilWeightOne_le_cubic {k : ℕ} (hk : 22 ≤ k) :
    15 * pencilWeightOne k ≤ 2 * ((k : ℤ) - 22) * ((k : ℤ) - 38) * ((k : ℤ) - 39) - 45 := by
  unfold pencilWeightOne
  split_ifs with h1
  · rcases le_or_gt k 37 with hk' | hk'
    · have a1 : (23 : ℤ) ≤ k := by omega
      have a2 : (k : ℤ) ≤ 37 := by exact_mod_cast hk'
      have A : (15 : ℤ) ≤ ((k : ℤ) - 22) * (38 - (k : ℤ)) := by
        nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2)]
      have B : (2 : ℤ) ≤ 39 - (k : ℤ) := by linarith
      nlinarith [mul_le_mul A B (by norm_num) (by linarith)]
    · have a1 : (0 : ℤ) ≤ (k : ℤ) - 41 := by omega
      nlinarith [mul_nonneg (mul_nonneg a1 a1) a1, mul_nonneg a1 a1]
  · rcases le_or_gt k 38 with hk' | hk'
    · have a1 : (0 : ℤ) ≤ (k : ℤ) - 22 := by omega
      have a2 : (0 : ℤ) ≤ 38 - (k : ℤ) := by omega
      have a3 : (0 : ℤ) ≤ 39 - (k : ℤ) := by omega
      nlinarith [mul_nonneg (mul_nonneg a1 a2) a3]
    · have a1 : (0 : ℤ) ≤ (k : ℤ) - 22 := by omega
      have a2 : (0 : ℤ) ≤ (k : ℤ) - 38 := by omega
      have a3 : (0 : ℤ) ≤ (k : ℤ) - 39 := by omega
      nlinarith [mul_nonneg (mul_nonneg a1 a2) a3]

/-- `17 w k ≤ 2 (k - 22)(k - 37)(k - 38) - 51` at every integer `k ≥ 22`, with equality at
`22, 37, 38, 39`. -/
theorem pencilWeightThree_le_cubic {k : ℕ} (hk : 22 ≤ k) :
    17 * pencilWeightThree k ≤ 2 * ((k : ℤ) - 22) * ((k : ℤ) - 37) * ((k : ℤ) - 38) - 51 := by
  unfold pencilWeightThree
  split_ifs with h3
  · rcases le_or_gt k 36 with hk' | hk'
    · have a1 : (23 : ℤ) ≤ k := by omega
      have a2 : (k : ℤ) ≤ 36 := by exact_mod_cast hk'
      have a3 : (k : ℤ) ≤ 35 := by omega
      have A : (14 : ℤ) ≤ ((k : ℤ) - 22) * (37 - (k : ℤ)) := by
        nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2)]
      have B : (3 : ℤ) ≤ 38 - (k : ℤ) := by linarith
      nlinarith [mul_le_mul A B (by norm_num) (by linarith)]
    · have a1 : (0 : ℤ) ≤ (k : ℤ) - 39 := by omega
      nlinarith [mul_nonneg (mul_nonneg a1 a1) a1, mul_nonneg a1 a1]
  · rcases le_or_gt k 37 with hk' | hk'
    · have a1 : (0 : ℤ) ≤ (k : ℤ) - 22 := by omega
      have a2 : (0 : ℤ) ≤ 37 - (k : ℤ) := by omega
      have a3 : (0 : ℤ) ≤ 38 - (k : ℤ) := by omega
      nlinarith [mul_nonneg (mul_nonneg a1 a2) a3]
    · have a1 : (0 : ℤ) ≤ (k : ℤ) - 22 := by omega
      have a2 : (0 : ℤ) ≤ (k : ℤ) - 37 := by omega
      have a3 : (0 : ℤ) ≤ (k : ℤ) - 38 := by omega
      nlinarith [mul_nonneg (mul_nonneg a1 a2) a3]

/-- `(k - 22)(k - 38)(k - 42) ≥ 0` at every integer `k ≥ 22` of residue `2`: no such `k` lies
strictly between `38` and `42`. -/
theorem zero_le_cubic_of_mod_four_eq_two {k : ℕ} (hk : 22 ≤ k) (h : k % 4 = 2) :
    0 ≤ ((k : ℤ) - 22) * ((k : ℤ) - 38) * ((k : ℤ) - 42) := by
  rcases le_or_gt k 38 with hk' | hk'
  · have a1 : (0 : ℤ) ≤ (k : ℤ) - 22 := by omega
    have a2 : (0 : ℤ) ≤ 38 - (k : ℤ) := by omega
    have a3 : (0 : ℤ) ≤ 42 - (k : ℤ) := by omega
    nlinarith [mul_nonneg (mul_nonneg a1 a2) a3]
  · have a1 : (0 : ℤ) ≤ (k : ℤ) - 22 := by omega
    have a2 : (0 : ℤ) ≤ (k : ℤ) - 38 := by omega
    have a3 : (0 : ℤ) ≤ (k : ℤ) - 42 := by omega
    nlinarith [mul_nonneg (mul_nonneg a1 a2) a3]

variable [Fintype W] [Fintype (Module.Dual (ZMod 2) W)]

/-- `64 ∑_f Φ (k f) = |W| (α (x)₃ + 4 β (x)₂ + 16 γ x + 64 δ)` for a cubic `Φ` in falling
factorials, `x = |P|`: the falling moments of the sections of a cap. -/
theorem sum_cubic_sectionCount (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (Φ : ℕ → ℤ) (α β γ δ : ℤ)
    (hΦ : ∀ k : ℕ, Φ k = α * (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) +
      β * (k : ℤ) * ((k : ℤ) - 1) + γ * (k : ℤ) + δ) :
    64 * ∑ f : Module.Dual (ZMod 2) W, Φ (sectionCount ρ P f) =
      (Fintype.card W : ℤ) * (α * (P.card : ℤ) * ((P.card : ℤ) - 1) * ((P.card : ℤ) - 2) +
        4 * β * (P.card : ℤ) * ((P.card : ℤ) - 1) + 16 * γ * (P.card : ℤ) + 64 * δ) := by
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
  rw [hexp]
  linear_combination α * c3 + 4 * β * c2 + 16 * γ * c1 + 64 * δ * c0

/-- Weight law with a cubic in `t`: `ψ (t h)` at most the weight sum of every pencil `h + ⟨g⟩`
gives `|W| (a (y)₃ + 4 b (y)₂ + 16 c y + 64 d) ≤ 256 ∑_f v (k f)` with `y = k g`. -/
theorem sum_pencil_section_le (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (g : Module.Dual (ZMod 2) W) (v ψ : ℕ → ℤ) (a b c d : ℤ)
    (hψ : ∀ t : ℕ, ψ t = a * (t : ℤ) * ((t : ℤ) - 1) * ((t : ℤ) - 2) +
      b * (t : ℤ) * ((t : ℤ) - 1) + c * (t : ℤ) + d)
    (hv : ∀ h : Module.Dual (ZMod 2) W,
      ψ (sectionCount ρ (P.filter fun p => g p = 0 ∧ g (ρ p) = 0) h) ≤
        v (sectionCount ρ P h) + v (sectionCount ρ P (h + g)) +
          v (sectionCount ρ P (h + g ∘ₗ ρ)) + v (sectionCount ρ P (h + (g + g ∘ₗ ρ)))) :
    (Fintype.card W : ℤ) * (a * (sectionCount ρ P g : ℤ) * ((sectionCount ρ P g : ℤ) - 1) *
        ((sectionCount ρ P g : ℤ) - 2) + 4 * b * (sectionCount ρ P g : ℤ) *
        ((sectionCount ρ P g : ℤ) - 1) + 16 * c * (sectionCount ρ P g : ℤ) + 64 * d) ≤
      256 * ∑ f : Module.Dual (ZMod 2) W, v (sectionCount ρ P f) := by
  have hQ0 : (0 : W) ∉ P.filter fun p => g p = 0 ∧ g (ρ p) = 0 := fun h => hP0 (mem_filter.1 h).1
  have key := sum_cubic_sectionCount ρ hρ hQ0
    (fun p hp q hq => hPdist p (mem_filter.1 hp).1 q (mem_filter.1 hq).1)
    (fun p hp q hq r hr => hPcap p (mem_filter.1 hp).1 q (mem_filter.1 hq).1 r (mem_filter.1 hr).1)
    ψ a b c d hψ
  have hy : (P.filter fun p => g p = 0 ∧ g (ρ p) = 0).card = sectionCount ρ P g := rfl
  rw [hy] at key
  have ht : ∀ e : Module.Dual (ZMod 2) W,
      ∑ h : Module.Dual (ZMod 2) W, v (sectionCount ρ P (h + e)) =
        ∑ f : Module.Dual (ZMod 2) W, v (sectionCount ρ P f) :=
    fun e => Fintype.sum_equiv (Equiv.addRight e) _ _ (fun _ => rfl)
  have hs := sum_le_sum fun h (_ : h ∈ (univ : Finset (Module.Dual (ZMod 2) W))) => hv h
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ht, ht, ht] at hs
  linarith

omit [Fintype W] in
/-- Certificate law from a lower bound: `L ≤ 256 ∑_f v (k f)`, `v ≤ Φ` at every `f ≠ 0` with
`k f ≥ m`, and `4 |W| (α (x)₃ + 4 β (x)₂ + 16 γ x + 64 δ) + 256 (v x - Φ x) < L` at `x = |P|`
give a functional `f ≠ 0` with `k f < m`. -/
theorem exists_sectionCount_lt_of_sum [Fintype W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (v Φ : ℕ → ℤ) (α β γ δ L : ℤ) (m : ℕ)
    (hsum : L ≤ 256 * ∑ f : Module.Dual (ZMod 2) W, v (sectionCount ρ P f))
    (hΦ : ∀ k : ℕ, Φ k = α * (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) +
      β * (k : ℤ) * ((k : ℤ) - 1) + γ * (k : ℤ) + δ)
    (hle : ∀ f : Module.Dual (ZMod 2) W, f ≠ 0 → m ≤ sectionCount ρ P f →
      v (sectionCount ρ P f) ≤ Φ (sectionCount ρ P f))
    (hnum : 4 * (Fintype.card W : ℤ) * (α * (P.card : ℤ) * ((P.card : ℤ) - 1) *
      ((P.card : ℤ) - 2) + 4 * β * (P.card : ℤ) * ((P.card : ℤ) - 1) + 16 * γ * (P.card : ℤ) +
        64 * δ) + 256 * (v P.card - Φ P.card) < L) :
    ∃ f : Module.Dual (ZMod 2) W, f ≠ 0 ∧ sectionCount ρ P f < m := by
  by_contra hno
  push Not at hno
  have key := sum_cubic_sectionCount ρ hρ hP0 hPdist hPcap Φ α β γ δ hΦ
  have hK0 : sectionCount ρ P 0 = P.card := by
    simp only [sectionCount, LinearMap.zero_apply, and_self, filter_true_of_mem, implies_true]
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
/-- At `|W| = 4096` (the space of `PG(5, 4)`): a cap `P` with `|P| = 146` all of whose sections
of functionals `f ≠ 0` have at least `22` points has no section with `k f ≡ 0 (mod 4)`, a section
with `k f ≡ 1` and a section with `k f ≡ 3`. -/
theorem sectionCount_residues_of_card_eq_one_forty_six (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hW : Fintype.card W = 4096) (hP : P.card = 146)
    (hcls : ∀ f : Module.Dual (ZMod 2) W, f ≠ 0 → 22 ≤ sectionCount ρ P f) :
    (∀ f : Module.Dual (ZMod 2) W, f ≠ 0 → sectionCount ρ P f % 4 ≠ 0) ∧
      (∃ f : Module.Dual (ZMod 2) W, f ≠ 0 ∧ sectionCount ρ P f % 4 = 1) ∧
      (∃ f : Module.Dual (ZMod 2) W, f ≠ 0 ∧ sectionCount ρ P f % 4 = 3) := by
  have hK0 : sectionCount ρ P 0 = P.card := by
    simp only [sectionCount, LinearMap.zero_apply, and_self, filter_true_of_mem, implies_true]
  have h0 : ∀ f : Module.Dual (ZMod 2) W, f ≠ 0 → sectionCount ρ P f % 4 ≠ 0 := by
    intro g hg0 hg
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
    have := hcls f hf
    omega
  refine ⟨h0, ?_⟩
  by_cases h1 : ∃ f : Module.Dual (ZMod 2) W, f ≠ 0 ∧ sectionCount ρ P f % 4 = 1
  · refine ⟨h1, ?_⟩
    by_contra h3
    push Not at h3
    obtain ⟨g, -, hg⟩ := h1
    have hr : ∀ f : Module.Dual (ZMod 2) W,
        sectionCount ρ P f % 4 = 1 ∨ sectionCount ρ P f % 4 = 2 := by
      intro f
      by_cases hf : f = 0
      · rw [hf, hK0, hP]
        omega
      · have a0 := h0 f hf
        have a3 := h3 f hf
        omega
    obtain ⟨f, hf, hlt⟩ := exists_sectionCount_lt_of_weight ρ hρ hP0 hPdist hPcap g
      (fun k => 15 * pencilWeightOne k)
      (fun k => 2 * ((k : ℤ) - 22) * ((k : ℤ) - 38) * ((k : ℤ) - 39) - 45)
      2 (-192) 6156 (-65253) 22
      (fun h => by
        have hp := sectionCount_pencil_add ρ hρ P g h
        have := pencilWeightOne_sum_nonneg_of_mod (k₁ := sectionCount ρ P h)
          (k₂ := sectionCount ρ P (h + g)) (k₃ := sectionCount ρ P (h + g ∘ₗ ρ))
          (k₄ := sectionCount ρ P (h + (g + g ∘ₗ ρ))) (by omega) (hr _) (hr _) (hr _) (hr _)
        linarith)
      (fun k => by ring)
      (fun f _ hm => by
        have := pencilWeightOne_le_cubic hm
        linarith)
      (by rw [hW, hP]; norm_num [pencilWeightOne])
    have := hcls f hf
    omega
  · exfalso
    push Not at h1
    by_cases h3 : ∃ f : Module.Dual (ZMod 2) W, f ≠ 0 ∧ sectionCount ρ P f % 4 = 3
    · obtain ⟨g, -, hg⟩ := h3
      have hr : ∀ f : Module.Dual (ZMod 2) W,
          sectionCount ρ P f % 4 = 2 ∨ sectionCount ρ P f % 4 = 3 := by
        intro f
        by_cases hf : f = 0
        · rw [hf, hK0, hP]
          omega
        · have a0 := h0 f hf
          have a1 := h1 f hf
          omega
      obtain ⟨f, hf, hlt⟩ := exists_sectionCount_lt_of_weight ρ hρ hP0 hPdist hPcap g
        (fun k => 17 * pencilWeightThree k)
        (fun k => 2 * ((k : ℤ) - 22) * ((k : ℤ) - 37) * ((k : ℤ) - 38) - 51)
        2 (-188) 5920 (-61915) 22
        (fun h => by
          have hp := sectionCount_pencil_add ρ hρ P g h
          have := pencilWeightThree_sum_nonneg_of_mod (k₁ := sectionCount ρ P h)
            (k₂ := sectionCount ρ P (h + g)) (k₃ := sectionCount ρ P (h + g ∘ₗ ρ))
            (k₄ := sectionCount ρ P (h + (g + g ∘ₗ ρ))) (by omega) (hr _) (hr _) (hr _) (hr _)
          linarith)
        (fun k => by ring)
        (fun f _ hm => by
          have := pencilWeightThree_le_cubic hm
          linarith)
        (by rw [hW, hP]; norm_num [pencilWeightThree])
      have := hcls f hf
      omega
    · push Not at h3
      have hr : ∀ f : Module.Dual (ZMod 2) W, f ≠ 0 → sectionCount ρ P f % 4 = 2 := by
        intro f hf
        have a0 := h0 f hf
        have a1 := h1 f hf
        have a3 := h3 f hf
        omega
      obtain ⟨f, hf, hlt⟩ := exists_sectionCount_lt_of_weight ρ hρ hP0 hPdist hPcap 0
        (fun _ => 0)
        (fun k => ((k : ℤ) - 22) * ((k : ℤ) - 38) * ((k : ℤ) - 42))
        1 (-99) 3255 (-35112) 22
        (fun _ => by norm_num)
        (fun k => by ring)
        (fun f hf hm => zero_le_cubic_of_mod_four_eq_two hm (hr f hf))
        (by rw [hW, hP]; norm_num)
      have := hcls f hf
      omega

end SectionSumLaw

end HadwigerAndPlane
