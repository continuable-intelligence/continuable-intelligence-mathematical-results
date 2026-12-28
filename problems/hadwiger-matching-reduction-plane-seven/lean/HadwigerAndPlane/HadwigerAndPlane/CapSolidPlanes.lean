import HadwigerAndPlane.CapPlaneSquareLaw
import HadwigerAndPlane.CapOrderThreeExcess

set_option autoImplicit false

/-!
# The points and the planes of a solid of PG(4, 4)

Let ρ be a ZMod 2-linear map of W with ρ (ρ x) = ρ x + x, P a cap of the projective space of W
over F₄, V a submodule closed under ρ with 4 |V| = |W| (a solid of PG(4, 4) when |W| = 1024),
t = |P ∩ V| and s(R) the number of secant lines of P through a point R off the cap.

* three_mul_card_planePointsOff_add: 3 |{points of V off the cap}| + 3 t + 1 = |V|.
* sum_secantLineCount_solid: 2 ∑ s(R) + 2 t (|P| - t) = |P| (|P| - 1) + 2 t (t - 1), the sum over
  the points R of V off the cap; every secant line meets V.
* sum_secantLineCount_sub_two_solid_22: at |W| = 1024 and |P| = 22,
  ∑ (s(R) - 2) = 2 t ^ 2 - 21 t + 61.
* natCard_hyperplaneCut_mul_four: a functional g not vanishing on V cuts V in
  hyperplaneCut ρ V g = V ⊓ ker g ⊓ ker (g ∘ ρ), with 4 |hyperplaneCut ρ V g| = |V|.
* mem_solidPlanes_iff: the cuts are exactly the ρ-closed submodules π ≤ V with 4 |π| = |V|.
* card_filter_hyperplaneCut_eq: at 4 |V| = |W| each of them is cut by twelve functionals.
* sum_solidPlanes_moments: the falling moments of a = |P ∩ π| over the planes π of V,
  4 + 12 N = |W|, (4 t + 12 ∑ a) 4 = t |W|, (4 (t)₂ + 12 ∑ (a)₂) 16 = (t)₂ |W| and
  (4 (t)₃ + 12 ∑ (a)₃) 64 = (t)₃ |W|; sum_solidPlanes_moments_1024: 85 planes, ∑ a = 21 t,
  ∑ (a)₂ = 5 (t)₂ and ∑ (a)₃ = (t)₃.
-/

namespace HadwigerAndPlane

open Finset

section SolidPoints

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]

open Classical in
/-- A ρ-closed V holds 0, the three vectors of each of its t points of the cap and the three
vectors of each of its points off the cap. -/
theorem three_mul_card_planePointsOff_add [Fintype W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p) {V : Submodule (ZMod 2) W}
    (hV : ∀ v ∈ V, ρ v ∈ V) :
    3 * (planePointsOff ρ P V).card + 3 * (P.filter fun p => p ∈ V).card + 1 = Nat.card V := by
  have hX := card_filter_mem_pointBase_plane ρ hρ hP0 hPdist hV
  have hsplit := card_filter_add_card_filter_not (s := univ.filter fun Q : W => Q ∈ V)
    (fun Q => Q ∈ pointBase ρ P)
  rw [filter_filter, filter_filter, card_filter_mem_eq_natCard, hX] at hsplit
  have horb := sum_eq_three_mul_sum_image
    (univ.filter fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P) (vectorOrbit ρ) (fun _ => 1)
    (fun _ => 1) (fun Q _ => by simp [vectorOrbit])
    (fun Q hQ => vectorOrbit_subset_off ρ hρ hV hQ)
    (fun Q _ y hy => vectorOrbit_eq_of_mem ρ hρ hy)
    (fun Q hQ => card_vectorOrbit ρ hρ (ne_zero_of_mem_off ρ hQ)) (fun _ _ _ _ => rfl)
  simp only [sum_const, smul_eq_mul, mul_one] at horb
  unfold planePointsOff
  omega

open Classical in
/-- Secant incidences of a solid: for a ρ-closed V with 4 |V| = |W| and t = |P ∩ V|,
2 ∑ s(R) + 2 t (|P| - t) = |P| (|P| - 1) + 2 t (t - 1) over the points R of V off the cap. A
secant inside V has its three points off the cap in V, a secant with both points off V meets V in
one point off the cap, a secant with one point in V meets V there. -/
theorem sum_secantLineCount_solid [Fintype W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V)
    (hVW : 4 * Nat.card V = Fintype.card W) :
    2 * ∑ R ∈ planePointsOff ρ P V, secantLineCount ρ P R +
        2 * ((P.filter fun p => p ∈ V).card * (P.card - (P.filter fun p => p ∈ V).card)) =
      P.card * (P.card - 1) +
        2 * ((P.filter fun p => p ∈ V).card * ((P.filter fun p => p ∈ V).card - 1)) := by
  have : Finite W := Finite.of_fintype W
  have hin := sum_card_secantPairs_plane ρ hρ hP0 hPdist hPcap V hV
  have hmeet : ∀ pq ∈ P.offDiag, (fourLine ρ pq.1 ⊔ fourLine ρ pq.2) ⊓ V ≠ ⊥ := by
    intro pq hpq hbot
    obtain ⟨hp, hq, hne⟩ := mem_offDiag.1 hpq
    have hp0 : pq.1 ≠ 0 := fun h => hP0 (h ▸ hp)
    have hq0 : pq.2 ≠ 0 := fun h => hP0 (h ▸ hq)
    have hL := natCard_sup_fourLine_pair ρ hρ hp0 hq0 (hPdist pq.1 hp pq.2 hq hne)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (fourLine ρ pq.1 ⊔ fourLine ρ pq.2) V
    rw [hbot, finrank_bot, add_zero] at hdim
    have hle := Submodule.finrank_le ((fourLine ρ pq.1 ⊔ fourLine ρ pq.2) ⊔ V)
    have hpow : 2 ^ (Module.finrank (ZMod 2) ↥(fourLine ρ pq.1 ⊔ fourLine ρ pq.2) +
        Module.finrank (ZMod 2) ↥V) ≤ 2 ^ Module.finrank (ZMod 2) W :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hWc : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card]
    rw [pow_add, ← natCard_submodule_eq_two_pow, ← natCard_submodule_eq_two_pow, hL, ← hWc] at hpow
    have hVpos : 0 < Nat.card V := Nat.card_pos
    omega
  have hboth : (P.offDiag.filter fun pq => pq.1 ∈ V ∧ pq.2 ∈ V).card =
      (P.filter fun p => p ∈ V).card * ((P.filter fun p => p ∈ V).card - 1) := by
    have e : (P.offDiag.filter fun pq => pq.1 ∈ V ∧ pq.2 ∈ V) =
        (P.filter fun p => p ∈ V).offDiag := by
      ext ⟨p, q⟩
      simp only [mem_filter, mem_offDiag]
      tauto
    rw [e, offDiag_card, Nat.mul_sub_one]
  have hoff : P.offDiag.card = P.card * (P.card - 1) := by rw [offDiag_card, Nat.mul_sub_one]
  rw [filter_true_of_mem hmeet, hoff, hboth] at hin
  have o3 := sum_eq_three_mul_sum_image
    (univ.filter fun Q : W => Q ∈ V ∧ Q ∉ pointBase ρ P) (vectorOrbit ρ)
    (fun Q => (P.offDiag.filter fun pq => Q ∈ fourLine ρ pq.1 ⊔ fourLine ρ pq.2).card)
    (fun R => 2 * secantLineCount ρ P R) (fun Q _ => by simp [vectorOrbit])
    (fun Q hQ => vectorOrbit_subset_off ρ hρ hV hQ)
    (fun Q _ y hy => vectorOrbit_eq_of_mem ρ hρ hy)
    (fun Q hQ => card_vectorOrbit ρ hρ (ne_zero_of_mem_off ρ hQ))
    (fun Q _ y hy => card_secantPairs_eq_two_mul_secantLineCount ρ hρ hPcap hy)
  beta_reduce at o3
  rw [← mul_sum] at o3
  unfold planePointsOff
  generalize (P.filter fun p => p ∈ V).card * (P.card - (P.filter fun p => p ∈ V).card) = Y
    at hin ⊢
  generalize (P.filter fun p => p ∈ V).card * ((P.filter fun p => p ∈ V).card - 1) = Z
    at hin ⊢
  generalize P.card * (P.card - 1) = X at hin ⊢
  omega

open Classical in
/-- The excess of a solid of PG(4, 4) over a 22-cap: at |W| = 1024, 4 |V| = |W| and |P| = 22,
∑ (s(R) - 2) = 2 t ^ 2 - 21 t + 61 over the 85 - t points R of V off the cap. -/
theorem sum_secantLineCount_sub_two_solid_22 [Fintype W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V) (hW : Fintype.card W = 1024)
    (hVW : 4 * Nat.card V = Fintype.card W) (hP22 : P.card = 22) :
    ∑ R ∈ planePointsOff ρ P V, ((secantLineCount ρ P R : ℤ) - 2) =
      2 * ((P.filter fun p => p ∈ V).card : ℤ) ^ 2 -
        21 * ((P.filter fun p => p ∈ V).card : ℤ) + 61 := by
  have h1 := sum_secantLineCount_solid ρ hρ hP0 hPdist hPcap V hV hVW
  have h2 := three_mul_card_planePointsOff_add ρ hρ hP0 hPdist hV
  have ht : (P.filter fun p => p ∈ V).card ≤ 22 := by
    have := card_filter_le P (fun p => p ∈ V)
    omega
  have hV256 : Nat.card V = 256 := by omega
  rw [hP22] at h1
  rw [hV256] at h2
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← Nat.cast_sum]
  generalize (P.filter fun p => p ∈ V).card = t at h1 h2 ht ⊢
  generalize ∑ R ∈ planePointsOff ρ P V, secantLineCount ρ P R = S at h1 ⊢
  generalize (planePointsOff ρ P V).card = c at h2 ⊢
  have k1 : t * (t - 1) + t = t * t := by
    rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_self t)]
  have k2 : t * (22 - t) + t * t = 22 * t := by
    rw [← Nat.mul_add, Nat.sub_add_cancel ht, Nat.mul_comm]
  have hS : S + 23 * t = 231 + 2 * (t * t) := by
    generalize t * (t - 1) = A at h1 k1
    generalize t * (22 - t) = B at h1 k2
    generalize t * t = T at k1 k2 ⊢
    omega
  have hSz : (S : ℤ) + 23 * t = 231 + 2 * ((t : ℤ) * t) := by exact_mod_cast hS
  have hc : (c : ℤ) = 85 - t := by omega
  rw [hc]
  linear_combination hSz

end SolidPoints

section SolidPlanes

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- The cut of V by the F₄-hyperplane of a functional g: V ⊓ ker g ⊓ ker (g ∘ ρ). -/
def hyperplaneCut (ρ : W →ₗ[ZMod 2] W) (V : Submodule (ZMod 2) W)
    (g : Module.Dual (ZMod 2) W) : Submodule (ZMod 2) W :=
  V ⊓ (LinearMap.ker g ⊓ LinearMap.ker (g.comp ρ))

theorem mem_hyperplaneCut {ρ : W →ₗ[ZMod 2] W} {V : Submodule (ZMod 2) W}
    {g : Module.Dual (ZMod 2) W} {x : W} :
    x ∈ hyperplaneCut ρ V g ↔ x ∈ V ∧ g x = 0 ∧ g (ρ x) = 0 := by
  simp [hyperplaneCut, Submodule.mem_inf, LinearMap.mem_ker]

/-- Two submodules of a finite ZMod 2-module, one inside the other, with equal cardinality are
equal. -/
theorem eq_of_le_of_natCard_eq [Finite W] {A B : Submodule (ZMod 2) W} (h : A ≤ B)
    (hc : Nat.card A = Nat.card B) : A = B := by
  rw [natCard_submodule_eq_two_pow, natCard_submodule_eq_two_pow] at hc
  exact Submodule.eq_of_le_of_finrank_eq h (Nat.pow_right_injective le_rfl hc)

/-- A functional g not vanishing on a ρ-closed V cuts V in a submodule of index 4: the map
x ↦ (g x, g (ρ x)) from V onto ZMod 2 × ZMod 2 is onto. -/
theorem natCard_hyperplaneCut_mul_four [Finite W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V)
    {g : Module.Dual (ZMod 2) W} (hg : ¬ ∀ v ∈ V, g v = 0) :
    Nat.card (hyperplaneCut ρ V g) * 4 = Nat.card V := by
  obtain ⟨v, hvV, hgv⟩ : ∃ v ∈ V, g v ≠ 0 := by
    by_contra h
    exact hg fun v hv => by_contra fun hne => h ⟨v, hv, hne⟩
  have hgv1 : g v = 1 := by
    rcases zmodTwo_cases (g v) with h | h
    · exact absurd h hgv
    · exact h
  let φ : ↥V →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
    LinearMap.prod (g.comp V.subtype) ((g.comp ρ).comp V.subtype)
  have hφ : ∀ x : ↥V, φ x = (g x, g (ρ x)) := fun x => rfl
  have hρv : ρ v ∈ V := hV v hvV
  have e1 : g (ρ (ρ v)) = g (ρ v) + g v := by rw [hρ, map_add]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  obtain ⟨x10, hx10⟩ : ∃ x : ↥V, φ x = (1, 0) := by
    rcases zmodTwo_cases (g (ρ v)) with h | h
    · refine ⟨⟨v, hvV⟩, ?_⟩
      rw [hφ]
      change (g v, g (ρ v)) = (1, 0)
      rw [hgv1, h]
    · refine ⟨⟨ρ v, hρv⟩, ?_⟩
      rw [hφ]
      change (g (ρ v), g (ρ (ρ v))) = (1, 0)
      rw [e1, h, hgv1, h11]
  obtain ⟨x01, hx01⟩ : ∃ x : ↥V, φ x = (0, 1) := by
    rcases zmodTwo_cases (g (ρ v)) with h | h
    · refine ⟨⟨ρ v, hρv⟩, ?_⟩
      rw [hφ]
      change (g (ρ v), g (ρ (ρ v))) = (0, 1)
      rw [e1, h, hgv1, zero_add]
    · refine ⟨⟨v + ρ v, V.add_mem hvV hρv⟩, ?_⟩
      rw [hφ]
      change (g (v + ρ v), g (ρ (v + ρ v))) = (0, 1)
      rw [map_add, map_add, map_add, e1, h, hgv1, h11, add_zero]
  have hsurj : Function.Surjective φ := by
    rintro ⟨a, b⟩
    refine ⟨a • x10 + b • x01, ?_⟩
    rw [map_add, map_smul, map_smul, hx10, hx01]
    ext <;> simp
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_prod,
    Module.finrank_self] at hrank
  have hcard : Nat.card (hyperplaneCut ρ V g) = Nat.card (LinearMap.ker φ) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨⟨x.1, (mem_hyperplaneCut.1 x.2).1⟩, by
          obtain ⟨-, h1, h2⟩ := mem_hyperplaneCut.1 x.2
          rw [LinearMap.mem_ker, hφ]
          exact Prod.ext h1 h2⟩
        invFun := fun x => ⟨x.1.1, by
          have h := x.2
          rw [LinearMap.mem_ker, hφ] at h
          exact mem_hyperplaneCut.2 ⟨x.1.2, congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
  rw [hcard, natCard_submodule_eq_two_pow (LinearMap.ker φ), natCard_submodule_eq_two_pow V,
    ← hrank, pow_add, pow_add]
  ring

/-- A cut of a ρ-closed V is ρ-closed. -/
theorem map_mem_hyperplaneCut (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V) (g : Module.Dual (ZMod 2) W) {x : W}
    (hx : x ∈ hyperplaneCut ρ V g) : ρ x ∈ hyperplaneCut ρ V g := by
  obtain ⟨hxV, h1, h2⟩ := mem_hyperplaneCut.1 hx
  refine mem_hyperplaneCut.2 ⟨hV x hxV, h2, ?_⟩
  rw [hρ, map_add, h1, h2, add_zero]

variable [Fintype (Module.Dual (ZMod 2) W)]

/-- The planes of V: the cuts of V by the functionals that do not vanish on V. -/
noncomputable def solidPlanes [Fintype W] (ρ : W →ₗ[ZMod 2] W) (V : Submodule (ZMod 2) W) :
    Finset (Submodule (ZMod 2) W) :=
  open Classical in
  (univ.filter fun g : Module.Dual (ZMod 2) W => ¬ ∀ v ∈ V, g v = 0).image (hyperplaneCut ρ V)

open Classical in
/-- The planes of V are exactly the ρ-closed submodules π ≤ V with 4 |π| = |V|. -/
theorem mem_solidPlanes_iff [Fintype W] (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V) (π : Submodule (ZMod 2) W) :
    π ∈ solidPlanes ρ V ↔ π ≤ V ∧ (∀ x ∈ π, ρ x ∈ π) ∧ Nat.card π * 4 = Nat.card V := by
  have : Finite W := Finite.of_fintype W
  unfold solidPlanes
  constructor
  · intro h
    obtain ⟨g, hg, rfl⟩ := mem_image.1 h
    refine ⟨fun x hx => (mem_hyperplaneCut.1 hx).1,
      fun x hx => map_mem_hyperplaneCut ρ hρ hV g hx,
      natCard_hyperplaneCut_mul_four ρ hρ hV (mem_filter.1 hg).2⟩
  · rintro ⟨hle, hπ, hc⟩
    have hA := card_filter_dual_mul_natCard (W := W) π
    have hB := card_filter_dual_mul_natCard (W := W) V
    have hpos : 0 < Nat.card π := Nat.card_pos
    obtain ⟨g, hgπ, hgV⟩ : ∃ g : Module.Dual (ZMod 2) W, (∀ x ∈ π, g x = 0) ∧
        ¬ ∀ v ∈ V, g v = 0 := by
      by_contra hno
      have hsub : (univ.filter fun f : Module.Dual (ZMod 2) W => ∀ x ∈ π, f x = 0) ⊆
          univ.filter fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0 := by
        intro f hf
        rw [mem_filter] at hf ⊢
        exact ⟨hf.1, by_contra fun hfV => hno ⟨f, hf.2, hfV⟩⟩
      have hle' := card_le_card hsub
      have hBpos : 0 < (univ.filter fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0).card :=
        card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, fun v _ => LinearMap.zero_apply v⟩⟩
      rw [← hc] at hB
      have e : (univ.filter fun f : Module.Dual (ZMod 2) W => ∀ x ∈ π, f x = 0).card =
          4 * (univ.filter fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0).card := by
        apply Nat.eq_of_mul_eq_mul_right hpos
        rw [hA, ← hB]
        ring
      omega
    refine mem_image.2 ⟨g, mem_filter.2 ⟨mem_univ _, hgV⟩, ?_⟩
    have hsub : π ≤ hyperplaneCut ρ V g := fun x hx =>
      mem_hyperplaneCut.2 ⟨hle hx, hgπ x hx, hgπ _ (hπ x hx)⟩
    refine (eq_of_le_of_natCard_eq hsub ?_).symm
    have h4 := natCard_hyperplaneCut_mul_four ρ hρ hV hgV
    omega

open Classical in
/-- At 4 |V| = |W| each plane π of V is the cut of exactly twelve functionals: those vanishing
on π (|W| / |π| = 16 of them) and not on V (|W| / |V| = 4 of them). -/
theorem card_filter_hyperplaneCut_eq [Fintype W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V)
    (hVW : 4 * Nat.card V = Fintype.card W) {π : Submodule (ZMod 2) W}
    (hπ : π ∈ solidPlanes ρ V) :
    ((univ.filter fun g : Module.Dual (ZMod 2) W => ¬ ∀ v ∈ V, g v = 0).filter
      fun g => hyperplaneCut ρ V g = π).card = 12 := by
  have : Finite W := Finite.of_fintype W
  obtain ⟨hle, hπρ, hc⟩ := (mem_solidPlanes_iff ρ hρ hV π).1 hπ
  have e : ((univ.filter fun g : Module.Dual (ZMod 2) W => ¬ ∀ v ∈ V, g v = 0).filter
      fun g => hyperplaneCut ρ V g = π) =
      (univ.filter fun g : Module.Dual (ZMod 2) W => ∀ x ∈ π, g x = 0) \
        univ.filter fun g : Module.Dual (ZMod 2) W => ∀ v ∈ V, g v = 0 := by
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
    constructor
    · rintro ⟨hgV, rfl⟩
      exact ⟨fun x hx => (mem_hyperplaneCut.1 hx).2.1, hgV⟩
    · rintro ⟨hgπ, hgV⟩
      refine ⟨hgV, (eq_of_le_of_natCard_eq (fun x hx =>
        mem_hyperplaneCut.2 ⟨hle hx, hgπ x hx, hgπ _ (hπρ x hx)⟩) ?_).symm⟩
      have h4 := natCard_hyperplaneCut_mul_four ρ hρ hV hgV
      omega
  have hsub : (univ.filter fun g : Module.Dual (ZMod 2) W => ∀ v ∈ V, g v = 0) ⊆
      univ.filter fun g : Module.Dual (ZMod 2) W => ∀ x ∈ π, g x = 0 := by
    intro g hg
    rw [mem_filter] at hg ⊢
    exact ⟨hg.1, fun x hx => hg.2 x (hle hx)⟩
  have hA := card_filter_dual_mul_natCard (W := W) π
  have hB := card_filter_dual_mul_natCard (W := W) V
  have hpos : 0 < Nat.card π := Nat.card_pos
  rw [e, card_sdiff_of_subset hsub]
  have hB4 : (univ.filter fun g : Module.Dual (ZMod 2) W => ∀ v ∈ V, g v = 0).card = 4 := by
    have hVpos : 0 < Nat.card V := Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_right hVpos
    rw [hB]
    omega
  have hA16 : (univ.filter fun g : Module.Dual (ZMod 2) W => ∀ x ∈ π, g x = 0).card = 16 := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [hA]
    omega
  rw [hA16, hB4]

open Classical in
/-- The functionals split over the planes of V: for every F : ℕ → ℕ,
∑_g F (k g) = 4 F t + 12 ∑_π F |P ∩ π| with k g the points of P ∩ V on the hyperplane of g. -/
theorem sum_sectionCount_eq_solidPlanes [Fintype W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) (P : Finset W) {V : Submodule (ZMod 2) W}
    (hV : ∀ v ∈ V, ρ v ∈ V) (hVW : 4 * Nat.card V = Fintype.card W) (F : ℕ → ℕ) :
    ∑ g : Module.Dual (ZMod 2) W, F (sectionCount ρ (P.filter fun p => p ∈ V) g) =
      4 * F (P.filter fun p => p ∈ V).card +
        12 * ∑ π ∈ solidPlanes ρ V, F (P.filter fun p => p ∈ π).card := by
  have : Finite W := Finite.of_fintype W
  rw [← sum_filter_add_sum_filter_not univ (fun g : Module.Dual (ZMod 2) W => ∀ v ∈ V, g v = 0)]
  have hB := card_filter_dual_mul_natCard (W := W) V
  have hB4 : (univ.filter fun g : Module.Dual (ZMod 2) W => ∀ v ∈ V, g v = 0).card = 4 := by
    have hVpos : 0 < Nat.card V := Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_right hVpos
    rw [hB]
    omega
  have h1 : ∀ g ∈ univ.filter (fun g : Module.Dual (ZMod 2) W => ∀ v ∈ V, g v = 0),
      F (sectionCount ρ (P.filter fun p => p ∈ V) g) = F (P.filter fun p => p ∈ V).card := by
    intro g hg
    have hgV := (mem_filter.1 hg).2
    unfold sectionCount
    rw [filter_true_of_mem fun p hp => ⟨hgV p (mem_filter.1 hp).2,
      hgV _ (hV p (mem_filter.1 hp).2)⟩]
  have h2 : ∀ g ∈ univ.filter (fun g : Module.Dual (ZMod 2) W => ¬ ∀ v ∈ V, g v = 0),
      F (sectionCount ρ (P.filter fun p => p ∈ V) g) =
        F (P.filter fun p => p ∈ hyperplaneCut ρ V g).card := by
    intro g _
    unfold sectionCount
    rw [filter_filter]
    congr 2
    exact filter_congr fun p _ => by rw [mem_hyperplaneCut]
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, hB4, smul_eq_mul,
    sum_comp (fun π : Submodule (ZMod 2) W => F (P.filter fun p => p ∈ π).card)
      (hyperplaneCut ρ V)]
  rw [show (univ.filter fun g : Module.Dual (ZMod 2) W => ¬ ∀ v ∈ V, g v = 0).image
      (hyperplaneCut ρ V) = solidPlanes ρ V from rfl]
  have h3 : ∀ π ∈ solidPlanes ρ V,
      ((univ.filter fun g : Module.Dual (ZMod 2) W => ¬ ∀ v ∈ V, g v = 0).filter
        fun g => hyperplaneCut ρ V g = π).card • F (P.filter fun p => p ∈ π).card =
        12 * F (P.filter fun p => p ∈ π).card := by
    intro π hπ
    rw [card_filter_hyperplaneCut_eq ρ hρ hV hVW hπ, smul_eq_mul]
  rw [sum_congr rfl h3, ← mul_sum]

open Classical in
/-- The falling moments of a = |P ∩ π| over the planes π of a ρ-closed V with 4 |V| = |W|,
t = |P ∩ V|: 4 + 12 N = |W|, (4 t + 12 ∑ a) 4 = t |W|, (4 (t)₂ + 12 ∑ (a)₂) 16 = (t)₂ |W|,
(4 (t)₃ + 12 ∑ (a)₃) 64 = (t)₃ |W|; the third uses that P is a cap. -/
theorem sum_solidPlanes_moments [Fintype W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V) (hVW : 4 * Nat.card V = Fintype.card W) :
    4 + 12 * (solidPlanes ρ V).card = Fintype.card W ∧
    (4 * (P.filter fun p => p ∈ V).card +
        12 * ∑ π ∈ solidPlanes ρ V, (P.filter fun p => p ∈ π).card) * 4 =
      (P.filter fun p => p ∈ V).card * Fintype.card W ∧
    (4 * ((P.filter fun p => p ∈ V).card * ((P.filter fun p => p ∈ V).card - 1)) +
        12 * ∑ π ∈ solidPlanes ρ V,
          (P.filter fun p => p ∈ π).card * ((P.filter fun p => p ∈ π).card - 1)) * 16 =
      (P.filter fun p => p ∈ V).card * ((P.filter fun p => p ∈ V).card - 1) *
        Fintype.card W ∧
    (4 * ((P.filter fun p => p ∈ V).card * ((P.filter fun p => p ∈ V).card - 1) *
          ((P.filter fun p => p ∈ V).card - 2)) +
        12 * ∑ π ∈ solidPlanes ρ V, (P.filter fun p => p ∈ π).card *
          ((P.filter fun p => p ∈ π).card - 1) * ((P.filter fun p => p ∈ π).card - 2)) * 64 =
      (P.filter fun p => p ∈ V).card * ((P.filter fun p => p ∈ V).card - 1) *
        ((P.filter fun p => p ∈ V).card - 2) * Fintype.card W := by
  have hQ0 : (0 : W) ∉ P.filter fun p => p ∈ V := fun h => hP0 (mem_filter.1 h).1
  have hQdist : ∀ p ∈ P.filter (fun p => p ∈ V), ∀ q ∈ P.filter (fun p => p ∈ V), p ≠ q →
      q ∉ fourLine ρ p := fun p hp q hq => hPdist p (mem_filter.1 hp).1 q (mem_filter.1 hq).1
  have hQcap : ∀ p ∈ P.filter (fun p => p ∈ V), ∀ q ∈ P.filter (fun p => p ∈ V),
      ∀ r ∈ P.filter (fun p => p ∈ V), p ≠ q → p ≠ r → q ≠ r →
        r ∉ fourLine ρ p ⊔ fourLine ρ q := fun p hp q hq r hr =>
    hPcap p (mem_filter.1 hp).1 q (mem_filter.1 hq).1 r (mem_filter.1 hr).1
  have s0 := sum_sectionCount_eq_solidPlanes ρ hρ P hV hVW (fun _ => 1)
  have s1 := sum_sectionCount_eq_solidPlanes ρ hρ P hV hVW (fun k => k)
  have s2 := sum_sectionCount_eq_solidPlanes ρ hρ P hV hVW (fun k => k * (k - 1))
  have s3 := sum_sectionCount_eq_solidPlanes ρ hρ P hV hVW (fun k => k * (k - 1) * (k - 2))
  beta_reduce at s0 s1 s2 s3
  simp only [sum_const, card_univ, smul_eq_mul, mul_one] at s0
  have m0 := card_univ_dual (W := W)
  have m1 := sum_sectionCount ρ hρ hQ0
  have m2 := sum_sectionCount_pair ρ hρ hQ0 hQdist
  have m3 := sum_sectionCount_triple ρ hρ hQ0 hQdist hQcap
  rw [card_univ] at m0
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [← s1]
    exact m1
  · rw [← s2]
    exact m2
  · rw [← s3]
    exact m3

open Classical in
/-- The planes of a solid of PG(4, 4): at |W| = 1024 and 4 |V| = |W| the 85 planes π of V carry
∑ a = 21 t, ∑ a (a - 1) = 5 t (t - 1) and ∑ a (a - 1) (a - 2) = t (t - 1) (t - 2), with
a = |P ∩ π| and t = |P ∩ V|. -/
theorem sum_solidPlanes_moments_1024 [Fintype W] (ρ : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V) (hW : Fintype.card W = 1024)
    (hVW : 4 * Nat.card V = Fintype.card W) :
    (solidPlanes ρ V).card = 85 ∧
    ∑ π ∈ solidPlanes ρ V, (P.filter fun p => p ∈ π).card =
      21 * (P.filter fun p => p ∈ V).card ∧
    ∑ π ∈ solidPlanes ρ V, (P.filter fun p => p ∈ π).card * ((P.filter fun p => p ∈ π).card - 1) =
      5 * ((P.filter fun p => p ∈ V).card * ((P.filter fun p => p ∈ V).card - 1)) ∧
    ∑ π ∈ solidPlanes ρ V, (P.filter fun p => p ∈ π).card *
        ((P.filter fun p => p ∈ π).card - 1) * ((P.filter fun p => p ∈ π).card - 2) =
      (P.filter fun p => p ∈ V).card * ((P.filter fun p => p ∈ V).card - 1) *
        ((P.filter fun p => p ∈ V).card - 2) := by
  obtain ⟨m0, m1, m2, m3⟩ := sum_solidPlanes_moments ρ hρ hP0 hPdist hPcap hV hVW
  rw [hW] at m0 m1 m2 m3
  refine ⟨by omega, by omega, ?_, ?_⟩
  · generalize ∑ π ∈ solidPlanes ρ V,
      (P.filter fun p => p ∈ π).card * ((P.filter fun p => p ∈ π).card - 1) = X at m2 ⊢
    generalize (P.filter fun p => p ∈ V).card * ((P.filter fun p => p ∈ V).card - 1) = Y at m2 ⊢
    omega
  · generalize ∑ π ∈ solidPlanes ρ V, (P.filter fun p => p ∈ π).card *
      ((P.filter fun p => p ∈ π).card - 1) * ((P.filter fun p => p ∈ π).card - 2) = X at m3 ⊢
    generalize (P.filter fun p => p ∈ V).card * ((P.filter fun p => p ∈ V).card - 1) *
      ((P.filter fun p => p ∈ V).card - 2) = Y at m3 ⊢
    omega

end SolidPlanes

end HadwigerAndPlane
