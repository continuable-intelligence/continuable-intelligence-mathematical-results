import ZarembaSeven.AbelianImageEscape

set_option autoImplicit false

namespace ZarembaSeven

open scoped MatrixGroups Pointwise

/-! Words in g, h in a coset of a subgroup whose image modulo 7 ^ m is upper triangular.

The lower left entry of the matrix of a word of reduced length k has absolute value at most
2467 ^ k (rowBound_lift). If it vanishes modulo 7 ^ m and 2467 ^ k < 7 ^ m, it vanishes in ℤ
(lift_lower_left_eq_zero). A matrix of SL(2, ℤ) with lower left entry 0 has diagonal entries that
are units of ℤ with product 1, so it is ± [[1, t], [0, 1]], and any two such matrices commute
(commute_of_lower_left_eq_zero). The word map is injective (quotientPair_free), so the words
commute in the free group (commute_of_lift_lower_left). Two words of reduced length at most l in
one coset of a subgroup whose image modulo 7 ^ m is upper triangular differ by a word of reduced
length at most 2 l with this property; when 2467 ^ (2 l) < 7 ^ m all these differences are powers
of one element (exists_zpowers_of_pairwise_commute), and the coset holds at most 4 l + 1 reduced
words of length l (card_le_of_lower_left_differences, card_coset_le_of_upper_image).

The upper triangular subgroup of SL(2, ℤ / 7 ^ n) has index at least 7 ^ n: the lower unipotent
matrices [[1, 0], [t, 1]] lie in distinct left cosets (seven_pow_le_index_borelSubgroup). Its image
modulo every 7 ^ m is upper triangular (map_borelSubgroup_lower_left), so the class of subgroups
of index at least 7 ^ (δ a) with upper triangular image is nonempty for every δ ≤ 1. -/

section BorelImageEscape

/-- The upper triangular matrices of SL(2, R). -/
def borelSubgroup (R : Type*) [CommRing R] : Subgroup SL(2, R) where
  carrier := {M | (M : Matrix (Fin 2) (Fin 2) R) 1 0 = 0}
  mul_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq] at hA hB ⊢
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
    ring
  one_mem' := by
    simp
  inv_mem' {A} hA := by
    simp only [Set.mem_ofPred_eq] at hA ⊢
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [hA]

/-- The image of an upper triangular matrix modulo 7 ^ m is upper triangular. -/
theorem map_borelSubgroup_lower_left (a m : ℕ) (hm : m ≤ a + 1) (h : SL(2, ZMod (7 ^ (a + 1))))
    (hh : h ∈ borelSubgroup (ZMod (7 ^ (a + 1)))) :
    ((Matrix.SpecialLinearGroup.map (ZMod.castHom (pow_dvd_pow 7 hm) (ZMod (7 ^ m))) h :
      SL(2, ZMod (7 ^ m))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ m))) 1 0 = 0 := by
  have hh' : (h : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 0 = 0 := hh
  rw [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply, hh',
    map_zero]

/-- The upper triangular subgroup of SL(2, ℤ / 7 ^ n) has index at least 7 ^ n. -/
theorem seven_pow_le_index_borelSubgroup (n : ℕ) :
    7 ^ n ≤ (borelSubgroup (ZMod (7 ^ n))).index := by
  let L : ZMod (7 ^ n) → SL(2, ZMod (7 ^ n)) := fun t =>
    ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two_of]⟩
  have hf : Function.Injective fun t : ZMod (7 ^ n) =>
      ((L t : SL(2, ZMod (7 ^ n))) : SL(2, ZMod (7 ^ n)) ⧸ borelSubgroup (ZMod (7 ^ n))) := by
    intro t₁ t₂ h
    have h1 := QuotientGroup.eq.mp h
    have h2 : (((L t₁)⁻¹ * L t₂ : SL(2, ZMod (7 ^ n))) :
        Matrix (Fin 2) (Fin 2) (ZMod (7 ^ n))) 1 0 = 0 := h1
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv] at h2
    simp [L, Matrix.adjugate_fin_two_of, Matrix.mul_apply, Fin.sum_univ_two] at h2
    linear_combination -h2
  rw [Subgroup.index]
  calc 7 ^ n = Nat.card (ZMod (7 ^ n)) := (Nat.card_zmod _).symm
    _ ≤ Nat.card (SL(2, ZMod (7 ^ n)) ⧸ borelSubgroup (ZMod (7 ^ n))) :=
      Nat.card_le_card_of_injective _ hf

/-- A word of reduced length k whose image modulo 7 ^ m has lower left entry 0, with
2467 ^ k < 7 ^ m, has lower left entry 0 in SL(2, ℤ). -/
theorem lift_lower_left_eq_zero (m : ℕ) (u : FreeGroup (Fin 2))
    (hl : 2467 ^ u.toWord.length < 7 ^ m)
    (hu : ((wordRed m u : SL(2, ZMod (7 ^ m))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ m))) 1 0 = 0) :
    ((FreeGroup.lift ![ellipticSL, parabolicSL] u : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
  have h1 : ((((FreeGroup.lift ![ellipticSL, parabolicSL] u : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ZMod (7 ^ m)) = 0 := by
    simpa only [wordRed, MonoidHom.comp_apply, Matrix.SpecialLinearGroup.map_apply_coe,
      RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] using hu
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (7 ^ m)).mp h1
  have hb := abs_entry_le (rowBound_lift u) 1 0
  have hl' : (2467 : ℤ) ^ u.toWord.length < 7 ^ m := by exact_mod_cast hl
  refine Int.eq_zero_of_abs_lt_dvd (m := (7 : ℤ) ^ m) ?_ (lt_of_le_of_lt hb hl')
  exact_mod_cast h2

/-- Two matrices of SL(2, ℤ) with lower left entry 0 commute: both are ± [[1, t], [0, 1]]. -/
theorem commute_of_lower_left_eq_zero (A B : SL(2, ℤ))
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0) (hB : (B : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0) :
    A * B = B * A := by
  have dA := Matrix.SpecialLinearGroup.det_coe A
  have dB := Matrix.SpecialLinearGroup.det_coe B
  rw [Matrix.det_fin_two, hA, mul_zero, sub_zero] at dA
  rw [Matrix.det_fin_two, hB, mul_zero, sub_zero] at dB
  have eA : (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' dA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  have eB : (B : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (B : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' dB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one, hA, hB,
      eA, eB] <;> ring

/-- Two words in g, h whose matrices have lower left entry 0 commute in the free group. -/
theorem commute_of_lift_lower_left (u v : FreeGroup (Fin 2))
    (hu : ((FreeGroup.lift ![ellipticSL, parabolicSL] u : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0)
    (hv : ((FreeGroup.lift ![ellipticSL, parabolicSL] v : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0) :
    u * v = v * u := by
  apply quotientPair_free
  rw [map_mul, map_mul]
  exact commute_of_lower_left_eq_zero _ _ hu hv

/-- Words of reduced length at most l whose differences from one word of reduced length at most l
have upper triangular reductions modulo 7 ^ m are at most 4 l + 1, when 2467 ^ (2 l) < 7 ^ m. -/
theorem card_le_of_lower_left_differences (m l : ℕ) (hl : 2467 ^ (2 * l) < 7 ^ m)
    (S : Finset (FreeGroup (Fin 2))) (hS : ∀ w ∈ S, w.toWord.length ≤ l)
    (w₀ : FreeGroup (Fin 2)) (hw₀ : w₀.toWord.length ≤ l)
    (hc : ∀ w ∈ S, ((wordRed m (w₀⁻¹ * w) : SL(2, ZMod (7 ^ m))) :
      Matrix (Fin 2) (Fin 2) (ZMod (7 ^ m))) 1 0 = 0) :
    S.card ≤ 4 * l + 1 := by
  have hz : ∀ w ∈ S, ((FreeGroup.lift ![ellipticSL, parabolicSL] (w₀⁻¹ * w) : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
    intro w hw
    have h := FreeGroup.norm_mul_le w₀⁻¹ w
    rw [FreeGroup.norm_inv_eq] at h
    simp only [FreeGroup.norm] at h
    have hw' := hS w hw
    have hlen : (w₀⁻¹ * w).toWord.length ≤ 2 * l := by omega
    exact lift_lower_left_eq_zero m _
      (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hlen) hl) (hc w hw)
  obtain ⟨z, hzS⟩ := exists_zpowers_of_pairwise_commute
    ((fun w => w₀⁻¹ * w) '' (S : Set (FreeGroup (Fin 2)))) (by
      rintro _ ⟨w₁, h₁, rfl⟩ _ ⟨w₂, h₂, rfl⟩
      exact commute_of_lift_lower_left _ _ (hz w₁ h₁) (hz w₂ h₂))
  exact card_le_of_subset_zpowers S l hS w₀ z hw₀ fun w hw => hzS _ ⟨w, hw, rfl⟩

open Classical in
/-- In a coset of a subgroup H of SL(2, ℤ / 7 ^ (a + 1)) whose image modulo 7 ^ m is upper
triangular, the reduced words of length l are at most 4 l + 1, when 2467 ^ (2 l) < 7 ^ m. -/
theorem card_coset_le_of_upper_image (a m : ℕ) (hm : m ≤ a + 1) (l : ℕ)
    (hl : 2467 ^ (2 * l) < 7 ^ m) (H : Subgroup SL(2, ZMod (7 ^ (a + 1))))
    (hH : ∀ h ∈ H, ((Matrix.SpecialLinearGroup.map (ZMod.castHom (pow_dvd_pow 7 hm)
      (ZMod (7 ^ m))) h : SL(2, ZMod (7 ^ m))) : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ m))) 1 0 = 0)
    (x : SL(2, ZMod (7 ^ (a + 1)))) :
    ((wordSphere l).filter fun w =>
      wordRed (a + 1) w ∈ x • (H : Set SL(2, ZMod (7 ^ (a + 1))))).card ≤ 4 * l + 1 := by
  rcases ((wordSphere l).filter fun w =>
      wordRed (a + 1) w ∈ x • (H : Set SL(2, ZMod (7 ^ (a + 1))))).eq_empty_or_nonempty with
    he | ⟨w₀, hw₀⟩
  · rw [he, Finset.card_empty]
    exact Nat.zero_le _
  have hlen : ∀ w ∈ (wordSphere l).filter (fun w =>
      wordRed (a + 1) w ∈ x • (H : Set SL(2, ZMod (7 ^ (a + 1))))), w.toWord.length ≤ l :=
    fun w hw => ((mem_wordSphere _ _).mp (Finset.mem_filter.mp hw).1).le
  have hmem : ∀ w ∈ (wordSphere l).filter (fun w =>
      wordRed (a + 1) w ∈ x • (H : Set SL(2, ZMod (7 ^ (a + 1))))),
      x⁻¹ * wordRed (a + 1) w ∈ H := by
    intro w hw
    have h := (Finset.mem_filter.mp hw).2
    rw [mem_leftCoset_iff, SetLike.mem_coe] at h
    exact h
  refine card_le_of_lower_left_differences m l hl _ hlen w₀ (hlen w₀ hw₀) fun w hw => ?_
  have h := H.mul_mem (H.inv_mem (hmem w₀ hw₀)) (hmem w hw)
  have he : (x⁻¹ * wordRed (a + 1) w₀)⁻¹ * (x⁻¹ * wordRed (a + 1) w) =
      wordRed (a + 1) (w₀⁻¹ * w) := by
    rw [map_mul, map_inv]
    group
  rw [he] at h
  have h3 := hH _ h
  rwa [map_castHom_wordRed a m hm] at h3

end BorelImageEscape

end ZarembaSeven
