import BasesSpark.Sums

set_option autoImplicit false

/-!
# The bases of dimension `q ^ 2`
-/

namespace BasesSpark

open scoped InnerProductSpace ComplexConjugate

section Bases

variable {F : Type} [Field F] [Fintype F] {𝕜 : Type} [RCLike 𝕜]

/-- The vectors of the bases. -/
noncomputable def vec (χ : AddChar F 𝕜) (t a : F) (b : F × F) : EuclideanSpace 𝕜 (F × F) :=
  WithLp.toLp 2 fun x => (Fintype.card F : 𝕜)⁻¹ * χ (a * quad t x + dot b x)

theorem inner_vec (χ : AddChar F 𝕜) (t a a' : F) (b b' : F × F) :
    ⟪vec χ t a b, vec χ t a' b'⟫_𝕜 =
      (Fintype.card F : 𝕜)⁻¹ ^ 2 * esum χ t (a' - a) (b' - b) := by
  rw [PiLp.inner_apply, esum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [vec, RCLike.inner_apply, map_mul, conj_char, map_inv₀, map_natCast]
  have : χ ((a' - a) * quad t x + dot (b' - b) x) =
      χ (a' * quad t x + dot b' x) * χ (-(a * quad t x + dot b x)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp only [dot, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [this]
  ring

theorem card_ne_zero' : (Fintype.card F : 𝕜) ≠ 0 := by
  exact_mod_cast (Fintype.card_pos (α := F)).ne'

theorem orthonormal_vec {χ : AddChar F 𝕜} (hχ : χ ≠ 1) (t a : F) :
    Orthonormal 𝕜 (vec χ t a) := by
  classical
  rw [orthonormal_iff_ite]
  intro b b'
  rw [inner_vec, sub_self, esum_zero hχ]
  have hc := card_ne_zero' (F := F) (𝕜 := 𝕜)
  by_cases h : b = b'
  · subst h
    simp only [sub_self, if_true]
    field_simp
  · rw [if_neg h, if_neg (sub_ne_zero.2 (Ne.symm h)), mul_zero]

theorem exists_basis {χ : AddChar F 𝕜} (hχ : χ ≠ 1) (t a : F) :
    ∃ B : OrthonormalBasis (F × F) 𝕜 (EuclideanSpace 𝕜 (F × F)), ∀ b, B b = vec χ t a b := by
  have hv : Orthonormal 𝕜 ((Set.univ : Set (F × F)).domRestrict (vec χ t a)) :=
    (orthonormal_vec hχ t a).comp (fun i : (Set.univ : Set (F × F)) => (i : F × F))
      Subtype.val_injective
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨B, fun b => hB b (Set.mem_univ b)⟩

theorem norm_inner_vec {χ : AddChar F 𝕜} (hχ : χ ≠ 1) {t : F} (ht : ∀ x : F, x ^ 2 + x + t ≠ 0)
    {a a' : F} (h : a ≠ a') (b b' : F × F) :
    ‖⟪vec χ t a b, vec χ t a' b'⟫_𝕜‖ = 1 / Fintype.card F := by
  rw [inner_vec, norm_mul, norm_esum hχ ht (sub_ne_zero.2 (Ne.symm h)), norm_pow, norm_inv,
    RCLike.norm_natCast]
  have : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := F)).ne'
  field_simp

theorem norm_inner_single [DecidableEq F] (χ : AddChar F 𝕜) (t a : F) (b x : F × F) :
    ‖⟪vec χ t a b, EuclideanSpace.single x (1 : 𝕜)⟫_𝕜‖ = 1 / Fintype.card F := by
  rw [EuclideanSpace.inner_single_right]
  simp [vec]

/-- The linear dependence of `q + 1` columns. -/
theorem sum_vec [DecidableEq F] {χ : AddChar F 𝕜} (hχ : χ ≠ 1) {t : F}
    (ht : ∀ x : F, x ^ 2 + x + t ≠ 0) :
    ∑ a, vec χ t a 0 = EuclideanSpace.single (0 : F × F) (1 : 𝕜) := by
  have hc := card_ne_zero' (F := F) (𝕜 := 𝕜)
  ext x
  have h1 : (∑ a, vec χ t a 0 : EuclideanSpace 𝕜 (F × F)) x =
      ∑ a, (Fintype.card F : 𝕜)⁻¹ * χ (a * quad t x) := by
    simp [vec, dot]
  have h2 : ∑ a, χ (a * quad t x) = if quad t x = 0 then (Fintype.card F : 𝕜) else 0 := by
    rw [← sum_mul_char hχ]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_comm]
  rw [h1, ← Finset.mul_sum, h2, PiLp.single_apply]
  by_cases hx : x = 0
  · subst hx
    rw [if_pos (by simp [quad]), if_pos rfl, inv_mul_cancel₀ hc]
  · rw [if_neg fun h => hx (quad_eq_zero ht h), if_neg hx, mul_zero]

end Bases

section Dictionary

variable {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {κ : Type*}

/-- Fewer than `1 + 1 / μ` unit columns with coherence at most `μ` are linearly independent. -/
theorem linearIndependent_of_coherence {D : κ → E} {q : ℕ} (hq : 0 < q)
    (h1 : ∀ c, ‖D c‖ = 1) (h2 : ∀ c c', c ≠ c' → ‖⟪D c, D c'⟫_𝕜‖ ≤ 1 / q) (s : Finset κ)
    (hs : s.card ≤ q) : LinearIndependent 𝕜 fun c : s => D c := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hcon
  push Not at hcon
  obtain ⟨i0, hi0⟩ := hcon
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun c : s => ‖g c‖)
    ⟨i0, Finset.mem_univ i0⟩
  have hgi : 0 < ‖g i‖ := (norm_pos_iff.2 hi0).trans_le (hi i0 (Finset.mem_univ _))
  have h3 : ⟪D i, ∑ c, g c • D c⟫_𝕜 = 0 := by rw [hg, inner_zero_right]
  rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h3
  simp only [inner_smul_right] at h3
  rw [inner_self_eq_norm_sq_to_K, h1] at h3
  have h4 : g i = -∑ c ∈ Finset.univ.erase i, g c * ⟪D i, D c⟫_𝕜 := by
    have := eq_neg_of_add_eq_zero_left h3
    simpa using this
  have h5 : ‖g i‖ ≤ ∑ c ∈ Finset.univ.erase i, ‖g i‖ * (1 / q) := by
    conv_lhs => rw [h4, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
    rw [norm_mul]
    refine mul_le_mul (hi c (Finset.mem_univ c)) (h2 _ _ fun h => ?_) (norm_nonneg _)
      (norm_nonneg _)
    exact (Finset.ne_of_mem_erase hc) (Subtype.ext h.symm)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul] at h5
  have hpos : 0 < s.card := Finset.card_pos.2 ⟨i, i.2⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h6 : ((s.card - 1 : ℕ) : ℝ) * (1 / q) < 1 := by
    rw [mul_one_div, div_lt_one hq']
    exact_mod_cast (by omega : s.card - 1 < q)
  nlinarith

end Dictionary

/-- The construction over a finite field with a nontrivial additive character. -/
theorem extremal_of_char {F : Type} [Field F] [Fintype F] {𝕜 : Type} [RCLike 𝕜]
    {χ : AddChar F 𝕜} (hχ : χ ≠ 1) {L : ℕ} (hL : L = Fintype.card F + 1) :
    Extremal 𝕜 L ((L - 1) ^ 2) := by
  classical
  obtain ⟨t, ht⟩ := exists_no_root (F := F)
  choose B0 hB0 using fun a : F => exists_basis hχ t a
  let e : Fin L ≃ Option F := (finCongr (by rw [hL, Fintype.card_option])).trans
    (Fintype.equivFin (Option F)).symm
  let B1 : Option F → OrthonormalBasis (F × F) 𝕜 (EuclideanSpace 𝕜 (F × F)) := fun o =>
    o.elim (EuclideanSpace.basisFun (F × F) 𝕜) B0
  let B2 : Fin L → OrthonormalBasis (F × F) 𝕜 (EuclideanSpace 𝕜 (F × F)) := fun l => B1 (e l)
  have hs : ∀ a b, B1 (some a) b = vec χ t a b := fun a b => hB0 a b
  have hn : ∀ x, B1 none x = EuclideanSpace.single x (1 : 𝕜) := fun x => by simp [B1]
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := by positivity
  have hL1 : (L : ℝ) - 1 = Fintype.card F := by rw [hL]; push_cast; ring
  have hunit : ∀ c, ‖union B2 c‖ = 1 := fun c => (B1 (e c.1)).orthonormal.1 c.2
  have hcoh : ∀ c c', c ≠ c' → ‖⟪union B2 c, union B2 c'⟫_𝕜‖ ≤
      1 / Fintype.card F := by
    rintro ⟨l, i⟩ ⟨l', i'⟩ hne
    simp only [union, B2]
    by_cases hl : l = l'
    · subst hl
      have hi : i ≠ i' := fun h => hne (by rw [h])
      rw [(B1 (e l)).orthonormal.2 hi, norm_zero]
      positivity
    · have hel : e l ≠ e l' := fun h => hl (e.injective h)
      rcases h1 : e l with - | a <;> rcases h2 : e l' with - | a'
      · exact absurd (h1.trans h2.symm) hel
      · rw [hn, hs, norm_inner_symm, norm_inner_single]
      · rw [hn, hs, norm_inner_single]
      · rw [hs, hs, norm_inner_vec hχ ht fun h => hel (by rw [h1, h2, h])]
  refine ⟨F × F, inferInstance, B2, L, 1 / ((L : ℝ) - 1), ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    rfl, rfl, ?_⟩
  · rw [Fintype.card_prod, hL, Nat.add_sub_cancel, sq]
  · -- the dependent columns
    let D : Option F → Fin L × (F × F) := fun o => (e.symm o, 0)
    have hD : Function.Injective D := fun o o' h => e.symm.injective (congrArg Prod.fst h)
    refine ⟨Finset.univ.map ⟨D, hD⟩, ?_, fun hli => ?_⟩
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_option, hL]
    · have hli2 : LinearIndependent 𝕜 fun o : Option F => B1 o 0 := by
        have hcomp := hli.comp (fun o : Option F => (⟨D o, by simp⟩ :
          (Finset.univ.map ⟨D, hD⟩ : Finset (Fin L × (F × F))))) fun o o' h =>
            hD (congrArg Subtype.val h)
        have hfun : (fun o : Option F => B1 o 0) =
            (fun c : (Finset.univ.map ⟨D, hD⟩ : Finset (Fin L × (F × F))) =>
              union B2 c) ∘ fun o : Option F => ⟨D o, by simp⟩ := by
          funext o
          simp [union, D, B2]
        rw [hfun]
        exact hcomp
      have hzero : ∑ o : Option F, (o.elim (-1 : 𝕜) fun _ => 1) • B1 o 0 = 0 := by
        rw [Fintype.sum_option]
        simp only [Option.elim_none, Option.elim_some, one_smul, hn, hs]
        rw [sum_vec hχ ht, neg_smul, one_smul, neg_add_cancel]
      have := Fintype.linearIndependent_iff.1 hli2 _ hzero none
      simp at this
  · rintro k ⟨s, rfl, hdep⟩
    by_contra hlt
    push Not at hlt
    exact hdep (linearIndependent_of_coherence (by omega) hunit hcoh s (by omega))
  · refine ⟨(e.symm (some 0), 0), (e.symm (some 1), 0), ?_, ?_⟩
    · intro h
      have := e.symm.injective (congrArg Prod.fst h)
      simp at this
    · simp only [union, B2, Equiv.apply_symm_apply, hs]
      rw [norm_inner_vec hχ ht zero_ne_one, hL1]
  · rintro r ⟨c, c', hne, rfl⟩
    rw [hL1]
    exact hcoh c c' hne
  · rw [hL1, hL]
    push_cast
    field_simp

/-- A field of two-power order has a nontrivial real additive character. -/
theorem exists_real_char (F : Type) [Field F] [CharP F 2] : ∃ χ : AddChar F ℝ, χ ≠ 1 := by
  let _ := ZMod.algebra F 2
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual (ZMod 2) F, f 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) (1 : F)).1 hcon)
  have hz : ((-1 : ℝ)) ^ 2 = 1 := by norm_num
  refine ⟨(AddChar.zmodChar 2 hz).compAddMonoidHom f.toAddMonoidHom, fun h => ?_⟩
  have h1 := DFunLike.congr_fun h (1 : F)
  have h2 : f 1 = 1 := by
    have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact this _ hf
  have h3 : AddChar.zmodChar 2 hz (f 1) = -1 := by
    rw [h2, AddChar.zmodChar_apply, ZMod.val_one]
    norm_num
  have h4 : AddChar.zmodChar 2 hz (f 1) = 1 := h1
  rw [h3] at h4
  norm_num at h4

/-- Prime powers over the complex numbers. -/
theorem extremal_complex_primePow {L : ℕ} (hL : 3 ≤ L) (hpp : IsPrimePow (L - 1)) :
    Extremal ℂ L ((L - 1) ^ 2) := by
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff _).1 hpp
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne']
  obtain ⟨χ, hχ⟩ := AddChar.exists_apply_ne_zero.2 (one_ne_zero (α := GaloisField p k))
  refine extremal_of_char (F := GaloisField p k) (χ := χ) (fun h => hχ ?_) ?_
  · rw [h, AddChar.one_apply]
  · rw [hcard, hpk]; omega

/-- Powers of two over the real numbers. -/
theorem extremal_real_twoPow {L r : ℕ} (hL : 3 ≤ L) (hr : L - 1 = 2 ^ r) :
    Extremal ℝ L ((L - 1) ^ 2) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hr
    omega
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 r) = 2 ^ r := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 r hr0]
  obtain ⟨χ, hχ⟩ := exists_real_char (GaloisField 2 r)
  exact extremal_of_char hχ (by rw [hcard, ← hr]; omega)

end BasesSpark
