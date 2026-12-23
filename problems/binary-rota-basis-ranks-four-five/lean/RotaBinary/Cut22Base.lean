import RotaBinary.LineCollapse

/-!
# The cut (2,2) of row 2: exchange equations and the line test

Tools for `esGood_cut22`: every admissible half choice of a frame without `ESGood`
has zero mixed pairing, and two admissible choices that exchange two vectors of one class
against a fixed partner give one linear equation in the pairing `om` (`mixedPairing_exchange`).

* `perm4_exists`: four distinct indices are an ordering of `Fin 4`.
* `mu_zero_of_not`: without `ESGood`, an admissible choice has zero mixed pairing.
* `ex_w0`, `ex_w1`: the exchange equations (the two vectors of `w0`'s class, resp. of `w1`'s class).
* `ell_left`, `ell_right`, `ell_other`, `ell_both`: the class shadow read from class relations.
* `pz_of_om_two`: a vector pairing to zero with two independent P-parts has P-part zero (the
  line test of the line collapse); `pz_split`: of `y` and `y + w` one has P-part zero when
  `om y w = 0` and `om u w /= 0`.
* `om_cut22`: the P-parts of the two class-kernel vectors `C 0 + C 1`, `C 2 + C 3` of a basis of
  shape (2,2) are independent.

## decide sites

Inequalities of fixed indices of Fin 4; no other.
-/

set_option autoImplicit false

namespace RotaBinary

/-- Four distinct indices are an ordering of `Fin 4`. -/
theorem perm4_exists (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ π : Equiv.Perm (Fin 4), π 0 = a ∧ π 1 = b ∧ π 2 = c ∧ π 3 = d := by
  have hinj : Function.Injective (![a, b, c, d] : Fin 4 → Fin 4) := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  exact ⟨Equiv.ofBijective _ hinj.bijective_of_finite, rfl, rfl, rfl, rfl⟩

/-- A vector of row 1 other than `B 0` is off `P`. -/
theorem es_offB (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (j : Fin 4) (hj : j ≠ 0) :
    ¬ (B j 2 = 0 ∧ B j 3 = 0) := by
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
  exact h.2.2.2.2.1 k

/-- Without `ESGood`, an admissible half choice has zero mixed pairing. -/
theorem mu_zero_of_not (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (hn : ¬ ESGood B C)
    (j k k' l0 l1 l l' : Fin 4) (hj : j ≠ 0) (hk : k ≠ 0) (hk' : k' ≠ 0) (hjk : j ≠ k)
    (hjk' : j ≠ k') (hkk' : k ≠ k') (h01 : l0 ≠ l1) (h0l : l0 ≠ l) (h0l' : l0 ≠ l')
    (h1l : l1 ≠ l) (h1l' : l1 ≠ l') (hll : l ≠ l') (c1 : cls (C l1) = cls (B j))
    (c2 : B j ≠ C l1) (c3 : cls (C l0) ≠ cls (B j)) :
    mixedPairing (B k) (B k') (C l) (C l') = 0 := by
  by_contra hμ
  obtain ⟨β, b0, b1, b2, b3⟩ := perm4_exists 0 j k k' hj.symm hk.symm hk'.symm hjk hjk' hkk'
  obtain ⟨γ, g0, g1, g2, g3⟩ := perm4_exists l0 l1 l l' h01 h0l h0l' h1l h1l' hll
  refine hn (esGood_of_mu B C β γ b0 (by rw [g1, b1]; exact c1) (by rw [g1, b1]; exact c2)
    ?_ (by rw [b2, b3, g2, g3]; exact hμ))
  rw [g0, b1]
  exact omega_ne_of_cls _ _ (h.2.2.2.2.2.1 l0) (es_offB B C h j hj) c3

/-- The mixed pairing is symmetric in its second pair. -/
theorem mixedPairing_swap (b b' w w' : Fin 4 → ZMod 2) :
    mixedPairing b b' w w' = mixedPairing b b' w' w := by
  rw [mixedPairing_ell, mixedPairing_ell, add_comm]

/-- **Exchange of the two vectors of `w0`'s class**: `w1 = C a` fixed, `w0` runs over
`C r, C r'` of one class. -/
theorem ex_w0 (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (hn : ¬ ESGood B C)
    (j k k' a a' r r' : Fin 4) (hj : j ≠ 0) (hk : k ≠ 0) (hk' : k' ≠ 0) (hjk : j ≠ k)
    (hjk' : j ≠ k') (hkk' : k ≠ k') (haa : a ≠ a') (har : a ≠ r) (har' : a ≠ r')
    (hra : a' ≠ r) (hra' : a' ≠ r') (hrr : r ≠ r') (ca : cls (C a) = cls (B j))
    (ne : B j ≠ C a) (cr : cls (C r) ≠ cls (B j)) (crr : cls (C r) = cls (C r')) :
    om (C r + C r') (ell (B k) (B k') (C a')) = 0 := by
  have e1 := mu_zero_of_not B C h hn j k k' r a a' r' hj hk hk' hjk hjk' hkk' har.symm
    hra.symm hrr haa har' hra' ca ne cr
  have e2 := mu_zero_of_not B C h hn j k k' r' a a' r hj hk hk' hjk hjk' hkk' har'.symm
    hra'.symm hrr.symm haa har hra ca ne (by rwa [← crr])
  have ex := mixedPairing_exchange (B k) (B k') (C r) (C r') (C a')
    (congrArg Prod.fst crr) (congrArg Prod.snd crr)
  rw [mixedPairing_swap, e2, mixedPairing_swap, e1, add_zero] at ex
  exact ex.symm

/-- **Exchange of the two vectors of `w1`'s class**: `w0 = C r` fixed, `w1` runs over `C a, C a'`
(neither equal to `B j`). -/
theorem ex_w1 (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (hn : ¬ ESGood B C)
    (j k k' a a' r r' : Fin 4) (hj : j ≠ 0) (hk : k ≠ 0) (hk' : k' ≠ 0) (hjk : j ≠ k)
    (hjk' : j ≠ k') (hkk' : k ≠ k') (haa : a ≠ a') (har : a ≠ r) (har' : a ≠ r')
    (hra : a' ≠ r) (hra' : a' ≠ r') (hrr : r ≠ r') (ca : cls (C a) = cls (B j))
    (caa : cls (C a) = cls (C a')) (ne : B j ≠ C a) (ne' : B j ≠ C a')
    (cr : cls (C r) ≠ cls (B j)) :
    om (C a + C a') (ell (B k) (B k') (C r')) = 0 := by
  have e1 := mu_zero_of_not B C h hn j k k' r a a' r' hj hk hk' hjk hjk' hkk' har.symm
    hra.symm hrr haa har' hra' ca ne cr
  have e2 := mu_zero_of_not B C h hn j k k' r a' a r' hj hk hk' hjk hjk' hkk' hra.symm
    har.symm hrr haa.symm hra' har' (by rwa [← caa]) ne' cr
  have ex := mixedPairing_exchange (B k) (B k') (C a) (C a') (C r')
    (congrArg Prod.fst caa) (congrArg Prod.snd caa)
  rw [e2, e1, add_zero] at ex
  exact ex.symm

/-- The class shadow when the partner class is the class of `b` only. -/
theorem ell_left (b b' z : Fin 4 → ZMod 2) (ob' : ¬ (b' 2 = 0 ∧ b' 3 = 0))
    (oz : ¬ (z 2 = 0 ∧ z 3 = 0)) (hb : cls b = cls z) (hb' : cls b' ≠ cls z) :
    ell b b' z = b := by
  unfold ell
  rw [minor23_eq_zero b z hb, minor23_eq_one_cls b' z ob' oz hb']
  simp

/-- The class shadow when the partner class is the class of `b'` only. -/
theorem ell_right (b b' z : Fin 4 → ZMod 2) (ob : ¬ (b 2 = 0 ∧ b 3 = 0))
    (oz : ¬ (z 2 = 0 ∧ z 3 = 0)) (hb : cls b ≠ cls z) (hb' : cls b' = cls z) :
    ell b b' z = b' := by
  unfold ell
  rw [minor23_eq_zero b' z hb', minor23_eq_one_cls b z ob oz hb]
  simp

/-- The class shadow when the partner class is neither class. -/
theorem ell_other (b b' z : Fin 4 → ZMod 2) (ob : ¬ (b 2 = 0 ∧ b 3 = 0))
    (ob' : ¬ (b' 2 = 0 ∧ b' 3 = 0)) (oz : ¬ (z 2 = 0 ∧ z 3 = 0)) (hb : cls b ≠ cls z)
    (hb' : cls b' ≠ cls z) : ell b b' z = b + b' := by
  unfold ell
  rw [minor23_eq_one_cls b z ob oz hb, minor23_eq_one_cls b' z ob' oz hb']
  simp

/-- `om` is symmetric (characteristic 2). -/
theorem om_comm (s t : Fin 4 → ZMod 2) : om s t = om t s := by
  unfold om
  have two : (2 : ZMod 2) = 0 := rfl
  linear_combination (s 1 * t 0 - s 0 * t 1) * two

/-- `om` is additive in the second argument. -/
theorem om_add_right (s u v : Fin 4 → ZMod 2) : om s (u + v) = om s u + om s v := by
  rw [om_comm, om_add_left, om_comm u, om_comm v]

/-- `om` vanishes on the diagonal. -/
theorem om_self (s : Fin 4 → ZMod 2) : om s s = 0 := by
  unfold om
  ring

/-- **The line test.** A vector pairing to zero with two independent P-parts has P-part zero. -/
theorem pz_of_om_two (x u w : Fin 4 → ZMod 2) (hu : om x u = 0) (hw : om x w = 0)
    (huw : om u w ≠ 0) : PZ x := by
  unfold om at hu hw huw
  have e0 : x 0 * (u 1 * w 0 - u 0 * w 1) = 0 := by
    linear_combination (-(w 0)) * hu + u 0 * hw
  have e1 : x 1 * (u 1 * w 0 - u 0 * w 1) = 0 := by
    linear_combination (-(w 1)) * hu + u 1 * hw
  exact ⟨(mul_eq_zero.1 e0).resolve_right huw, (mul_eq_zero.1 e1).resolve_right huw⟩

/-- Of `y` and `y + w` one has P-part zero when `om y w = 0` and `om u w /= 0`. -/
theorem pz_split (y u w : Fin 4 → ZMod 2) (hw : om y w = 0) (huw : om u w ≠ 0) :
    PZ y ∨ PZ (y + w) := by
  by_cases hu : om y u = 0
  · exact Or.inl (pz_of_om_two y u w hu hw huw)
  · refine Or.inr (pz_of_om_two (y + w) u w ?_ ?_ huw)
    · rw [om_add_left, zmod_two_eq_one _ hu, om_comm, zmod_two_eq_one _ huw]
      rfl
    · rw [om_add_left, hw, om_self, add_zero]

/-- A vector with P-part zero and class zero is zero. -/
theorem eq_zero_of_pz (x : Fin 4 → ZMod 2) (hp : PZ x) (h2 : x 2 = 0) (h3 : x 3 = 0) :
    x = 0 :=
  eq_of_coords x 0 hp.1 hp.2 h2 h3

/-- The sum of two vectors of one class has class zero (coordinate 2). -/
theorem cls_sum_two (u v : Fin 4 → ZMod 2) (h : cls u = cls v) :
    (u + v) 2 = 0 ∧ (u + v) 3 = 0 := by
  have h2 : u 2 = v 2 := congrArg Prod.fst h
  have h3 : u 3 = v 3 := congrArg Prod.snd h
  simp only [Pi.add_apply, h2, h3]
  exact ⟨CharTwo.add_self_eq_zero _, CharTwo.add_self_eq_zero _⟩

/-- Two distinct vectors of one class: their sum has nonzero P-part. -/
theorem not_pz_sum_two (u v : Fin 4 → ZMod 2) (h : cls u = cls v) (hne : u ≠ v) :
    ¬ PZ (u + v) :=
  not_PZ_add u v (congrArg Prod.fst h) (congrArg Prod.snd h) hne

/-- **The P-parts of the two class-kernel vectors of a basis of shape (2,2) are independent.** -/
theorem om_cut22 (C : Fin 4 → Fin 4 → ZMod 2) (hC : LinearIndependent (ZMod 2) C)
    (h01 : cls (C 0) = cls (C 1)) (h23 : cls (C 2) = cls (C 3)) :
    om (C 0 + C 1) (C 2 + C 3) ≠ 0 := by
  intro e
  have n01 : C 0 ≠ C 1 := fun q => absurd (hC.injective q) (by decide)
  have n23 : C 2 ≠ C 3 := fun q => absurd (hC.injective q) (by decide)
  rcases om_eq_zero_cases _ _ e with hp | hp | ⟨e0, e1⟩
  · exact not_pz_sum_two _ _ h01 n01 hp
  · exact not_pz_sum_two _ _ h23 n23 hp
  · have z := eq_zero_of_pz (C 0 + C 1 + (C 2 + C 3))
      ⟨by simp only [Pi.add_apply] at e0 ⊢; rw [e0]; exact CharTwo.add_self_eq_zero _,
        by simp only [Pi.add_apply] at e1 ⊢; rw [e1]; exact CharTwo.add_self_eq_zero _⟩
      (by have := (cls_sum_two _ _ h01).1; have := (cls_sum_two _ _ h23).1
          simp only [Pi.add_apply] at *; simp [*])
      (by have := (cls_sum_two _ _ h01).2; have := (cls_sum_two _ _ h23).2
          simp only [Pi.add_apply] at *; simp [*])
    have := (Fintype.linearIndependent_iff.mp hC) ![1, 1, 1, 1] (by
      simpa [Fin.sum_univ_four, add_assoc] using z) 0
    exact absurd this (by decide)

end RotaBinary
