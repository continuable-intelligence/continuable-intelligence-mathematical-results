import RotaBinary.Cut22Base

/-!
# The cut (2,2) of row 2: the four row-1 types

Row 2 of shape (2,2): `C 0, C 1` of class sigma, `C 2, C 3` of class tau. Row 1 in
one of the types relative to the cut (rho = sigma + tau): ABG (`cut22_T1`), (sigma sigma tau)
(`cut22_T2`), (sigma sigma rho) (`cut22_T3`), (rho rho sigma) (`cut22_T4`); the mirror
sigma <-> tau is a reindexing of `C` (`esGood_cut22`, next module).

Each proof is one law: without `ESGood`, the exchange equations (`ex_w0_any`, `ex_w1_any`) put
the class-kernel vector of row 1 on the line test `pz_of_om_two` against the two class-kernel
vectors of row 2 (**line collapse**), which contradicts the basis of row 1; with a common vector
(at most one, `es_common_unique`), the base equation of the choice through it forces a second
common vector, a second P-part zero (`es_pz_BC`) or a coordinate vector of row 0 on an edge
through the common vector (`pz_coord`).

## decide sites

Inequalities of fixed indices of Fin 4; no other.
-/

set_option autoImplicit false

namespace RotaBinary

/-- `ex_w0` with `w1` chosen among the two vectors of its class (one differs from `B j`). -/
theorem ex_w0_any (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (hn : ¬ ESGood B C)
    (j k k' a a' r r' : Fin 4)
    (hd : j ≠ 0 ∧ k ≠ 0 ∧ k' ≠ 0 ∧ j ≠ k ∧ j ≠ k' ∧ k ≠ k' ∧ a ≠ a' ∧ a ≠ r ∧ a ≠ r' ∧ a' ≠ r ∧
      a' ≠ r' ∧ r ≠ r')
    (ca : cls (C a) = cls (B j)) (caa : cls (C a) = cls (C a')) (cr : cls (C r) ≠ cls (B j))
    (crr : cls (C r) = cls (C r')) :
    om (C r + C r') (ell (B k) (B k') (C a')) = 0 := by
  obtain ⟨hj, hk, hk', hjk, hjk', hkk', haa, har, har', hra, hra', hrr⟩ := hd
  have hC : C a ≠ C a' := fun e => haa (h.2.1.injective e)
  by_cases e : B j = C a
  · have ne' : B j ≠ C a' := fun e' => hC (e.symm.trans e')
    have := ex_w0 B C h hn j k k' a' a r r' hj hk hk' hjk hjk' hkk' haa.symm hra hra' har har'
      hrr (by rw [← caa]; exact ca) ne' cr crr
    rwa [ell_cls _ _ (C a) (C a') (congrArg Prod.fst caa) (congrArg Prod.snd caa)] at this
  · exact ex_w0 B C h hn j k k' a a' r r' hj hk hk' hjk hjk' hkk' haa har har' hra hra' hrr ca e
      cr crr

/-- `ex_w1` with the index hypotheses bundled. -/
theorem ex_w1_any (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (hn : ¬ ESGood B C)
    (j k k' a a' r r' : Fin 4)
    (hd : j ≠ 0 ∧ k ≠ 0 ∧ k' ≠ 0 ∧ j ≠ k ∧ j ≠ k' ∧ k ≠ k' ∧ a ≠ a' ∧ a ≠ r ∧ a ≠ r' ∧ a' ≠ r ∧
      a' ≠ r' ∧ r ≠ r')
    (ca : cls (C a) = cls (B j)) (caa : cls (C a) = cls (C a')) (ne : B j ≠ C a)
    (ne' : B j ≠ C a') (cr : cls (C r) ≠ cls (B j)) :
    om (C a + C a') (ell (B k) (B k') (C r')) = 0 := by
  obtain ⟨hj, hk, hk', hjk, hjk', hkk', haa, har, har', hra, hra', hrr⟩ := hd
  exact ex_w1 B C h hn j k k' a a' r r' hj hk hk' hjk hjk' hkk' haa har har' hra hra' hrr ca caa
    ne ne' cr

/-- One admissible choice, read through the class shadow. -/
theorem mu0 (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (hn : ¬ ESGood B C)
    (j k k' l0 l1 l l' : Fin 4)
    (hd : j ≠ 0 ∧ k ≠ 0 ∧ k' ≠ 0 ∧ j ≠ k ∧ j ≠ k' ∧ k ≠ k' ∧ l0 ≠ l1 ∧ l0 ≠ l ∧ l0 ≠ l' ∧
      l1 ≠ l ∧ l1 ≠ l' ∧ l ≠ l')
    (c1 : cls (C l1) = cls (B j)) (c2 : B j ≠ C l1) (c3 : cls (C l0) ≠ cls (B j)) :
    om (C l) (ell (B k) (B k') (C l')) + om (C l') (ell (B k) (B k') (C l)) = 0 := by
  obtain ⟨hj, hk, hk', hjk, hjk', hkk', h01, h0l, h0l', h1l, h1l', hll⟩ := hd
  rw [← mixedPairing_ell]
  exact mu_zero_of_not B C h hn j k k' l0 l1 l l' hj hk hk' hjk hjk' hkk' h01 h0l h0l' h1l h1l'
    hll c1 c2 c3

/-- A common vector has nonzero P-part. -/
theorem common_not_pz (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (i l : Fin 4)
    (hv : B i = C l) : ¬ PZ (B i) :=
  fun p => es_pz_BC B C h i l p (hv ▸ p)

/-- Two vectors of P with zero pairing and nonzero P-parts have equal P-parts. -/
theorem pp_eq_of_om (s t : Fin 4 → ZMod 2) (h : om s t = 0) (hs : ¬ PZ s) (ht : ¬ PZ t) :
    s 0 = t 0 ∧ s 1 = t 1 := by
  rcases om_eq_zero_cases s t h with p | p | p
  · exact (hs p).elim
  · exact (ht p).elim
  · exact p

/-- `om` reads only the P-part of its second argument. -/
theorem om_congr_right (s t t' : Fin 4 → ZMod 2) (h : t 0 = t' 0 ∧ t 1 = t' 1) :
    om s t = om s t' := by
  unfold om
  rw [h.1, h.2]

/-- Of `x` and `x'` one has P-part zero when both pair to zero with `w` and their pairings
with `u` add up to `om w u` (`om u w /= 0`). -/
theorem pz_pair (u w x x' : Fin 4 → ZMod 2) (hw : om x w = 0) (hw' : om x' w = 0)
    (hu : om x u + om x' u = om w u) (huw : om u w ≠ 0) : PZ x ∨ PZ x' := by
  by_cases h0 : om x u = 0
  · exact Or.inl (pz_of_om_two x u w h0 hw huw)
  · refine Or.inr (pz_of_om_two x' u w ?_ hw' huw)
    rw [zmod_two_eq_one _ h0, om_comm w u, zmod_two_eq_one _ huw] at hu
    linear_combination hu

/-- **Type (sigma sigma tau).** -/
theorem cut22_T2 (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (hσ : cls (C 0) = cls (C 1)) (hτ : cls (C 2) = cls (C 3)) (hστ : cls (C 0) ≠ cls (C 2))
    (b1 : cls (B 1) = cls (C 0)) (b2 : cls (B 2) = cls (C 0)) (b3 : cls (B 3) = cls (C 2)) :
    ESGood B C := by
  by_contra hn
  have oC := h.2.2.2.2.2.1
  have oB := es_offB B C h
  have e1 := ex_w0_any B C h hn 1 2 3 0 1 2 3 (by decide) b1.symm hσ
    (by rw [b1]; exact fun e => hστ e.symm) hτ
  rw [ell_left (B 2) (B 3) (C 1) (oB 3 (by decide)) (oC 1) (b2.trans hσ)
    (by rw [b3, ← hσ]; exact fun e => hστ e.symm)] at e1
  have e2 := ex_w0_any B C h hn 2 1 3 0 1 2 3 (by decide) b2.symm hσ
    (by rw [b2]; exact fun e => hστ e.symm) hτ
  rw [ell_left (B 1) (B 3) (C 1) (oB 3 (by decide)) (oC 1) (b1.trans hσ)
    (by rw [b3, ← hσ]; exact fun e => hστ e.symm)] at e2
  have e3 := ex_w0_any B C h hn 3 1 2 2 3 0 1 (by decide) b3.symm hτ (by rw [b3]; exact hστ) hσ
  rw [ell_other (B 1) (B 2) (C 3) (oB 1 (by decide)) (oB 2 (by decide)) (oC 3)
    (by rw [b1, ← hτ]; exact hστ) (by rw [b2, ← hτ]; exact hστ)] at e3
  have p : PZ (B 1 + B 2) := pz_of_om_two (B 1 + B 2) (C 0 + C 1) (C 2 + C 3)
    (by rw [om_comm]; exact e3) (by rw [om_comm, om_add_right, e2, e1, add_zero])
    (om_cut22 C h.2.1 hσ hτ)
  exact not_pz_sum_two (B 1) (B 2) (b1.trans b2.symm)
    (fun q => absurd (h.1.injective q) (by decide)) p

/-- `P`-parts equal: the sum has P-part zero. -/
theorem pz_add_of_pp (s t : Fin 4 → ZMod 2) (h : s 0 = t 0 ∧ s 1 = t 1) : PZ (s + t) :=
  ⟨by simp only [Pi.add_apply, h.1]; exact CharTwo.add_self_eq_zero _,
    by simp only [Pi.add_apply, h.2]; exact CharTwo.add_self_eq_zero _⟩

/-- Three off-plane vectors with pairwise distinct classes have class sum zero (the line test in
the class plane: the sum pairs to zero with two independent classes). -/
theorem cls_three_sum (u v w : Fin 4 → ZMod 2) (ou : ¬ (u 2 = 0 ∧ u 3 = 0))
    (ov : ¬ (v 2 = 0 ∧ v 3 = 0)) (ow : ¬ (w 2 = 0 ∧ w 3 = 0)) (huv : cls u ≠ cls v)
    (huw : cls u ≠ cls w) (hvw : cls v ≠ cls w) : (u + v + w) 2 = 0 ∧ (u + v + w) 3 = 0 := by
  have m1 := minor23_eq_one_cls u v ou ov huv
  have m2 := minor23_eq_one_cls u w ou ow huw
  have m3 := minor23_eq_one_cls v w ov ow hvw
  unfold minor2 at m1 m2 m3
  have two : (2 : ZMod 2) = 0 := rfl
  have E1 : u 2 * (u 3 + v 3 + w 3) - u 3 * (u 2 + v 2 + w 2) = 0 := by
    linear_combination m1 + m2 + two
  have E2 : v 2 * (u 3 + v 3 + w 3) - v 3 * (u 2 + v 2 + w 2) = 0 := by
    linear_combination -m1 + m3
  simp only [Pi.add_apply]
  exact ⟨by linear_combination v 2 * E1 - u 2 * E2 - (u 2 + v 2 + w 2) * m1,
    by linear_combination v 3 * E1 - u 3 * E2 - (u 3 + v 3 + w 3) * m1⟩

/-- **Type (sigma sigma rho).** `B 1` is not common; `B 2` may be the common vector `C 0`. -/
theorem cut22_T3 (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (hσ : cls (C 0) = cls (C 1)) (hτ : cls (C 2) = cls (C 3)) (hστ : cls (C 0) ≠ cls (C 2))
    (b1 : cls (B 1) = cls (C 0)) (b2 : cls (B 2) = cls (C 0)) (b3a : cls (B 3) ≠ cls (C 0))
    (b3b : cls (B 3) ≠ cls (C 2)) (n10 : B 1 ≠ C 0) (n11 : B 1 ≠ C 1) (n21 : B 2 ≠ C 1) :
    ESGood B C := by
  by_contra hn
  have oC := h.2.2.2.2.2.1
  have oB := es_offB B C h
  have two : (2 : ZMod 2) = 0 := rfl
  have huw := om_cut22 C h.2.1 hσ hτ
  have c21 : cls (C 2) ≠ cls (B 1) := by rw [b1]; exact fun e => hστ e.symm
  have c22 : cls (C 2) ≠ cls (B 2) := by rw [b2]; exact fun e => hστ e.symm
  have e1 := ex_w0_any B C h hn 1 2 3 0 1 2 3 (by decide) b1.symm hσ c21 hτ
  rw [ell_left (B 2) (B 3) (C 1) (oB 3 (by decide)) (oC 1) (b2.trans hσ)
    (by rw [← hσ]; exact b3a)] at e1
  have e2 := ex_w0_any B C h hn 2 1 3 0 1 2 3 (by decide) b2.symm hσ c22 hτ
  rw [ell_left (B 1) (B 3) (C 1) (oB 3 (by decide)) (oC 1) (b1.trans hσ)
    (by rw [← hσ]; exact b3a)] at e2
  have npd : ¬ PZ (B 1 + B 2) := not_pz_sum_two (B 1) (B 2) (b1.trans b2.symm)
    (fun q => absurd (h.1.injective q) (by decide))
  have ell3 : ∀ k : Fin 4, k ≠ 0 → cls (B k) = cls (C 0) →
      ell (B k) (B 3) (C 3) = B k + B 3 := fun k hk bk =>
    ell_other (B k) (B 3) (C 3) (oB k hk) (oB 3 (by decide)) (oC 3)
      (by rw [bk, ← hτ]; exact hστ) (by rw [← hτ]; exact b3b)
  have ell0 : ∀ k : Fin 4, k ≠ 0 → cls (B k) = cls (C 0) → ell (B k) (B 3) (C 0) = B k :=
    fun k _ bk => ell_left (B k) (B 3) (C 0) (oB 3 (by decide)) (oC 0) bk b3a
  by_cases e : B 2 = C 0
  · have npW : ¬ PZ (C 2 + C 3) := not_pz_sum_two (C 2) (C 3) hτ
      (fun q => absurd (h.2.1.injective q) (by decide))
    have pW2 := pp_eq_of_om (C 2 + C 3) (B 2) e1 npW (common_not_pz B C h 2 0 e)
    have pB1 : PZ (B 1) := by
      rcases om_eq_zero_cases _ _ e2 with p | p | p
      · exact (npW p).elim
      · exact p
      · exact (npd (pz_add_of_pp (B 1) (B 2)
          ⟨p.1.symm.trans pW2.1, p.2.symm.trans pW2.2⟩)).elim
    have base1 := mu0 B C h hn 1 2 3 2 1 0 3 (by decide) (by rw [b1, hσ]) n11 c21
    rw [ell3 2 (by decide) b2, ell0 2 (by decide) b2, ← e, om_add_right, om_self,
      zero_add] at base1
    have base2 := mu0 B C h hn 2 1 3 2 1 0 3 (by decide) (by rw [b2, hσ]) n21 c22
    rw [ell3 1 (by decide) b1, ell0 1 (by decide) b1, ← e, om_add_right,
      om_pz_right pB1, om_pz_right pB1, zero_add, add_zero] at base2
    have h3W : om (C 3) (C 2 + C 3) = 0 := by
      rw [om_congr_right (C 3) (C 2 + C 3) (B 2) pW2]
      linear_combination base1 - base2
    have h2W : om (C 2) (C 2 + C 3) = 0 := by
      have q : om (C 2) (C 2 + C 3) = om (C 3) (C 2 + C 3) := by
        rw [om_add_right, om_add_right, om_self, om_self, zero_add, add_zero, om_comm]
      rw [q, h3W]
    rcases pz_pair (C 0 + C 1) (C 2 + C 3) (C 2) (C 3) h2W h3W (by rw [om_add_left]) huw with
      p | p
    · exact es_pz_BC B C h 1 2 pB1 p
    · exact es_pz_BC B C h 1 3 pB1 p
  · have d1 := ex_w1_any B C h hn 1 2 3 0 1 2 3 (by decide) b1.symm hσ n10 n11 c21
    rw [ell3 2 (by decide) b2, om_add_right] at d1
    have d2 := ex_w1_any B C h hn 2 1 3 0 1 2 3 (by decide) b2.symm hσ e n21 c22
    rw [ell3 1 (by decide) b1, om_add_right] at d2
    refine npd (pz_of_om_two (B 1 + B 2) (C 0 + C 1) (C 2 + C 3) ?_ ?_ huw)
    · rw [om_comm, om_add_right]
      linear_combination d1 + d2 - om (C 0 + C 1) (B 3) * two
    · rw [om_comm, om_add_right, e1, e2, add_zero]

/-- **Type ABG.** `B 2` is not common; `B 1` may be the common vector `C 0`. -/
theorem cut22_T1 (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (hσ : cls (C 0) = cls (C 1)) (hτ : cls (C 2) = cls (C 3)) (hστ : cls (C 0) ≠ cls (C 2))
    (b1 : cls (B 1) = cls (C 0)) (b2 : cls (B 2) = cls (C 2)) (b3a : cls (B 3) ≠ cls (C 0))
    (b3b : cls (B 3) ≠ cls (C 2)) (n11 : B 1 ≠ C 1) (n22 : B 2 ≠ C 2) (n23 : B 2 ≠ C 3) :
    ESGood B C := by
  by_contra hn
  have oC := h.2.2.2.2.2.1
  have oB := es_offB B C h
  have two : (2 : ZMod 2) = 0 := rfl
  have huw := om_cut22 C h.2.1 hσ hτ
  have c21 : cls (C 2) ≠ cls (B 1) := by rw [b1]; exact fun e => hστ e.symm
  have c02 : cls (C 0) ≠ cls (B 2) := by rw [b2]; exact hστ
  have eA := ex_w0_any B C h hn 1 2 3 0 1 2 3 (by decide) b1.symm hσ c21 hτ
  rw [ell_other (B 2) (B 3) (C 1) (oB 2 (by decide)) (oB 3 (by decide)) (oC 1)
    (by rw [b2, ← hσ]; exact fun e => hστ e.symm) (by rw [← hσ]; exact b3a)] at eA
  have eB := ex_w0_any B C h hn 2 1 3 2 3 0 1 (by decide) b2.symm hτ c02 hσ
  rw [ell_other (B 1) (B 3) (C 3) (oB 1 (by decide)) (oB 3 (by decide)) (oC 3)
    (by rw [b1, ← hτ]; exact hστ) (by rw [← hτ]; exact b3b)] at eB
  have eC := ex_w1_any B C h hn 2 1 3 2 3 0 1 (by decide) b2.symm hτ n22 n23 c02
  rw [ell_left (B 1) (B 3) (C 1) (oB 3 (by decide)) (oC 1) (b1.trans hσ)
    (by rw [← hσ]; exact b3a)] at eC
  by_cases e : B 1 = C 0
  · have npW : ¬ PZ (C 2 + C 3) := not_pz_sum_two (C 2) (C 3) hτ
      (fun q => absurd (h.2.1.injective q) (by decide))
    have pW1 := pp_eq_of_om (C 2 + C 3) (B 1) eC npW (common_not_pz B C h 1 0 e)
    have cW : ∀ x, om x (C 2 + C 3) = om x (B 1) := fun x => om_congr_right x _ _ pW1
    have base := mu0 B C h hn 2 1 3 1 2 0 3 (by decide) b2.symm n22
      (by rw [← hσ, b2]; exact hστ)
    rw [ell_other (B 1) (B 3) (C 3) (oB 1 (by decide)) (oB 3 (by decide)) (oC 3)
      (by rw [b1, ← hτ]; exact hστ) (by rw [← hτ]; exact b3b),
      ell_left (B 1) (B 3) (C 0) (oB 3 (by decide)) (oC 0) b1 b3a, ← e, om_add_right,
      om_self, zero_add, om_comm (B 1) (B 3)] at base
    have eA' : om (B 2 + B 3) (C 2 + C 3) = 0 := by rw [om_comm]; exact eA
    rw [cW, om_add_left] at eA'
    have hx' : om (C 3 + B 2) (C 2 + C 3) = 0 := by
      rw [cW, om_add_left]
      linear_combination base + eA' - om (B 3) (B 1) * two
    have hx : om (C 2 + B 2) (C 2 + C 3) = 0 := by
      have q : om (C 2 + B 2) (C 2 + C 3) =
          om (C 3 + B 2) (C 2 + C 3) + om (C 2 + C 3) (C 2 + C 3) := by
        simp only [om_add_left]
        linear_combination (-(om (C 3) (C 2 + C 3))) * two
      rw [q, hx', om_self, add_zero]
    rcases pz_pair (C 0 + C 1) (C 2 + C 3) (C 2 + B 2) (C 3 + B 2) hx hx'
      (by simp only [om_add_left]; linear_combination om (B 2) (C 0 + C 1) * two) huw with p | p
    · exact not_pz_sum_two (C 2) (B 2) b2.symm (fun q => n22 q.symm) p
    · exact not_pz_sum_two (C 3) (B 2) (hτ.symm.trans b2.symm) (fun q => n23 q.symm) p
  · have eD := ex_w1_any B C h hn 1 2 3 0 1 2 3 (by decide) b1.symm hσ e n11 c21
    rw [ell_left (B 2) (B 3) (C 3) (oB 3 (by decide)) (oC 3) (b2.trans hτ)
      (by rw [← hτ]; exact b3b)] at eD
    rw [om_add_right] at eA eB
    have hs := cls_three_sum (B 1) (B 2) (B 3) (oB 1 (by decide)) (oB 2 (by decide))
      (oB 3 (by decide)) (by rw [b1, b2]; exact hστ) (by rw [b1]; exact fun e => b3a e.symm)
      (by rw [b2]; exact fun e => b3b e.symm)
    refine sum_three_ne B h.1 (eq_zero_of_pz _ (pz_of_om_two _ (C 0 + C 1) (C 2 + C 3) ?_ ?_ huw)
      hs.1 hs.2)
    · rw [om_comm, om_add_right, om_add_right]
      linear_combination eB + eD
    · rw [om_comm, om_add_right, om_add_right]
      linear_combination eC + eA

/-- A common vector `B i = C l` and a coordinate vector of row 0 on one edge `span (C l, C l')` of
row 2 contradict `EdgeSparse`. -/
theorem es_edge_C (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (i l l' : Fin 4) (hll : l ≠ l')
    (hv : B i = C l) (x : Fin 4 → ZMod 2) (hx : x = C l + C l' ∨ x = C l') (k : Fin 4)
    (hk : x = coordRow k) : False := by
  obtain ⟨-, -, -, -, -, -, hE⟩ := h
  refine hE 2 l l' hll 1 i 0 k (by decide) (by decide) (Or.inl (by decide)) ⟨?_, ?_⟩
  · change B i ∈ Submodule.span (ZMod 2) {C l, C l'}
    rw [hv]
    exact Submodule.subset_span (Set.mem_insert _ _)
  · change coordRow k ∈ Submodule.span (ZMod 2) {C l, C l'}
    rw [← hk]
    rcases hx with hx | hx <;> rw [hx]
    · exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

/-- A common vector `B i = C l` and a coordinate vector of row 0 on one edge `span (B i, B i')` of
row 1 contradict `EdgeSparse`. -/
theorem es_edge_B (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (i i' l : Fin 4) (hii : i ≠ i')
    (hv : B i = C l) (k : Fin 4) (hk : B i + B i' = coordRow k) : False := by
  obtain ⟨-, -, -, -, -, -, hE⟩ := h
  refine hE 1 i i' hii 2 l 0 k (by decide) (by decide) (Or.inl (by decide)) ⟨?_, ?_⟩
  · change C l ∈ Submodule.span (ZMod 2) {B i, B i'}
    rw [← hv]
    exact Submodule.subset_span (Set.mem_insert _ _)
  · change coordRow k ∈ Submodule.span (ZMod 2) {B i, B i'}
    rw [← hk]
    exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))

/-- Adding an off-plane vector changes the class. -/
theorem cls_ne_of_add (x y v : Fin 4 → ZMod 2) (ov : ¬ (v 2 = 0 ∧ v 3 = 0))
    (h2 : x 2 = y 2 + v 2) (h3 : x 3 = y 3 + v 3) : cls x ≠ cls y := by
  intro hc
  apply ov
  have a : x 2 = y 2 := congrArg Prod.fst hc
  have b : x 3 = y 3 := congrArg Prod.snd hc
  rw [h2] at a
  rw [h3] at b
  exact ⟨by linear_combination a, by linear_combination b⟩

/-- The sum of two vectors of distinct classes is off `P`. -/
theorem off_add (u v : Fin 4 → ZMod 2) (h : cls u ≠ cls v) :
    ¬ ((u + v) 2 = 0 ∧ (u + v) 3 = 0) := by
  rintro ⟨a, b⟩
  simp only [Pi.add_apply] at a b
  exact h (Prod.ext (zmod_two_eq_of_add _ _ a) (zmod_two_eq_of_add _ _ b))

/-- **The common branch of type (rho rho sigma).** `B 3 = C 0` and `C 0 + C r` has P-part zero:
the P-part of `B 3` is one of the three distinct P-parts of `B 0`, `C r + C r'`, `C 0 + C 1`
(`pparts_cover`), and each gives a second P-part zero of another class on an edge through the
common vector, against `EdgeSparse` (`pz_coord`). -/
theorem cut22_T4end (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (r r' : Fin 4)
    (hd : (0 : Fin 4) ≠ r ∧ (0 : Fin 4) ≠ r' ∧ r ≠ r' ∧ (1 : Fin 4) ≠ r ∧ (1 : Fin 4) ≠ r')
    (hσ : cls (C 0) = cls (C 1)) (hrr : cls (C r) = cls (C r')) (hσr : cls (C 0) ≠ cls (C r))
    (huw : om (C 0 + C 1) (C r + C r') ≠ 0) (b12 : cls (B 1) = cls (B 2))
    (pd : (B 1 + B 2) 0 = (C r + C r') 0 ∧ (B 1 + B 2) 1 = (C r + C r') 1) (e : B 3 = C 0)
    (pz : PZ (C 0 + C r)) : False := by
  obtain ⟨h0r, h0r', hrr', -, -⟩ := hd
  have oC := h.2.2.2.2.2.1
  have h02 := h.2.2.1
  have h03 := h.2.2.2.1
  have two : (2 : ZMod 2) = 0 := rfl
  have npB0 : ¬ PZ (B 0) := fun p => h.1.ne_zero 0 (eq_zero_of_pz _ p h02 h03)
  have npW : ¬ PZ (C r + C r') := not_pz_sum_two _ _ hrr (fun q => hrr' (h.2.1.injective q))
  have npU : ¬ PZ (C 0 + C 1) :=
    not_pz_sum_two _ _ hσ (fun q => absurd (h.2.1.injective q) (by decide))
  have npB3 := common_not_pz B C h 3 0 e
  have n01 : ¬ (B 0 0 = (C r + C r') 0 ∧ B 0 1 = (C r + C r') 1) := by
    rintro ⟨q0, q1⟩
    have hc := cls_sum_two (B 1) (B 2) b12
    have z : B 0 + (B 1 + B 2) = 0 :=
      eq_zero_of_pz _ (pz_add_of_pp _ _ ⟨q0.trans pd.1.symm, q1.trans pd.2.symm⟩)
        (by simp only [Pi.add_apply] at hc ⊢; rw [h02, hc.1, add_zero])
        (by simp only [Pi.add_apply] at hc ⊢; rw [h03, hc.2, add_zero])
    have := (Fintype.linearIndependent_iff.mp h.1) ![1, 1, 1, 0]
      (by simpa [Fin.sum_univ_four, add_assoc] using z) 0
    exact absurd this (by decide)
  have n02 : ¬ (B 0 0 = (C 0 + C 1) 0 ∧ B 0 1 = (C 0 + C 1) 1) := by
    rintro ⟨q0, q1⟩
    have hc := cls_sum_two (C 0) (C 1) hσ
    simp only [Pi.add_apply] at q0 q1 hc
    refine es_sum_ne2 B C h 1 0 3 0 (by decide) e.symm (by decide)
      (eq_of_coords _ _ ?_ ?_ ?_ ?_) <;> simp only [Pi.add_apply]
    · rw [q0]; ring
    · rw [q1]; ring
    · rw [h02]; linear_combination hc.1
    · rw [h03]; linear_combination hc.2
  have n12 : ¬ ((C r + C r') 0 = (C 0 + C 1) 0 ∧ (C r + C r') 1 = (C 0 + C 1) 1) := by
    intro q
    apply huw
    rw [om_congr_right (C 0 + C 1) (C r + C r') (C 0 + C 1) q, om_self]
  have zoff : ¬ ((C 0 + C r) 2 = 0 ∧ (C 0 + C r) 3 = 0) := off_add _ _ hσr
  rcases pparts_cover (B 0) (C r + C r') (C 0 + C 1) (B 3) npB0 npW npU npB3 n01 n02 n12 with
    q | q | q
  · have py : PZ (B 0 + B 3) := pz_add_of_pp _ _ q
    have yoff : ¬ ((B 0 + B 3) 2 = 0 ∧ (B 0 + B 3) 3 = 0) := by
      simp only [Pi.add_apply, h02, h03, zero_add]
      exact es_offB B C h 3 (by decide)
    have hne : cls (C 0 + C r) ≠ cls (B 0 + B 3) := cls_ne_of_add _ _ (C r) (oC r)
      (by simp only [Pi.add_apply, h02, e, zero_add])
      (by simp only [Pi.add_apply, h03, e, zero_add])
    rcases pz_coord _ _ pz py zoff yoff hne with k | k | k | k
    · exact es_edge_C B C h 3 0 r h0r e _ (Or.inl rfl) 2 k
    · exact es_edge_C B C h 3 0 r h0r e _ (Or.inl rfl) 3 k
    · exact es_edge_B B C h 3 0 0 (by decide) e 2 (by rw [add_comm]; exact k)
    · exact es_edge_B B C h 3 0 0 (by decide) e 3 (by rw [add_comm]; exact k)
  · have pr' : PZ (C r') := by
      have a := q.1
      have b := q.2
      have c := pz.1
      have d := pz.2
      simp only [Pi.add_apply, e] at a b c d
      exact ⟨by linear_combination a + c - C r 0 * two, by linear_combination b + d - C r 1 * two⟩
    have hne : cls (C 0 + C r) ≠ cls (C r') := by
      have a : C r 2 = C r' 2 := congrArg Prod.fst hrr
      have b : C r 3 = C r' 3 := congrArg Prod.snd hrr
      exact cls_ne_of_add _ _ (C 0) (oC 0) (by simp only [Pi.add_apply, a]; ring)
        (by simp only [Pi.add_apply, b]; ring)
    rcases pz_coord _ _ pz pr' zoff (oC r') hne with k | k | k | k
    · exact es_edge_C B C h 3 0 r h0r e _ (Or.inl rfl) 2 k
    · exact es_edge_C B C h 3 0 r h0r e _ (Or.inl rfl) 3 k
    · exact es_edge_C B C h 3 0 r' h0r' e _ (Or.inr rfl) 2 k
    · exact es_edge_C B C h 3 0 r' h0r' e _ (Or.inr rfl) 3 k
  · have p1 : PZ (C 1) := by
      have a := q.1
      have b := q.2
      simp only [Pi.add_apply, e] at a b
      exact ⟨by linear_combination a, by linear_combination b⟩
    have hne : cls (C 0 + C r) ≠ cls (C 1) := by
      have a : C 0 2 = C 1 2 := congrArg Prod.fst hσ
      have b : C 0 3 = C 1 3 := congrArg Prod.snd hσ
      exact cls_ne_of_add _ _ (C r) (oC r) (by simp only [Pi.add_apply, a])
        (by simp only [Pi.add_apply, b])
    rcases pz_coord _ _ pz p1 zoff (oC 1) hne with k | k | k | k
    · exact es_edge_C B C h 3 0 r h0r e _ (Or.inl rfl) 2 k
    · exact es_edge_C B C h 3 0 r h0r e _ (Or.inl rfl) 3 k
    · exact es_edge_C B C h 3 0 1 (by decide) e _ (Or.inr rfl) 2 k
    · exact es_edge_C B C h 3 0 1 (by decide) e _ (Or.inr rfl) 3 k

/-- **Type (rho rho sigma).** `B 3` (class sigma) may be the common vector `C 0`. -/
theorem cut22_T4 (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (hσ : cls (C 0) = cls (C 1)) (hτ : cls (C 2) = cls (C 3)) (hστ : cls (C 0) ≠ cls (C 2))
    (b12 : cls (B 1) = cls (B 2)) (b1a : cls (B 1) ≠ cls (C 0)) (b1b : cls (B 1) ≠ cls (C 2))
    (b3 : cls (B 3) = cls (C 0)) (n31 : B 3 ≠ C 1) : ESGood B C := by
  by_contra hn
  have oC := h.2.2.2.2.2.1
  have oB := es_offB B C h
  have two : (2 : ZMod 2) = 0 := rfl
  have huw := om_cut22 C h.2.1 hσ hτ
  have c23 : cls (C 2) ≠ cls (B 3) := by rw [b3]; exact fun e => hστ e.symm
  have ellz : ∀ l, cls (C l) ≠ cls (B 1) → ell (B 1) (B 2) (C l) = B 1 + B 2 := fun l hl =>
    ell_other _ _ _ (oB 1 (by decide)) (oB 2 (by decide)) (oC l) (fun e => hl e.symm)
      (fun e => hl (e.symm.trans b12.symm))
  have cl0 : cls (C 0) ≠ cls (B 1) := fun e => b1a e.symm
  have cl1 : cls (C 1) ≠ cls (B 1) := by rw [← hσ]; exact cl0
  have cl2 : cls (C 2) ≠ cls (B 1) := fun e => b1b e.symm
  have cl3 : cls (C 3) ≠ cls (B 1) := by rw [← hτ]; exact cl2
  have eW := ex_w0_any B C h hn 3 1 2 0 1 2 3 (by decide) b3.symm hσ c23 hτ
  rw [ellz 1 cl1] at eW
  have npd := not_pz_sum_two (B 1) (B 2) b12 (fun q => absurd (h.1.injective q) (by decide))
  by_cases e : B 3 = C 0
  · have npW : ¬ PZ (C 2 + C 3) := not_pz_sum_two (C 2) (C 3) hτ
      (fun q => absurd (h.2.1.injective q) (by decide))
    have pd := pp_eq_of_om (C 2 + C 3) (B 1 + B 2) eW npW npd
    have cd : ∀ x, om x (B 1 + B 2) = om x (C 2 + C 3) :=
      fun x => om_congr_right x _ _ ⟨pd.1.symm, pd.2.symm⟩
    have ba := mu0 B C h hn 3 1 2 2 1 0 3 (by decide) (by rw [b3, hσ]) n31 c23
    rw [ellz 3 cl3, ellz 0 cl0, cd, cd] at ba
    have bb := mu0 B C h hn 3 1 2 3 1 0 2 (by decide) (by rw [b3, hσ]) n31
      (by rw [← hτ]; exact c23)
    rw [ellz 2 cl2, ellz 0 cl0, cd, cd] at bb
    rcases pz_pair (C 0 + C 1) (C 2 + C 3) (C 0 + C 2) (C 0 + C 3)
      (by rw [om_add_left]; exact bb) (by rw [om_add_left]; exact ba)
      (by simp only [om_add_left]; linear_combination om (C 0) (C 0 + C 1) * two) huw with p | p
    · exact cut22_T4end B C h 2 3 (by decide) hσ hτ hστ huw b12 ⟨pd.1.symm, pd.2.symm⟩ e p
    · exact cut22_T4end B C h 3 2 (by decide) hσ hτ.symm (by rw [← hτ]; exact hστ)
        (by rw [add_comm (C 3)]; exact huw) b12
        (by rw [add_comm (C 3) (C 2)]; exact ⟨pd.1.symm, pd.2.symm⟩) e p
  · have eS := ex_w1_any B C h hn 3 1 2 0 1 2 3 (by decide) b3.symm hσ e n31 c23
    rw [ellz 3 cl3] at eS
    exact npd (pz_of_om_two _ (C 0 + C 1) (C 2 + C 3) (by rw [om_comm]; exact eS)
      (by rw [om_comm]; exact eW) huw)

end RotaBinary
