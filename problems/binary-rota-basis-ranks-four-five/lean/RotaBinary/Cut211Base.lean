import RotaBinary.EsGoodReduce

/-!
# The cut (2,1,1) of row 2: the types (sigma, sigma, tau) and (tau, tau, sigma)

Row 2 of shape (2,1,1): `C 0, C 1` of class sigma, `C 2` of class tau, `C 3` of class
rho. The class-kernel vectors `U = C 0 + C 1` and `V = C 1 + C 2 + C 3` have independent P-parts
(`om_cut211`); without `ESGood` the exchange equations put `d = B 1 + B 2` on the line test against
`U` and `V` (or `V0 = C 0 + C 2 + C 3` when `B 3 = C 0`), or force two P-part zeros against
`EdgeSparse` when `B 1 = C 0`.

* `ell_both`: the shadow of a pair of the partner class is zero.
* `om_cut211`, `om_cut211'`: `om U V /= 0`, `om U V0 /= 0`.
* `cut211_T2`, `cut211_T2c`: type (sigma, sigma, tau), without a common vector in `S` and with
  `B 1 = C 0`.
* `cut211_T3`, `cut211_T3c`: type (tau, tau, sigma), with `B 3` not in `S` and with `B 3 = C 0`.

## decide sites

Inequalities of fixed indices of Fin 4; no other.
-/

set_option autoImplicit false

namespace RotaBinary

/-- The shadow of a pair whose two vectors have the partner class is zero. -/
theorem ell_both (b b' z : Fin 4 → ZMod 2) (hb : cls b = cls z) (hb' : cls b' = cls z) :
    ell b b' z = 0 := by
  unfold ell
  rw [minor23_eq_zero b' z hb', minor23_eq_zero b z hb]
  simp

/-- `om` against the zero vector. -/
theorem om_zero_right (s : Fin 4 → ZMod 2) : om s 0 = 0 := by
  unfold om
  simp

/-- **The class-kernel vectors of a basis of shape (2,1,1) have independent P-parts.** -/
theorem om_cut211 (C : Fin 4 → Fin 4 → ZMod 2) (hC : LinearIndependent (ZMod 2) C)
    (oC : ∀ k, ¬ (C k 2 = 0 ∧ C k 3 = 0)) (h01 : cls (C 0) = cls (C 1))
    (h12 : cls (C 1) ≠ cls (C 2)) (h13 : cls (C 1) ≠ cls (C 3)) (h23 : cls (C 2) ≠ cls (C 3)) :
    om (C 0 + C 1) (C 1 + C 2 + C 3) ≠ 0 := by
  intro e
  have two : (2 : ZMod 2) = 0 := rfl
  have hs := cls_three_sum (C 1) (C 2) (C 3) (oC 1) (oC 2) (oC 3) h12 h13 h23
  have hc := cls_sum_two _ _ h01
  have n01 : C 0 ≠ C 1 := fun q => absurd (hC.injective q) (by decide)
  rcases om_eq_zero_cases _ _ e with hp | hp | ⟨e0, e1⟩
  · exact not_pz_sum_two _ _ h01 n01 hp
  · have z := eq_zero_of_pz _ hp hs.1 hs.2
    have := (Fintype.linearIndependent_iff.mp hC) ![0, 1, 1, 1]
      (by simpa [Fin.sum_univ_four, add_assoc] using z) 1
    exact absurd this (by decide)
  · simp only [Pi.add_apply] at e0 e1 hs hc
    have z : C 0 + C 2 + C 3 = 0 := by
      have w := eq_zero_of_pz (C 0 + C 2 + C 3)
        ⟨by simp only [Pi.add_apply]; linear_combination e0 + (C 2 0 + C 3 0) * two,
          by simp only [Pi.add_apply]; linear_combination e1 + (C 2 1 + C 3 1) * two⟩
        (by simp only [Pi.add_apply]; linear_combination hc.1 + hs.1 - C 1 2 * two)
        (by simp only [Pi.add_apply]; linear_combination hc.2 + hs.2 - C 1 3 * two)
      exact w
    have := (Fintype.linearIndependent_iff.mp hC) ![1, 0, 1, 1]
      (by simpa [Fin.sum_univ_four, add_assoc] using z) 0
    exact absurd this (by decide)

/-- `om U V0 = om U V` with `V0 = C 0 + C 2 + C 3`. -/
theorem om_cut211' (C : Fin 4 → Fin 4 → ZMod 2) :
    om (C 0 + C 1) (C 0 + C 2 + C 3) = om (C 0 + C 1) (C 1 + C 2 + C 3) := by
  have two : (2 : ZMod 2) = 0 := rfl
  have hz := om_self (C 0 + C 1)
  simp only [om_add_right] at hz ⊢
  linear_combination hz - om (C 0 + C 1) (C 1) * two

/-- **Type (sigma, sigma, tau)**, no common vector in `S`: `d = B 1 + B 2` passes the line test
against `U`, `V`. -/
theorem cut211_T2 (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (h01 : cls (C 0) = cls (C 1)) (h02 : cls (C 0) ≠ cls (C 2)) (h03 : cls (C 0) ≠ cls (C 3))
    (h23 : cls (C 2) ≠ cls (C 3)) (b1 : cls (B 1) = cls (C 0)) (b2 : cls (B 2) = cls (C 0))
    (b3 : cls (B 3) = cls (C 2)) (n10 : B 1 ≠ C 0) (n11 : B 1 ≠ C 1) (n20 : B 2 ≠ C 0)
    (n21 : B 2 ≠ C 1) : ESGood B C := by
  by_contra hn
  have oC := h.2.2.2.2.2.1
  have oB := es_offB B C h
  have two : (2 : ZMod 2) = 0 := rfl
  have c30 : cls (B 3) ≠ cls (C 0) := by rw [b3]; exact fun q => h02 q.symm
  have c33 : cls (B 3) ≠ cls (C 3) := by rw [b3]; exact h23
  have L2 : ∀ k : Fin 4, k ≠ 0 → cls (B k) = cls (C 0) → ell (B k) (B 3) (C 2) = B 3 :=
    fun k hk bk => ell_right _ _ _ (oB k hk) (oC 2) (by rw [bk]; exact h02) b3
  have L3 : ∀ k : Fin 4, k ≠ 0 → cls (B k) = cls (C 0) → ell (B k) (B 3) (C 3) = B k + B 3 :=
    fun k hk bk => ell_other _ _ _ (oB k hk) (oB 3 (by decide)) (oC 3)
      (by rw [bk]; exact h03) c33
  have La : ∀ k a : Fin 4, cls (B k) = cls (C 0) → cls (C a) = cls (C 0) →
      ell (B k) (B 3) (C a) = B k := fun k a bk ca =>
    ell_left _ _ _ (oB 3 (by decide)) (oC a) (bk.trans ca.symm) (by rw [ca]; exact c30)
  have E1 : ∀ j k a a' : Fin 4, (j ≠ 0 ∧ k ≠ 0 ∧ (3 : Fin 4) ≠ 0 ∧ j ≠ k ∧ j ≠ 3 ∧ k ≠ 3 ∧
      (3 : Fin 4) ≠ a ∧ (3 : Fin 4) ≠ a' ∧ (3 : Fin 4) ≠ 2 ∧ a ≠ a' ∧ a ≠ 2 ∧ a' ≠ 2) →
      cls (B j) = cls (C 0) → cls (B k) = cls (C 0) → cls (C a) = cls (C 0) →
      cls (C a') = cls (C 0) → B j ≠ C a → om (C a') (B 3) + om (C 2) (B k) = 0 := by
    intro j k a a' hd bj bk ca ca' ne
    have e := mu0 B C h hn j k 3 3 a a' 2 hd (ca.trans bj.symm) ne
      (by rw [bj]; exact fun q => h03 q.symm)
    rwa [L2 k hd.2.1 bk, La k a' bk ca'] at e
  have E2 : ∀ j k a a' : Fin 4, (j ≠ 0 ∧ k ≠ 0 ∧ (3 : Fin 4) ≠ 0 ∧ j ≠ k ∧ j ≠ 3 ∧ k ≠ 3 ∧
      (2 : Fin 4) ≠ a ∧ (2 : Fin 4) ≠ a' ∧ (2 : Fin 4) ≠ 3 ∧ a ≠ a' ∧ a ≠ 3 ∧ a' ≠ 3) →
      cls (B j) = cls (C 0) → cls (B k) = cls (C 0) → cls (C a) = cls (C 0) →
      cls (C a') = cls (C 0) → B j ≠ C a → om (C a') (B k + B 3) + om (C 3) (B k) = 0 := by
    intro j k a a' hd bj bk ca ca' ne
    have e := mu0 B C h hn j k 3 2 a a' 3 hd (ca.trans bj.symm) ne
      (by rw [bj]; exact fun q => h02 q.symm)
    rwa [L3 k hd.2.1 bk, La k a' bk ca'] at e
  have x1 := E1 1 2 1 0 (by decide) b1 b2 h01.symm rfl n11
  have x2 := E1 2 1 1 0 (by decide) b2 b1 h01.symm rfl n21
  have y1 := E2 1 2 1 0 (by decide) b1 b2 h01.symm rfl n11
  have y2 := E2 2 1 1 0 (by decide) b2 b1 h01.symm rfl n21
  have y3 := E2 1 2 0 1 (by decide) b1 b2 rfl h01.symm n10
  have y4 := E2 2 1 0 1 (by decide) b2 b1 rfl h01.symm n20
  simp only [om_add_right] at y1 y2 y3 y4
  have gU : om (C 0 + C 1) (B 1 + B 2) = 0 := by
    simp only [om_add_left, om_add_right]
    linear_combination y1 + y2 + y3 + y4 -
      (om (C 0) (B 3) + om (C 3) (B 2) + om (C 3) (B 1) + om (C 1) (B 3)) * two
  have gV : om (C 1 + C 2 + C 3) (B 1 + B 2) = 0 := by
    simp only [om_add_left, om_add_right]
    linear_combination y3 + y4 + x1 + x2 - (om (C 1) (B 3) + om (C 0) (B 3)) * two
  have h12 : cls (C 1) ≠ cls (C 2) := by rw [← h01]; exact h02
  have h13 : cls (C 1) ≠ cls (C 3) := by rw [← h01]; exact h03
  exact not_pz_sum_two (B 1) (B 2) (b1.trans b2.symm)
    (fun q => absurd (h.1.injective q) (by decide))
    (pz_of_om_two _ _ _ (by rw [om_comm]; exact gU) (by rw [om_comm]; exact gV)
      (om_cut211 C h.2.1 oC h01 h12 h13 h23))

/-- **Type (sigma, sigma, tau)** with the common vector `B 1 = C 0`: `P`-part zero at `C 1` and at
`B 2`, against `EdgeSparse` (`es_pz_BC`). -/
theorem cut211_T2c (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (h01 : cls (C 0) = cls (C 1)) (h02 : cls (C 0) ≠ cls (C 2)) (h03 : cls (C 0) ≠ cls (C 3))
    (h23 : cls (C 2) ≠ cls (C 3)) (b1 : cls (B 1) = cls (C 0)) (b2 : cls (B 2) = cls (C 0))
    (b3 : cls (B 3) = cls (C 2)) (e : B 1 = C 0) : ESGood B C := by
  by_contra hn
  have oC := h.2.2.2.2.2.1
  have oB := es_offB B C h
  have two : (2 : ZMod 2) = 0 := rfl
  have c30 : cls (B 3) ≠ cls (C 0) := by rw [b3]; exact fun q => h02 q.symm
  have n20 : B 2 ≠ C 0 := fun q => absurd (h.1.injective (e.trans q.symm)) (by decide)
  have n21 : B 2 ≠ C 1 := common_ne B C h 1 2 0 1 (by decide) e
  have n32 : B 3 ≠ C 2 := common_ne B C h 1 3 0 2 (by decide) e
  have La : ∀ a : Fin 4, cls (C a) = cls (C 0) → ell (B 1) (B 3) (C a) = B 1 := fun a ca =>
    ell_left _ _ _ (oB 3 (by decide)) (oC a) (b1.trans ca.symm) (by rw [ca]; exact c30)
  have L2 : ell (B 1) (B 3) (C 2) = B 3 :=
    ell_right _ _ _ (oB 1 (by decide)) (oC 2) (by rw [b1]; exact h02) b3
  have L3 : ell (B 1) (B 3) (C 3) = B 1 + B 3 :=
    ell_other _ _ _ (oB 1 (by decide)) (oB 3 (by decide)) (oC 3) (by rw [b1]; exact h03)
      (by rw [b3]; exact h23)
  have c2j : cls (C 2) ≠ cls (B 2) := by rw [b2]; exact fun q => h02 q.symm
  have c3j : cls (C 3) ≠ cls (B 2) := by rw [b2]; exact fun q => h03 q.symm
  have x2 := mu0 B C h hn 2 1 3 3 1 0 2 (by decide) (by rw [b2, h01]) n21 c3j
  rw [L2, La 0 rfl] at x2
  have x4 := mu0 B C h hn 2 1 3 3 0 1 2 (by decide) (by rw [b2]) n20 c3j
  rw [L2, La 1 h01.symm] at x4
  have y2 := mu0 B C h hn 2 1 3 2 1 0 3 (by decide) (by rw [b2, h01]) n21 c2j
  rw [L3, La 0 rfl] at y2
  have y4 := mu0 B C h hn 2 1 3 2 0 1 3 (by decide) (by rw [b2]) n20 c2j
  rw [L3, La 1 h01.symm] at y4
  simp only [om_add_right] at y2 y4
  have hz : om (C 0) (B 1) = 0 := by rw [e, om_self]
  have g1 : om (C 1) (B 1) = 0 := by
    linear_combination y2 + y4 + x2 + x4 - hz -
      (om (C 0) (B 3) + om (C 1) (B 3) + om (C 3) (B 1) + om (C 2) (B 1)) * two
  have npC0 : ¬ PZ (C 0) := by rw [← e]; exact common_not_pz B C h 1 0 e
  have n10 : C 1 ≠ C 0 := fun q => absurd (h.2.1.injective q) (by decide)
  have pC1 : PZ (C 1) := by
    by_contra np
    rw [e] at g1
    exact not_pz_sum_two (C 1) (C 0) h01.symm n10 (pz_add_of_pp _ _ (pp_eq_of_om _ _ g1 np npC0))
  have t := mu0 B C h hn 3 1 2 1 2 0 3 (by decide) b3.symm n32
    (by rw [b3, ← h01]; exact h02)
  rw [ell_other _ _ _ (oB 1 (by decide)) (oB 2 (by decide)) (oC 3) (by rw [b1]; exact h03)
    (by rw [b2]; exact h03), ell_both _ _ _ b1 b2, om_zero_right, add_zero, om_add_right, hz,
    zero_add] at t
  have pB2 : PZ (B 2) := by
    by_contra np
    have q := pp_eq_of_om _ _ t npC0 np
    rw [← e] at q
    exact not_pz_sum_two (B 1) (B 2) (b1.trans b2.symm)
      (fun r => absurd (h.1.injective r) (by decide)) (pz_add_of_pp _ _ q)
  exact es_pz_BC B C h 2 1 pB2 pC1

/-- **Type (tau, tau, sigma)**, `B 3` not in `S`: `d = B 1 + B 2` passes the line test against `U`,
`V`. -/
theorem cut211_T3 (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (h01 : cls (C 0) = cls (C 1)) (h02 : cls (C 0) ≠ cls (C 2)) (h03 : cls (C 0) ≠ cls (C 3))
    (h23 : cls (C 2) ≠ cls (C 3)) (b1 : cls (B 1) = cls (C 2)) (b2 : cls (B 2) = cls (C 2))
    (b3 : cls (B 3) = cls (C 0)) (n30 : B 3 ≠ C 0) (n31 : B 3 ≠ C 1) : ESGood B C := by
  by_contra hn
  have oC := h.2.2.2.2.2.1
  have oB := es_offB B C h
  have two : (2 : ZMod 2) = 0 := rfl
  have c10 : cls (B 1) ≠ cls (C 0) := by rw [b1]; exact fun q => h02 q.symm
  have c20 : cls (B 2) ≠ cls (C 0) := by rw [b2]; exact fun q => h02 q.symm
  have La : ∀ a : Fin 4, cls (C a) ≠ cls (B 1) → ell (B 1) (B 2) (C a) = B 1 + B 2 :=
    fun a ca => ell_other _ _ _ (oB 1 (by decide)) (oB 2 (by decide)) (oC a)
      (fun q => ca q.symm) (fun q => ca (q.symm.trans (b2.trans b1.symm)))
  have l0 : cls (C 0) ≠ cls (B 1) := fun q => c10 q.symm
  have l1 : cls (C 1) ≠ cls (B 1) := by rw [← h01]; exact l0
  have l3 : cls (C 3) ≠ cls (B 1) := by rw [b1]; exact fun q => h23 q.symm
  have L2 : ell (B 1) (B 2) (C 2) = 0 := ell_both _ _ _ b1 b2
  have f1 := mu0 B C h hn 3 1 2 3 1 0 2 (by decide) (by rw [b3, h01]) n31
    (by rw [b3]; exact fun q => h03 q.symm)
  rw [L2, La 0 l0, om_zero_right, zero_add] at f1
  have f2 := mu0 B C h hn 3 1 2 2 1 0 3 (by decide) (by rw [b3, h01]) n31
    (by rw [b3]; exact fun q => h02 q.symm)
  rw [La 3 l3, La 0 l0] at f2
  have f3 := mu0 B C h hn 3 1 2 2 0 1 3 (by decide) (by rw [b3]) n30
    (by rw [b3]; exact fun q => h02 q.symm)
  rw [La 3 l3, La 1 l1] at f3
  have h12 : cls (C 1) ≠ cls (C 2) := by rw [← h01]; exact h02
  have h13 : cls (C 1) ≠ cls (C 3) := by rw [← h01]; exact h03
  refine not_pz_sum_two (B 1) (B 2) (b1.trans b2.symm)
    (fun q => absurd (h.1.injective q) (by decide))
    (pz_of_om_two _ (C 0 + C 1) (C 1 + C 2 + C 3) ?_ ?_ (om_cut211 C h.2.1 oC h01 h12 h13 h23))
  · rw [om_comm, om_add_left]
    linear_combination f2 + f3 - om (C 3) (B 1 + B 2) * two
  · rw [om_comm, om_add_left, om_add_left]
    linear_combination f3 + f1

/-- **Type (tau, tau, sigma)** with the common vector `B 3 = C 0`: line test against `U`, `V0`. -/
theorem cut211_T3c (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (h01 : cls (C 0) = cls (C 1)) (h02 : cls (C 0) ≠ cls (C 2)) (h03 : cls (C 0) ≠ cls (C 3))
    (h23 : cls (C 2) ≠ cls (C 3)) (b1 : cls (B 1) = cls (C 2)) (b2 : cls (B 2) = cls (C 2))
    (b3 : cls (B 3) = cls (C 0)) (e : B 3 = C 0) : ESGood B C := by
  by_contra hn
  have oC := h.2.2.2.2.2.1
  have oB := es_offB B C h
  have two : (2 : ZMod 2) = 0 := rfl
  have c10 : cls (B 1) ≠ cls (C 0) := by rw [b1]; exact fun q => h02 q.symm
  have n31 : B 3 ≠ C 1 := by rw [e]; exact fun q => absurd (h.2.1.injective q) (by decide)
  have n12 : B 1 ≠ C 2 := common_ne B C h 3 1 0 2 (by decide) e
  have n22 : B 2 ≠ C 2 := common_ne B C h 3 2 0 2 (by decide) e
  have La : ∀ a : Fin 4, cls (C a) ≠ cls (B 1) → ell (B 1) (B 2) (C a) = B 1 + B 2 :=
    fun a ca => ell_other _ _ _ (oB 1 (by decide)) (oB 2 (by decide)) (oC a)
      (fun q => ca q.symm) (fun q => ca (q.symm.trans (b2.trans b1.symm)))
  have l0 : cls (C 0) ≠ cls (B 1) := fun q => c10 q.symm
  have l3 : cls (C 3) ≠ cls (B 1) := by rw [b1]; exact fun q => h23 q.symm
  have f1 := mu0 B C h hn 3 1 2 3 1 0 2 (by decide) (by rw [b3, h01]) n31
    (by rw [b3]; exact fun q => h03 q.symm)
  rw [ell_both _ _ _ b1 b2, La 0 l0, om_zero_right, zero_add] at f1
  have f2 := mu0 B C h hn 3 1 2 2 1 0 3 (by decide) (by rw [b3, h01]) n31
    (by rw [b3]; exact fun q => h02 q.symm)
  rw [La 3 l3, La 0 l0] at f2
  have Lk : ∀ k : Fin 4, k ≠ 0 → cls (B k) = cls (C 2) → ell (B k) (B 3) (C 3) = B k + B 3 :=
    fun k hk bk => ell_other _ _ _ (oB k hk) (oB 3 (by decide)) (oC 3)
      (by rw [bk]; exact h23) (by rw [b3]; exact h03)
  have Lm : ∀ k a : Fin 4, k ≠ 0 → cls (B k) = cls (C 2) → cls (C a) = cls (C 0) →
      ell (B k) (B 3) (C a) = B 3 := fun k a hk bk ca =>
    ell_right _ _ _ (oB k hk) (oC a) (by rw [bk, ca]; exact fun q => h02 q.symm)
      (by rw [ca]; exact b3)
  have g1 := mu0 B C h hn 1 2 3 0 2 1 3 (by decide) b1.symm n12
    (by rw [b1]; exact h02)
  rw [Lk 2 (by decide) b2, Lm 2 1 (by decide) b2 h01.symm] at g1
  have g2 := mu0 B C h hn 2 1 3 0 2 1 3 (by decide) b2.symm n22
    (by rw [b2]; exact h02)
  rw [Lk 1 (by decide) b1, Lm 1 1 (by decide) b1 h01.symm] at g2
  have g3 := mu0 B C h hn 1 2 3 1 2 0 3 (by decide) b1.symm n12
    (by rw [b1, ← h01]; exact h02)
  rw [Lk 2 (by decide) b2, Lm 2 0 (by decide) b2 rfl] at g3
  have g4 := mu0 B C h hn 2 1 3 1 2 0 3 (by decide) b2.symm n22
    (by rw [b2, ← h01]; exact h02)
  rw [Lk 1 (by decide) b1, Lm 1 0 (by decide) b1 rfl] at g4
  simp only [om_add_right] at g1 g2 g3 g4
  have h12 : cls (C 1) ≠ cls (C 2) := by rw [← h01]; exact h02
  have h13 : cls (C 1) ≠ cls (C 3) := by rw [← h01]; exact h03
  refine not_pz_sum_two (B 1) (B 2) (b1.trans b2.symm)
    (fun q => absurd (h.1.injective q) (by decide))
    (pz_of_om_two _ (C 0 + C 1) (C 0 + C 2 + C 3) ?_ ?_ ?_)
  · rw [om_comm]
    simp only [om_add_left, om_add_right]
    linear_combination g1 + g2 + g3 + g4 -
      (om (C 0) (B 3) + om (C 1) (B 3) + 2 * om (C 3) (B 3)) * two
  · rw [om_comm, om_add_left, om_add_left]
    linear_combination f2 + f1
  · rw [om_cut211' C]
    exact om_cut211 C h.2.1 oC h01 h12 h13 h23

end RotaBinary
