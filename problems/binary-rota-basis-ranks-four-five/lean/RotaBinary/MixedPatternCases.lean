import RotaBinary.MixedPatterns

/-!
# The Y-lemma of the mixed-plane case: the 49 class patterns

  For the patterns PB of x and PC of y (positions 0, 1, 2; A = (1, 0), B = (0, 1),
G = (1, 1) in coordinates 2, 3; a pattern is ABG or two equal classes at positions 0, 1), the
theorem yGood_PB_PC states: if the rows are bases (x 0 /= x 1 for a repeated pattern, nonzero sum
for ABG), at most one P-part of each row is zero, and no two vectors of one row lie on an edge of
the other (NoTwo), then YGood x y. Proof: the failures of a fixed list of placements are linear
in the pairings om (flatY_eq_rule); linear elimination and Pluecker relations (om_pluecker) put
the P-parts on a line (k22_left, pz_or_pz_of_om, abg_line, three_line, peq_of_om), and the line
puts two vectors of one row on an edge of the other.

## decide sites

All are closed facts about fixed finite objects of constant size: (a) 2 x 2 minors of the fixed
class vectors after rw (closed ZMod 2 values); (b) bijectivity of the fixed tables of Fin 3 inside
perm3; (c) class sums of fixed class vectors after rw (closed ZMod 2 values); (d) inequalities of
fixed indices of Fin 3.
-/

set_option autoImplicit false

namespace RotaBinary

/-- Pattern ABG of row 1 and ABG of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_ABG_ABG (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 0) (hx12 : x 1 2 = 0) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 0) (hy12 : y 1 2 = 0) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 1) (hxs : x 0 + x 1 + x 2 ≠ 0) (hys : y 0 + y 1 + y 2 ≠ 0)
    (hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxs : ¬ (x 0 0 + x 1 0 + x 2 0 = 0 ∧ x 0 1 + x 1 1 + x 2 1 = 0) :=
    not_psum_of_ne _ _ _ hxs (by rw [hx02, hx12, hx22]; decide)
      (by rw [hx03, hx13, hx23]; decide)
  have nys : ¬ (y 0 0 + y 1 0 + y 2 0 = 0 ∧ y 0 1 + y 1 1 + y 2 1 = 0) :=
    not_psum_of_ne _ _ _ hys (by rw [hy02, hy12, hy22]; decide)
      (by rw [hy03, hy13, hy23]; decide)
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have F0 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E0 : (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E1 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E2 : (om (x 1) (y 0)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E3 : (om (x 1) (x 2)) + (om (x 1) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E4 : (om (y 0) (y 1)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E5 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E6 : (om (x 1) (x 2)) + (om (x 1) (y 1)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E7 : (om (x 0) (x 2)) + (om (x 0) (y 2)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 0) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E8 : (om (x 0) (y 1)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E9 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 2) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E10 : (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 0) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E11 : (om (x 0) (x 2)) + (om (x 0) (y 0)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 2) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E12 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E13 : (om (x 0) (x 1)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E14 : (om (x 0) (x 1)) + (om (x 0) (y 1)) + (om (x 1) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 1) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E15 : (om (x 1) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F16 : flatY (x 1) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E16 : (om (x 0) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F16
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F17 : flatY (x 1) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E17 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F17
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = 0 := by
    linear_combination (norm := skip) E13
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E1 + E4 + E5 + E8 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E1 + E4 + E5 + E8 + E9 + E10 + E11
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) E8
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E1 + E4 + E5 + E7 + E8 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2 + E4 + E5 + E10
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2 + E4 + E5 + E6 + E10
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2 + E3 + E4 + E5 + E10
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E10
    ring_nf
    try reduce_mod_char
  have h_cr : (om (x 2) (y 2)) = (om (y 0) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E4 + E5 + E10
    ring_nf
    try reduce_mod_char
  have h_pq : (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) E4
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_cp, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_pr_qr : (om (y 0) (y 2)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pacpr := om_pluecker (x 0) (x 2) (y 0) (y 2)
  simp only [h_ac, h_ap, h_cr, h_ar, h_cp] at Pacpr
  have z_pr : (om (y 0) (y 2)) = 0 := by
    have h2 : (om (y 0) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pacpr - z_pr_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have Pbcqr := om_pluecker (x 1) (x 2) (y 1) (y 2)
  simp only [h_bc, h_bq, h_cr, h_br, h_cq] at Pbcqr
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have h2 : (om (y 1) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pbcqr - z_pr_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ab : (om (x 0) (x 1)) = 0 := by
    linear_combination (norm := skip) h_ab
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_pr
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_qr
    ring_nf
    try reduce_mod_char
  have t_pq : (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_pq
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) z_pr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pr
    ring_nf
    try reduce_mod_char
  obtain ⟨n0, e1, e2⟩ := three_line (x 0) (x 1) (x 2) t_ab t_ac t_bc nxs hxz01 hxz02 hxz12
  obtain ⟨m0, f1, f2⟩ := three_line (y 0) (y 1) (y 2) t_pq t_pr t_qr nys hyz01 hyz02 hyz12
  have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) m0 n0
  have q0 : y 1 0 = x 0 0 := f1.1.symm.trans lnk.1
  have q1 : y 1 1 = x 0 1 := f1.2.symm.trans lnk.2
  have r0 : y 2 0 = x 0 0 := f2.1.symm.trans lnk.1
  have r1 : y 2 1 = x 0 1 := f2.2.symm.trans lnk.2
  have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
    mem_of_eq_left (vec_eq4 _ _
      (by rw [lnk.1])
      (by rw [lnk.2])
      (by rw [hy02, hx02])
      (by rw [hy03, hx03]))
  have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
    mem_of_eq_right (vec_eq4 _ _
      (by rw [q0, e1.1.symm])
      (by rw [q1, e1.2.symm])
      (by rw [hy12, hx12])
      (by rw [hy13, hx13]))
  exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩

/-- Pattern ABG of row 1 and AAB of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_ABG_AAB (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 0) (hx12 : x 1 2 = 0) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 0) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 0)
    (hy22 : y 2 2 = 0) (hy23 : y 2 3 = 1) (hxs : x 0 + x 1 + x 2 ≠ 0) (hyd : y 0 ≠ y 1)
    (hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxs : ¬ (x 0 0 + x 1 0 + x 2 0 = 0 ∧ x 0 1 + x 1 1 + x 2 1 = 0) :=
    not_psum_of_ne _ _ _ hxs (by rw [hx02, hx12, hx22]; decide)
      (by rw [hx03, hx13, hx23]; decide)
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E0 : (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E1 : (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E2 : (om (x 1) (y 0)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E3 : (om (x 1) (y 1)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 0) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E4 : (om (x 0) (x 2)) + (om (x 0) (y 1)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E5 : (om (y 1) (y 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E6 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 0) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E7 : (om (x 0) (x 2)) + (om (x 0) (y 0)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 2) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E8 : (om (y 0) (y 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 2) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E9 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E10 : (om (x 0) (x 1)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 1) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E11 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 1) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E12 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E13 : (om (x 0) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E14 : (om (x 0) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = 0 := by
    linear_combination (norm := skip) E10
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E1 + E3 + E6 + E10 + E11
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E1 + E3 + E6 + E7 + E10 + E11
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E1 + E3 + E4 + E6 + E10 + E11
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = 0 := by
    linear_combination (norm := skip) E3 + E5 + E10 + E11
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) E8
    ring_nf
    try reduce_mod_char
  have h_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) E5
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_cp, h_ac, h_bp, h_ap] at Pabcp
  have z_bc_pq : (om (x 1) (x 2)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_ac, h_ar] at Pabcr
  have z_br_pq : (om (x 1) (y 2)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pabcr
    ring_nf
    try reduce_mod_char
  have Pacpq := om_pluecker (x 0) (x 2) (y 0) (y 1)
  simp only [h_ac, h_ap, h_cq, h_aq, h_cp] at Pacpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pacpq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_pq : (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) z_pq
    ring_nf
    try reduce_mod_char
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp
    ring_nf
    try reduce_mod_char
  have t_cp : (om (x 2) (y 0)) = 0 := by
    linear_combination (norm := skip) h_cp + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq
    ring_nf
    try reduce_mod_char
  have t_cq : (om (x 2) (y 1)) = 0 := by
    linear_combination (norm := skip) h_cq + z_pq
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) h_qr
    ring_nf
    try reduce_mod_char
  rcases pz_or_pz_of_om (y 0) (y 1) t_pq nyd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (x 0) (x 1) (x 2) (y 1) hCn t_aq t_bq t_cq
      nxs hxz01 hxz02 hxz12
    have lr : PEq (y 2) (y 1) :=
      peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
    have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
      mem_of_eq_left (vec_eq4 _ _
        (by rw [l0.1])
        (by rw [l0.2])
        (by rw [hy12, hx02])
        (by rw [hy13, hx03]))
    have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [lr.1, l1.1])
        (by rw [lr.2, l1.2])
        (by rw [hy22, hx12])
        (by rw [hy23, hx13]))
    exact hxy 0 1 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (x 0) (x 1) (x 2) (y 0) hCn t_ap t_bp t_cp
      nxs hxz01 hxz02 hxz12
    have lr : PEq (y 2) (y 0) :=
      peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
    have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
      mem_of_eq_left (vec_eq4 _ _
        (by rw [l0.1])
        (by rw [l0.2])
        (by rw [hy02, hx02])
        (by rw [hy03, hx03]))
    have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [lr.1, l1.1])
        (by rw [lr.2, l1.2])
        (by rw [hy22, hx12])
        (by rw [hy23, hx13]))
    exact hxy 0 1 0 2 (by decide) (by decide) ⟨mm0, mm2⟩

/-- Pattern ABG of row 1 and AAG of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_ABG_AAG (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 0) (hx12 : x 1 2 = 0) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 0) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 0)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 1) (hxs : x 0 + x 1 + x 2 ≠ 0) (hyd : y 0 ≠ y 1)
    (hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxs : ¬ (x 0 0 + x 1 0 + x 2 0 = 0 ∧ x 0 1 + x 1 1 + x 2 1 = 0) :=
    not_psum_of_ne _ _ _ hxs (by rw [hx02, hx12, hx22]; decide)
      (by rw [hx03, hx13, hx23]; decide)
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have F0 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E0 : (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E1 : (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E2 : (om (x 1) (y 0)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E3 : (om (x 1) (y 1)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 0) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E4 : (om (x 0) (x 2)) + (om (x 0) (y 1)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E5 : (om (x 0) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E6 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 0) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E7 : (om (x 0) (x 2)) + (om (x 0) (y 0)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 2) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E8 : (om (x 0) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 2) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E9 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 2) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E10 : (om (x 0) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 2) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E11 : (om (x 0) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E12 : (om (x 0) (x 1)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 1) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E13 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 1) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E14 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = 0 := by
    linear_combination (norm := skip) E12
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E4 + E5
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E4 + E5 + E7
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E5
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E6 + E7 + E10
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E4 + E5 + E7 + E10
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E4 + E5 + E7 + E10
    ring_nf
    try reduce_mod_char
  have h_pq : (om (y 0) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E4 + E5 + E7 + E10
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E4 + E5 + E7 + E8
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_cp, h_ac, h_bp, h_ap] at Pabcp
  have z_bc_qr : (om (x 1) (x 2)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_ac, h_ar] at Pabcr
  have z_br_qr : (om (x 1) (y 2)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcr - z_bc_qr
    ring_nf
    try reduce_mod_char
  have Pacpq := om_pluecker (x 0) (x 2) (y 0) (y 1)
  simp only [h_ac, h_pq, h_ap, h_cq, h_aq, h_cp] at Pacpq
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have h2 : (om (y 1) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pacpq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_pq : (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_qr
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp
    ring_nf
    try reduce_mod_char
  have t_cp : (om (x 2) (y 0)) = 0 := by
    linear_combination (norm := skip) h_cp + z_qr
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_qr
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq
    ring_nf
    try reduce_mod_char
  have t_cq : (om (x 2) (y 1)) = 0 := by
    linear_combination (norm := skip) h_cq + z_qr
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases pz_or_pz_of_om (y 0) (y 1) t_pq nyd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (x 0) (x 1) (x 2) (y 1) hCn t_aq t_bq t_cq
      nxs hxz01 hxz02 hxz12
    have lr : PEq (y 2) (y 1) :=
      peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
    have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_left (vec_eq4 _ _
        (by rw [l0.1])
        (by rw [l0.2])
        (by rw [hy12, hx02])
        (by rw [hy13, hx03]))
    have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [lr.1, l2.1])
        (by rw [lr.2, l2.2])
        (by rw [hy22, hx22])
        (by rw [hy23, hx23]))
    exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (x 0) (x 1) (x 2) (y 0) hCn t_ap t_bp t_cp
      nxs hxz01 hxz02 hxz12
    have lr : PEq (y 2) (y 0) :=
      peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
    have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_left (vec_eq4 _ _
        (by rw [l0.1])
        (by rw [l0.2])
        (by rw [hy02, hx02])
        (by rw [hy03, hx03]))
    have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [lr.1, l2.1])
        (by rw [lr.2, l2.2])
        (by rw [hy22, hx22])
        (by rw [hy23, hx23]))
    exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩

/-- Pattern ABG of row 1 and BBA of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_ABG_BBA (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 0) (hx12 : x 1 2 = 0) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 0) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 0) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 0) (hxs : x 0 + x 1 + x 2 ≠ 0) (hyd : y 0 ≠ y 1)
    (hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxs : ¬ (x 0 0 + x 1 0 + x 2 0 = 0 ∧ x 0 1 + x 1 1 + x 2 1 = 0) :=
    not_psum_of_ne _ _ _ hxs (by rw [hx02, hx12, hx22]; decide)
      (by rw [hx03, hx13, hx23]; decide)
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E2 : (om (x 1) (x 2)) + (om (x 1) (y 1)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 2) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E5 : (om (x 1) (x 2)) + (om (x 1) (y 0)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 0) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E6 : (om (x 0) (y 1)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 0) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E7 : (om (x 0) (y 0)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 2) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E8 : (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 2) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E9 : (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E10 : (om (x 0) (x 1)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E11 : (om (x 0) (x 1)) + (om (x 0) (y 1)) + (om (x 1) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 1) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E12 : (om (x 0) (x 1)) + (om (x 0) (y 0)) + (om (x 1) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E13 : (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E14 : (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = 0 := by
    linear_combination (norm := skip) E10
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) E7
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) E6
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E6 + E8 + E10 + E11
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E5 + E6 + E8 + E10 + E11
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E2 + E6 + E8 + E10 + E11
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = 0 := by
    linear_combination (norm := skip) E1 + E6 + E10 + E11
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E1 + E3 + E4 + E8
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E8
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) E4
    ring_nf
    try reduce_mod_char
  have h_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_cp, h_bp, h_ap, h_bc] at Pabcp
  have z_ac_pq : (om (x 0) (x 2)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_br, h_bc] at Pabcr
  have z_ar_pq : (om (x 0) (y 2)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pabcr
    ring_nf
    try reduce_mod_char
  have Pbcpq := om_pluecker (x 1) (x 2) (y 0) (y 1)
  simp only [h_bc, h_bp, h_cq, h_bq, h_cp] at Pbcpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pbcpq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_pq : (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) z_pq
    ring_nf
    try reduce_mod_char
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq
    ring_nf
    try reduce_mod_char
  have t_cp : (om (x 2) (y 0)) = 0 := by
    linear_combination (norm := skip) h_cp + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq
    ring_nf
    try reduce_mod_char
  have t_cq : (om (x 2) (y 1)) = 0 := by
    linear_combination (norm := skip) h_cq + z_pq
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) h_qr
    ring_nf
    try reduce_mod_char
  rcases pz_or_pz_of_om (y 0) (y 1) t_pq nyd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (x 0) (x 1) (x 2) (y 1) hCn t_aq t_bq t_cq
      nxs hxz01 hxz02 hxz12
    have lr : PEq (y 2) (y 1) :=
      peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
    have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [l1.1])
        (by rw [l1.2])
        (by rw [hy12, hx12])
        (by rw [hy13, hx13]))
    have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
      mem_of_eq_left (vec_eq4 _ _
        (by rw [lr.1, l0.1])
        (by rw [lr.2, l0.2])
        (by rw [hy22, hx02])
        (by rw [hy23, hx03]))
    exact hxy 0 1 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (x 0) (x 1) (x 2) (y 0) hCn t_ap t_bp t_cp
      nxs hxz01 hxz02 hxz12
    have lr : PEq (y 2) (y 0) :=
      peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
    have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [l1.1])
        (by rw [l1.2])
        (by rw [hy02, hx12])
        (by rw [hy03, hx13]))
    have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
      mem_of_eq_left (vec_eq4 _ _
        (by rw [lr.1, l0.1])
        (by rw [lr.2, l0.2])
        (by rw [hy22, hx02])
        (by rw [hy23, hx03]))
    exact hxy 0 1 0 2 (by decide) (by decide) ⟨mm0, mm2⟩

/-- Pattern ABG of row 1 and BBG of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_ABG_BBG (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 0) (hx12 : x 1 2 = 0) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 0) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 0) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 1) (hxs : x 0 + x 1 + x 2 ≠ 0) (hyd : y 0 ≠ y 1)
    (hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxs : ¬ (x 0 0 + x 1 0 + x 2 0 = 0 ∧ x 0 1 + x 1 1 + x 2 1 = 0) :=
    not_psum_of_ne _ _ _ hxs (by rw [hx02, hx12, hx22]; decide)
      (by rw [hx03, hx13, hx23]; decide)
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (x 1) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E2 : (om (x 1) (x 2)) + (om (x 1) (y 1)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (x 1) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 2) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E5 : (om (x 1) (x 2)) + (om (x 1) (y 0)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E6 : (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E7 : (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 0) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E8 : (om (x 0) (y 1)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E9 : (om (x 0) (y 0)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 2) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E10 : (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 2) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E11 : (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E12 : (om (x 0) (x 1)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E13 : (om (x 0) (x 1)) + (om (x 0) (y 1)) + (om (x 1) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 1) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E14 : (om (x 0) (x 1)) + (om (x 0) (y 0)) + (om (x 1) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = 0 := by
    linear_combination (norm := skip) E12
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) E9
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) E8
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2 + E5
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2 + E6 + E10
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2 + E3 + E4 + E5 + E6 + E10
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E6 + E10
    ring_nf
    try reduce_mod_char
  have h_pq : (om (y 0) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E6
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2 + E4 + E5
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_cp, h_bp, h_ap, h_bc] at Pabcp
  have z_ac_qr : (om (x 0) (x 2)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_br, h_bc] at Pabcr
  have z_ar_qr : (om (x 0) (y 2)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcr - z_ac_qr
    ring_nf
    try reduce_mod_char
  have Pbcpq := om_pluecker (x 1) (x 2) (y 0) (y 1)
  simp only [h_bc, h_pq, h_bp, h_cq, h_bq, h_cp] at Pbcpq
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have h2 : (om (y 1) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pbcpq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_pq : (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_qr
    ring_nf
    try reduce_mod_char
  have t_cp : (om (x 2) (y 0)) = 0 := by
    linear_combination (norm := skip) h_cp + z_qr
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_qr
    ring_nf
    try reduce_mod_char
  have t_cq : (om (x 2) (y 1)) = 0 := by
    linear_combination (norm := skip) h_cq + z_qr
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases pz_or_pz_of_om (y 0) (y 1) t_pq nyd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (x 0) (x 1) (x 2) (y 1) hCn t_aq t_bq t_cq
      nxs hxz01 hxz02 hxz12
    have lr : PEq (y 2) (y 1) :=
      peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
    have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_add (vec_eq4 _ _
        (by change y 0 0 = x 0 0 + x 2 0; rw [hC.1, l0.1, l2.1, CharTwo.add_self_eq_zero])
        (by change y 0 1 = x 0 1 + x 2 1; rw [hC.2, l0.2, l2.2, CharTwo.add_self_eq_zero])
        (by change y 0 2 = x 0 2 + x 2 2; rw [hy02, hx02, hx22, CharTwo.add_self_eq_zero])
        (by change y 0 3 = x 0 3 + x 2 3; rw [hy03, hx03, hx23, zero_add]))
    have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [lr.1, l2.1])
        (by rw [lr.2, l2.2])
        (by rw [hy22, hx22])
        (by rw [hy23, hx23]))
    exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (x 0) (x 1) (x 2) (y 0) hCn t_ap t_bp t_cp
      nxs hxz01 hxz02 hxz12
    have lr : PEq (y 2) (y 0) :=
      peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
    have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_add (vec_eq4 _ _
        (by change y 1 0 = x 0 0 + x 2 0; rw [hC.1, l0.1, l2.1, CharTwo.add_self_eq_zero])
        (by change y 1 1 = x 0 1 + x 2 1; rw [hC.2, l0.2, l2.2, CharTwo.add_self_eq_zero])
        (by change y 1 2 = x 0 2 + x 2 2; rw [hy12, hx02, hx22, CharTwo.add_self_eq_zero])
        (by change y 1 3 = x 0 3 + x 2 3; rw [hy13, hx03, hx23, zero_add]))
    have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [lr.1, l2.1])
        (by rw [lr.2, l2.2])
        (by rw [hy22, hx22])
        (by rw [hy23, hx23]))
    exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩

/-- Pattern ABG of row 1 and GGA of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_ABG_GGA (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 0) (hx12 : x 1 2 = 0) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 0) (hxs : x 0 + x 1 + x 2 ≠ 0) (hyd : y 0 ≠ y 1)
    (hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxs : ¬ (x 0 0 + x 1 0 + x 2 0 = 0 ∧ x 0 1 + x 1 1 + x 2 1 = 0) :=
    not_psum_of_ne _ _ _ hxs (by rw [hx02, hx12, hx22]; decide)
      (by rw [hx03, hx13, hx23]; decide)
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E2 : (om (x 1) (x 2)) + (om (x 1) (y 1)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E3 : (om (x 1) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E4 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E5 : (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E6 : (om (x 1) (x 2)) + (om (x 1) (y 0)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E7 : (om (x 0) (x 2)) + (om (x 0) (y 2)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E8 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 2) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E9 : (om (x 0) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 2) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E10 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 2) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E11 : (om (x 0) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E12 : (om (x 0) (x 2)) + (om (x 0) (y 1)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 0) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E13 : (om (x 0) (x 2)) + (om (x 0) (y 0)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 2) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E14 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 2) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E15 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F16 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E16 : (om (x 0) (x 1)) = 0 := by
    have h := F16
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F17 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E17 : (om (x 0) (x 1)) + (om (x 0) (y 0)) + (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F17
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F18 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E18 : (om (x 0) (x 1)) + (om (x 0) (y 1)) + (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F18
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = 0 := by
    linear_combination (norm := skip) E16
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E7 + E9
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E5 + E7 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E7 + E8 + E9
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E9
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E5 + E10 + E14
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E5 + E6 + E10 + E14
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2 + E3 + E5 + E10 + E14
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = 0 := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E1 + E4 + E10 + E14
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E5 + E10 + E14
    ring_nf
    try reduce_mod_char
  have h_cr : (om (x 2) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E5
    ring_nf
    try reduce_mod_char
  have Pacpq := om_pluecker (x 0) (x 2) (y 0) (y 1)
  simp only [h_ac, h_ap, h_cq, h_aq, h_cp] at Pacpq
  have z_pq_qr : (om (y 0) (y 1)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pacpq
    ring_nf
    try reduce_mod_char
  have Pbcpq := om_pluecker (x 1) (x 2) (y 0) (y 1)
  simp only [h_bc, h_bp, h_cq, h_bq, h_cp] at Pbcpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pbcpq - z_pq_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_cr, h_ac, h_br, h_ar, h_bc] at Pabcr
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have h2 : (om (y 1) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcr - z_pq_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_pq : (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) z_pq
    ring_nf
    try reduce_mod_char
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_qr
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_cp : (om (x 2) (y 0)) = 0 := by
    linear_combination (norm := skip) h_cp + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_qr
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_cq : (om (x 2) (y 1)) = 0 := by
    linear_combination (norm := skip) h_cq + z_pq
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases pz_or_pz_of_om (y 0) (y 1) t_pq nyd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (x 0) (x 1) (x 2) (y 1) hCn t_aq t_bq t_cq
      nxs hxz01 hxz02 hxz12
    have lr : PEq (y 2) (y 1) :=
      peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
    have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
      mem_of_eq_add (vec_eq4 _ _
        (by change y 0 0 = x 0 0 + x 1 0; rw [hC.1, l0.1, l1.1, CharTwo.add_self_eq_zero])
        (by change y 0 1 = x 0 1 + x 1 1; rw [hC.2, l0.2, l1.2, CharTwo.add_self_eq_zero])
        (by change y 0 2 = x 0 2 + x 1 2; rw [hy02, hx02, hx12, add_zero])
        (by change y 0 3 = x 0 3 + x 1 3; rw [hy03, hx03, hx13, zero_add]))
    have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
      mem_of_eq_left (vec_eq4 _ _
        (by rw [lr.1, l0.1])
        (by rw [lr.2, l0.2])
        (by rw [hy22, hx02])
        (by rw [hy23, hx03]))
    exact hxy 0 1 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (x 0) (x 1) (x 2) (y 0) hCn t_ap t_bp t_cp
      nxs hxz01 hxz02 hxz12
    have lr : PEq (y 2) (y 0) :=
      peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
    have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
      mem_of_eq_add (vec_eq4 _ _
        (by change y 1 0 = x 0 0 + x 1 0; rw [hC.1, l0.1, l1.1, CharTwo.add_self_eq_zero])
        (by change y 1 1 = x 0 1 + x 1 1; rw [hC.2, l0.2, l1.2, CharTwo.add_self_eq_zero])
        (by change y 1 2 = x 0 2 + x 1 2; rw [hy12, hx02, hx12, add_zero])
        (by change y 1 3 = x 0 3 + x 1 3; rw [hy13, hx03, hx13, zero_add]))
    have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
      mem_of_eq_left (vec_eq4 _ _
        (by rw [lr.1, l0.1])
        (by rw [lr.2, l0.2])
        (by rw [hy22, hx02])
        (by rw [hy23, hx03]))
    exact hxy 0 1 1 2 (by decide) (by decide) ⟨mm1, mm2⟩

/-- Pattern ABG of row 1 and GGB of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_ABG_GGB (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 0) (hx12 : x 1 2 = 0) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 0) (hy23 : y 2 3 = 1) (hxs : x 0 + x 1 + x 2 ≠ 0) (hyd : y 0 ≠ y 1)
    (hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxs : ¬ (x 0 0 + x 1 0 + x 2 0 = 0 ∧ x 0 1 + x 1 1 + x 2 1 = 0) :=
    not_psum_of_ne _ _ _ hxs (by rw [hx02, hx12, hx22]; decide)
      (by rw [hx03, hx13, hx23]; decide)
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E2 : (om (x 1) (x 2)) + (om (x 1) (y 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (x 1) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E5 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E6 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E7 : (om (x 1) (x 2)) + (om (x 1) (y 0)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 2) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E8 : (om (x 1) (x 2)) + (om (x 1) (y 1)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E9 : (om (x 0) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E10 : (om (x 0) (x 2)) + (om (x 0) (y 1)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E11 : (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 2) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E12 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 0) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E13 : (om (x 0) (x 2)) + (om (x 0) (y 0)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 2) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E14 : (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 2) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E15 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F16 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E16 : (om (x 0) (x 1)) = 0 := by
    have h := F16
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F17 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E17 : (om (x 0) (x 1)) + (om (x 0) (y 0)) + (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F17
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F18 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E18 : (om (x 0) (x 1)) + (om (x 0) (y 1)) + (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F18
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = 0 := by
    linear_combination (norm := skip) E16
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E6 + E7 + E9 + E12
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E6 + E7 + E9 + E12 + E13
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E6 + E7 + E9 + E10 + E12
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = 0 := by
    linear_combination (norm := skip) E9
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2 + E7
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2 + E3 + E4 + E7
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E1 + E3 + E4 + E5 + E7
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E6 + E7
    ring_nf
    try reduce_mod_char
  have h_cr : (om (x 2) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E4 + E7
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3
    ring_nf
    try reduce_mod_char
  have Pbcpq := om_pluecker (x 1) (x 2) (y 0) (y 1)
  simp only [h_bc, h_bp, h_cq, h_bq, h_cp] at Pbcpq
  have z_pq_qr : (om (y 0) (y 1)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pbcpq
    ring_nf
    try reduce_mod_char
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_cr, h_ac, h_br, h_ar, h_bc] at Pabcr
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have h2 : (om (y 1) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcr - z_pq_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have Pacpq := om_pluecker (x 0) (x 2) (y 0) (y 1)
  simp only [h_ac, h_ap, h_cq, h_aq, h_cp] at Pacpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pacpq - z_pq_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_pq : (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) z_pq
    ring_nf
    try reduce_mod_char
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_qr
    ring_nf
    try reduce_mod_char
  have t_cp : (om (x 2) (y 0)) = 0 := by
    linear_combination (norm := skip) h_cp + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_qr
    ring_nf
    try reduce_mod_char
  have t_cq : (om (x 2) (y 1)) = 0 := by
    linear_combination (norm := skip) h_cq + z_pq
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases pz_or_pz_of_om (y 0) (y 1) t_pq nyd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (x 0) (x 1) (x 2) (y 1) hCn t_aq t_bq t_cq
      nxs hxz01 hxz02 hxz12
    have lr : PEq (y 2) (y 1) :=
      peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
    have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
      mem_of_eq_add (vec_eq4 _ _
        (by change y 0 0 = x 0 0 + x 1 0; rw [hC.1, l0.1, l1.1, CharTwo.add_self_eq_zero])
        (by change y 0 1 = x 0 1 + x 1 1; rw [hC.2, l0.2, l1.2, CharTwo.add_self_eq_zero])
        (by change y 0 2 = x 0 2 + x 1 2; rw [hy02, hx02, hx12, add_zero])
        (by change y 0 3 = x 0 3 + x 1 3; rw [hy03, hx03, hx13, zero_add]))
    have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [lr.1, l1.1])
        (by rw [lr.2, l1.2])
        (by rw [hy22, hx12])
        (by rw [hy23, hx13]))
    exact hxy 0 1 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (x 0) (x 1) (x 2) (y 0) hCn t_ap t_bp t_cp
      nxs hxz01 hxz02 hxz12
    have lr : PEq (y 2) (y 0) :=
      peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
    have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
      mem_of_eq_add (vec_eq4 _ _
        (by change y 1 0 = x 0 0 + x 1 0; rw [hC.1, l0.1, l1.1, CharTwo.add_self_eq_zero])
        (by change y 1 1 = x 0 1 + x 1 1; rw [hC.2, l0.2, l1.2, CharTwo.add_self_eq_zero])
        (by change y 1 2 = x 0 2 + x 1 2; rw [hy12, hx02, hx12, add_zero])
        (by change y 1 3 = x 0 3 + x 1 3; rw [hy13, hx03, hx13, zero_add]))
    have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [lr.1, l1.1])
        (by rw [lr.2, l1.2])
        (by rw [hy22, hx12])
        (by rw [hy23, hx13]))
    exact hxy 0 1 1 2 (by decide) (by decide) ⟨mm1, mm2⟩

/-- Pattern AAB of row 1 and ABG of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_AAB_ABG (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 0) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 0) (hx22 : x 2 2 = 0)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 0) (hy12 : y 1 2 = 0) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hys : y 0 + y 1 + y 2 ≠ 0)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nys : ¬ (y 0 0 + y 1 0 + y 2 0 = 0 ∧ y 0 1 + y 1 1 + y 2 1 = 0) :=
    not_psum_of_ne _ _ _ hys (by rw [hy02, hy12, hy22]; decide)
      (by rw [hy03, hy13, hy23]; decide)
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E0 : (om (x 1) (x 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 2) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E1 : (om (x 1) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E2 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E3 : (om (y 0) (y 1)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 2) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E4 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 0) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E5 : (om (x 0) (x 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E6 : (om (x 0) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E7 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 2) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E8 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E9 : (om (x 0) (x 1)) + (om (x 0) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E10 : (om (x 0) (y 1)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E11 : (om (x 0) (x 1)) + (om (x 1) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 1) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E12 : (om (x 1) (y 1)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E13 : (om (x 0) (x 1)) + (om (x 0) (y 0)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E14 : (om (x 0) (x 1)) + (om (x 1) (y 0)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E3 + E7 + E8 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) E5
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E6
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) E10
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E3 + E7 + E8 + E10
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) E0 + E4 + E5 + E8 + E10
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E0 + E2 + E3 + E5 + E8 + E10
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = 0 := by
    linear_combination (norm := skip) E3 + E5 + E8 + E10
    ring_nf
    try reduce_mod_char
  have h_pq : (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have Pabcq := om_pluecker (x 0) (x 1) (x 2) (y 1)
  simp only [h_ab, h_ac, h_bq, h_aq, h_bc] at Pabcq
  have z_cq_pr : (om (x 2) (y 1)) * (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcq
    ring_nf
    try reduce_mod_char
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_ac, h_br, h_ar, h_bc] at Pabcr
  have z_cr_pr : (om (x 2) (y 2)) * (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcr
    ring_nf
    try reduce_mod_char
  have Pabpr := om_pluecker (x 0) (x 1) (y 0) (y 2)
  simp only [h_ab, h_ap, h_br, h_ar, h_bp] at Pabpr
  have z_pr : (om (y 0) (y 2)) = 0 := by
    have h2 : (om (y 0) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabpr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ab : (om (x 0) (x 1)) = 0 := by
    linear_combination (norm := skip) h_ab + z_pr
    ring_nf
    try reduce_mod_char
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pr
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq
    ring_nf
    try reduce_mod_char
  have t_ar : (om (x 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_ar + z_pr
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pr
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq
    ring_nf
    try reduce_mod_char
  have t_br : (om (x 1) (y 2)) = 0 := by
    linear_combination (norm := skip) h_br + z_pr
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc
    ring_nf
    try reduce_mod_char
  rcases pz_or_pz_of_om (x 0) (x 1) t_ab nxd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (y 0) (y 1) (y 2) (x 1) hBn (om_swap_zero t_bp)
      (om_swap_zero t_bq) (om_swap_zero t_br) nys hyz01 hyz02 hyz12
    have lc : PEq (x 2) (x 1) :=
      peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
    have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [l1.1, lc.1])
        (by rw [l1.2, lc.2])
        (by rw [hy12, hx22])
        (by rw [hy13, hx23]))
    have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_add (vec_eq4 _ _
        (by change y 2 0 = x 0 0 + x 2 0; rw [l2.1, hB.1, lc.1, zero_add])
        (by change y 2 1 = x 0 1 + x 2 1; rw [l2.2, hB.2, lc.2, zero_add])
        (by change y 2 2 = x 0 2 + x 2 2; rw [hy22, hx02, hx22, add_zero])
        (by change y 2 3 = x 0 3 + x 2 3; rw [hy23, hx03, hx23, zero_add]))
    exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (y 0) (y 1) (y 2) (x 0) hBn (om_swap_zero t_ap)
      (om_swap_zero t_aq) (om_swap_zero t_ar) nys hyz01 hyz02 hyz12
    have lc : PEq (x 2) (x 0) :=
      peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
    have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_left (vec_eq4 _ _
        (by rw [l0.1])
        (by rw [l0.2])
        (by rw [hy02, hx02])
        (by rw [hy03, hx03]))
    have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [l1.1, lc.1])
        (by rw [l1.2, lc.2])
        (by rw [hy12, hx22])
        (by rw [hy13, hx23]))
    exact hxy 0 2 0 1 (by decide) (by decide) ⟨mm0, mm1⟩

/-- Pattern AAB of row 1 and AAB of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_AAB_AAB (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 0) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 0) (hx22 : x 2 2 = 0)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 0) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 0)
    (hy22 : y 2 2 = 0) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (_hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (_hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (_hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (_hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have F0 : flatY (x 2) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E0 : (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 2) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E1 : (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E2 : (om (x 0) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E3 : (om (x 0) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 0) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E4 : (om (x 0) (x 1)) + (om (x 0) (y 1)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 1) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E5 : (om (x 0) (x 1)) + (om (x 1) (y 1)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 0) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E6 : (om (x 0) (x 1)) + (om (x 0) (y 0)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 1) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E7 : (om (x 0) (x 1)) + (om (x 1) (y 0)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E3 + E4
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ab, h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabpq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩

/-- Pattern AAB of row 1 and AAG of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_AAB_AAG (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 0) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 0) (hx22 : x 2 2 = 0)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 0) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 0)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (_hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (_hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (_hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (_hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have F0 : flatY (x 2) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E0 : (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 2) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E1 : (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E2 : (om (x 0) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E3 : (om (x 0) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 0) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E4 : (om (x 0) (x 1)) + (om (x 0) (y 1)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 1) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E5 : (om (x 0) (x 1)) + (om (x 1) (y 1)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 0) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E6 : (om (x 0) (x 1)) + (om (x 0) (y 0)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 1) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E7 : (om (x 0) (x 1)) + (om (x 1) (y 0)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E3 + E4
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ab, h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabpq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩

/-- Pattern AAB of row 1 and BBA of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_AAB_BBA (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 0) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 0) (hx22 : x 2 2 = 0)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 0) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 0) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 0) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (x 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E1 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E2 : (om (y 1) (y 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 2) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E5 : (om (x 0) (x 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E6 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E7 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E8 : (om (x 0) (y 1)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E9 : (om (x 0) (y 0)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E10 : (om (x 1) (y 1)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E11 : (om (x 1) (y 0)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) E5
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) E2 + E4 + E6 + E7 + E8
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) E8
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) E0 + E2 + E3 + E4 + E5 + E6 + E8
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) E0 + E1 + E5 + E6 + E8
    ring_nf
    try reduce_mod_char
  have h_cr : (om (x 2) (y 2)) = 0 := by
    linear_combination (norm := skip) E2 + E5 + E6 + E8
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) E4
    ring_nf
    try reduce_mod_char
  have h_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_ab_cp : (om (x 0) (x 1)) * (om (x 2) (y 0)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pabcq := om_pluecker (x 0) (x 1) (x 2) (y 1)
  simp only [h_ac, h_bq, h_aq, h_bc] at Pabcq
  have z_ab_cq : (om (x 0) (x 1)) * (om (x 2) (y 1)) = 0 := by
    linear_combination (norm := skip) Pabcq
    ring_nf
    try reduce_mod_char
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_ab_pq : (om (x 0) (x 1)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pabpq
    ring_nf
    try reduce_mod_char
  have Pacpr := om_pluecker (x 0) (x 2) (y 0) (y 2)
  simp only [h_ac, h_pr, h_ap, h_cr] at Pacpr
  have z_ar_cp : (om (x 0) (y 2)) * (om (x 2) (y 0)) = 0 := by
    linear_combination (norm := skip) Pacpr
    ring_nf
    try reduce_mod_char
  have Pacqr := om_pluecker (x 0) (x 2) (y 1) (y 2)
  simp only [h_ac, h_qr, h_aq, h_cr] at Pacqr
  have z_ar_cq : (om (x 0) (y 2)) * (om (x 2) (y 1)) = 0 := by
    linear_combination (norm := skip) Pacqr
    ring_nf
    try reduce_mod_char
  have Papqr := om_pluecker (x 0) (y 0) (y 1) (y 2)
  simp only [h_ap, h_qr, h_aq, h_pr] at Papqr
  have z_ar_pq : (om (x 0) (y 2)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Papqr
    ring_nf
    try reduce_mod_char
  have Pbcpr := om_pluecker (x 1) (x 2) (y 0) (y 2)
  simp only [h_bc, h_pr, h_bp, h_cr] at Pbcpr
  have z_br_cp : (om (x 1) (y 2)) * (om (x 2) (y 0)) = 0 := by
    linear_combination (norm := skip) Pbcpr
    ring_nf
    try reduce_mod_char
  have Pbcqr := om_pluecker (x 1) (x 2) (y 1) (y 2)
  simp only [h_bc, h_qr, h_bq, h_cr] at Pbcqr
  have z_br_cq : (om (x 1) (y 2)) * (om (x 2) (y 1)) = 0 := by
    linear_combination (norm := skip) Pbcqr
    ring_nf
    try reduce_mod_char
  have Pbpqr := om_pluecker (x 1) (y 0) (y 1) (y 2)
  simp only [h_bp, h_qr, h_bq, h_pr] at Pbpqr
  have z_br_pq : (om (x 1) (y 2)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pbpqr
    ring_nf
    try reduce_mod_char
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) h_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩

/-- Pattern AAB of row 1 and BBG of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_AAB_BBG (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 0) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 0) (hx22 : x 2 2 = 0)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 0) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 0) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (x 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E1 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E2 : (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 2) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 2) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E5 : (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E6 : (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E7 : (om (x 0) (x 2)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E8 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 2) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E9 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E10 : (om (x 0) (y 1)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E11 : (om (x 0) (y 0)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E12 : (om (x 1) (y 1)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E13 : (om (x 1) (y 0)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) E7
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) E2 + E4 + E5 + E6 + E8 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) E10
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) E0 + E2 + E3 + E4 + E5 + E6 + E7 + E8 + E10
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) E0 + E1 + E7 + E8 + E10
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2 + E5 + E6
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_cr : (om (x 2) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E7 + E8 + E10
    ring_nf
    try reduce_mod_char
  have h_pq : (om (y 0) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2 + E5
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2 + E4 + E5 + E6
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_cp, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_ab_qr : (om (x 0) (x 1)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pacpr := om_pluecker (x 0) (x 2) (y 0) (y 2)
  simp only [h_ac, h_pr, h_ap, h_cr, h_cp] at Pacpr
  have z_ar_qr : (om (x 0) (y 2)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pacpr
    ring_nf
    try reduce_mod_char
  have Pbcpr := om_pluecker (x 1) (x 2) (y 0) (y 2)
  simp only [h_bc, h_pr, h_bp, h_cr, h_cp] at Pbcpr
  have z_br_qr : (om (x 1) (y 2)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pbcpr
    ring_nf
    try reduce_mod_char
  have Pcpqr := om_pluecker (x 2) (y 0) (y 1) (y 2)
  simp only [h_cp, h_cq, h_pr, h_cr, h_pq] at Pcpqr
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have h2 : (om (y 1) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pcpqr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 0 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 0 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 0 2 + x 2 2; rw [hy22, hx02, hx22, add_zero])
          (by change y 2 3 = x 0 3 + x 2 3; rw [hy23, hx03, hx23, zero_add]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 0 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 0 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 0 2 + x 2 2; rw [hy22, hx02, hx22, add_zero])
          (by change y 2 3 = x 0 3 + x 2 3; rw [hy23, hx03, hx23, zero_add]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 1 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 1 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 1 2 + x 2 2; rw [hy22, hx12, hx22, add_zero])
          (by change y 2 3 = x 1 3 + x 2 3; rw [hy23, hx13, hx23, zero_add]))
      exact hxy 1 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 1 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 1 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 1 2 + x 2 2; rw [hy22, hx12, hx22, add_zero])
          (by change y 2 3 = x 1 3 + x 2 3; rw [hy23, hx13, hx23, zero_add]))
      exact hxy 1 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩

/-- Pattern AAB of row 1 and GGA of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_AAB_GGA (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 0) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 0) (hx22 : x 2 2 = 0)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 0) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (x 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E1 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E2 : (om (x 1) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 2) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (x 1) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E5 : (om (x 0) (x 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E6 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E7 : (om (x 0) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 2) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E8 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 2) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E9 : (om (x 0) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E10 : (om (x 0) (x 1)) + (om (x 0) (y 2)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E11 : (om (x 0) (x 1)) + (om (x 1) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E12 : (om (x 0) (x 1)) + (om (x 0) (y 1)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E13 : (om (x 0) (x 1)) + (om (x 0) (y 0)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E14 : (om (x 0) (x 1)) + (om (x 1) (y 1)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E15 : (om (x 0) (x 1)) + (om (x 1) (y 0)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E7 + E10
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) E5
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2 + E4 + E6 + E7 + E8 + E10 + E12
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E7 + E10 + E12
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E7
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2 + E3 + E4 + E5 + E6 + E7 + E10 + E12
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E1 + E5 + E6 + E7 + E10 + E12
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_cr : (om (x 2) (y 2)) = 0 := by
    linear_combination (norm := skip) E5 + E6 + E7 + E10 + E12
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2 + E4
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_cp_qr : (om (x 2) (y 0)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pabcq := om_pluecker (x 0) (x 1) (x 2) (y 1)
  simp only [h_ab, h_ac, h_bq, h_aq, h_bc] at Pabcq
  have z_cq_qr : (om (x 2) (y 1)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcq
    ring_nf
    try reduce_mod_char
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ab, h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_pq_qr : (om (y 0) (y 1)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabpq
    ring_nf
    try reduce_mod_char
  have Pabpr := om_pluecker (x 0) (x 1) (y 0) (y 2)
  simp only [h_ab, h_pr, h_ap, h_br, h_ar, h_bp] at Pabpr
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have h2 : (om (y 1) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabpr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_qr
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_qr
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_qr
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_qr
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 1 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 0 1 = x 1 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 0 2 = x 1 2 + x 2 2; rw [hy02, hx12, hx22, add_zero])
          (by change y 0 3 = x 1 3 + x 2 3; rw [hy03, hx13, hx23, zero_add]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 1 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 1 1 = x 1 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 1 2 = x 1 2 + x 2 2; rw [hy12, hx12, hx22, add_zero])
          (by change y 1 3 = x 1 3 + x 2 3; rw [hy13, hx13, hx23, zero_add]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 0 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 0 2 = x 0 2 + x 2 2; rw [hy02, hx02, hx22, add_zero])
          (by change y 0 3 = x 0 3 + x 2 3; rw [hy03, hx03, hx23, zero_add]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 1 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 1 2 = x 0 2 + x 2 2; rw [hy12, hx02, hx22, add_zero])
          (by change y 1 3 = x 0 3 + x 2 3; rw [hy13, hx03, hx23, zero_add]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩

/-- Pattern AAB of row 1 and GGB of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_AAB_GGB (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 0) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 0) (hx22 : x 2 2 = 0)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 0) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have F0 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E0 : (om (x 1) (x 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E1 : (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E2 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 2) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 2) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E5 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E6 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 0) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E7 : (om (x 0) (x 2)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 2) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E8 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 2) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E9 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 2) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E10 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 2) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E11 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E12 : (om (x 0) (y 2)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 0) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E13 : (om (x 0) (x 1)) + (om (x 0) (y 1)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E14 : (om (x 1) (y 2)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 1) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E15 : (om (x 0) (x 1)) + (om (x 1) (y 1)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F16 : flatY (x 0) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E16 : (om (x 0) (x 1)) + (om (x 0) (y 0)) = 0 := by
    have h := F16
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F17 : flatY (x 1) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E17 : (om (x 0) (x 1)) + (om (x 1) (y 0)) = 0 := by
    have h := F17
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2 + E3 + E4 + E8 + E11 + E12 + E13
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) E7
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E8 + E10 + E12
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2 + E3 + E4 + E8 + E11 + E12
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = 0 := by
    linear_combination (norm := skip) E12
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E5 + E7 + E8 + E12
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E1 + E2 + E3 + E4 + E6 + E7 + E8 + E12
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = 0 := by
    linear_combination (norm := skip) E0 + E2 + E7 + E8 + E12
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2 + E3 + E4 + E7 + E8 + E12
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E7 + E8 + E12
    ring_nf
    try reduce_mod_char
  have h_cr : (om (x 2) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E3
    ring_nf
    try reduce_mod_char
  have Pcpqr := om_pluecker (x 2) (y 0) (y 1) (y 2)
  simp only [h_cp, h_cq, h_pr, h_cr] at Pcpqr
  have z_pq_qr : (om (y 0) (y 1)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pcpqr
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_cp, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have h2 : (om (y 1) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcp - z_pq_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ab, h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabpq - z_pq_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 0 0 + x 2 0; rw [lnk.1, hB.1, lc.1, zero_add])
          (by change y 1 1 = x 0 1 + x 2 1; rw [lnk.2, hB.2, lc.2, zero_add])
          (by change y 1 2 = x 0 2 + x 2 2; rw [hy12, hx02, hx22, add_zero])
          (by change y 1 3 = x 0 3 + x 2 3; rw [hy13, hx03, hx23, zero_add]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 0 0 + x 2 0; rw [lnk.1, hB.1, lc.1, zero_add])
          (by change y 0 1 = x 0 1 + x 2 1; rw [lnk.2, hB.2, lc.2, zero_add])
          (by change y 0 2 = x 0 2 + x 2 2; rw [hy02, hx02, hx22, add_zero])
          (by change y 0 3 = x 0 3 + x 2 3; rw [hy03, hx03, hx23, zero_add]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 0 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 0 2 = x 0 2 + x 2 2; rw [hy02, hx02, hx22, add_zero])
          (by change y 0 3 = x 0 3 + x 2 3; rw [hy03, hx03, hx23, zero_add]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 1 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 1 2 = x 0 2 + x 2 2; rw [hy12, hx02, hx22, add_zero])
          (by change y 1 3 = x 0 3 + x 2 3; rw [hy13, hx03, hx23, zero_add]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩

/-- Pattern AAG of row 1 and ABG of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_AAG_ABG (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 0) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 0) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 0) (hy12 : y 1 2 = 0) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hys : y 0 + y 1 + y 2 ≠ 0)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nys : ¬ (y 0 0 + y 1 0 + y 2 0 = 0 ∧ y 0 1 + y 1 1 + y 2 1 = 0) :=
    not_psum_of_ne _ _ _ hys (by rw [hy02, hy12, hy22]; decide)
      (by rw [hy03, hy13, hy23]; decide)
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have F0 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E0 : (om (x 1) (x 2)) + (om (x 1) (y 0)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 2) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E1 : (om (x 1) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E2 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E3 : (om (y 0) (y 1)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 2) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E4 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 0) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E5 : (om (x 0) (x 2)) + (om (x 0) (y 0)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E6 : (om (x 0) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E7 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 2) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E8 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E9 : (om (x 0) (x 1)) + (om (x 0) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E10 : (om (x 0) (y 1)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E11 : (om (x 0) (x 1)) + (om (x 1) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 1) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E12 : (om (x 1) (y 1)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 0) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E13 : (om (x 0) (x 1)) + (om (x 0) (y 0)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 1) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E14 : (om (x 0) (x 1)) + (om (x 1) (y 0)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E3 + E7 + E8 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E5 + E6
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E6
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) E10
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E3 + E7 + E8 + E10
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E0 + E1
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) E0 + E1 + E4 + E5 + E6 + E8 + E10
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E0 + E1 + E2 + E3 + E5 + E6 + E8 + E10
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E3 + E5 + E6 + E8 + E10
    ring_nf
    try reduce_mod_char
  have h_pq : (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_cp, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_pr : (om (y 0) (y 2)) = 0 := by
    have h2 : (om (y 0) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcp
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ab : (om (x 0) (x 1)) = 0 := by
    linear_combination (norm := skip) h_ab + z_pr
    ring_nf
    try reduce_mod_char
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pr
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq
    ring_nf
    try reduce_mod_char
  have t_ar : (om (x 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_ar + z_pr
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pr
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq
    ring_nf
    try reduce_mod_char
  have t_br : (om (x 1) (y 2)) = 0 := by
    linear_combination (norm := skip) h_br + z_pr
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_pr
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_pr
    ring_nf
    try reduce_mod_char
  rcases pz_or_pz_of_om (x 0) (x 1) t_ab nxd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (y 0) (y 1) (y 2) (x 1) hBn (om_swap_zero t_bp)
      (om_swap_zero t_bq) (om_swap_zero t_br) nys hyz01 hyz02 hyz12
    have lc : PEq (x 2) (x 1) :=
      peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
    have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_add (vec_eq4 _ _
        (by change y 1 0 = x 0 0 + x 2 0; rw [l1.1, hB.1, lc.1, zero_add])
        (by change y 1 1 = x 0 1 + x 2 1; rw [l1.2, hB.2, lc.2, zero_add])
        (by change y 1 2 = x 0 2 + x 2 2; rw [hy12, hx02, hx22, CharTwo.add_self_eq_zero])
        (by change y 1 3 = x 0 3 + x 2 3; rw [hy13, hx03, hx23, zero_add]))
    have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [l2.1, lc.1])
        (by rw [l2.2, lc.2])
        (by rw [hy22, hx22])
        (by rw [hy23, hx23]))
    exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (y 0) (y 1) (y 2) (x 0) hBn (om_swap_zero t_ap)
      (om_swap_zero t_aq) (om_swap_zero t_ar) nys hyz01 hyz02 hyz12
    have lc : PEq (x 2) (x 0) :=
      peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
    have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_left (vec_eq4 _ _
        (by rw [l0.1])
        (by rw [l0.2])
        (by rw [hy02, hx02])
        (by rw [hy03, hx03]))
    have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [l2.1, lc.1])
        (by rw [l2.2, lc.2])
        (by rw [hy22, hx22])
        (by rw [hy23, hx23]))
    exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩

/-- Pattern AAG of row 1 and AAB of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_AAG_AAB (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 0) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 0) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 0) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 0)
    (hy22 : y 2 2 = 0) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (_hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (_hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (_hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (_hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have F0 : flatY (x 2) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E0 : (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 2) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E1 : (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E2 : (om (x 0) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E3 : (om (x 0) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 0) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E4 : (om (x 0) (x 1)) + (om (x 0) (y 1)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 1) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E5 : (om (x 0) (x 1)) + (om (x 1) (y 1)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 0) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E6 : (om (x 0) (x 1)) + (om (x 0) (y 0)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 1) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E7 : (om (x 0) (x 1)) + (om (x 1) (y 0)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E3 + E4
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ab, h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabpq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩

/-- Pattern AAG of row 1 and AAG of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_AAG_AAG (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 0) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 0) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 0) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 0)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (_hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (_hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (_hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (_hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have F0 : flatY (x 2) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E0 : (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 2) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E1 : (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E2 : (om (x 0) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E3 : (om (x 0) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 0) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E4 : (om (x 0) (x 1)) + (om (x 0) (y 1)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 1) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E5 : (om (x 0) (x 1)) + (om (x 1) (y 1)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 0) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E6 : (om (x 0) (x 1)) + (om (x 0) (y 0)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 1) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E7 : (om (x 0) (x 1)) + (om (x 1) (y 0)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E3 + E4
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ab, h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabpq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩

/-- Pattern AAG of row 1 and BBA of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_AAG_BBA (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 0) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 0) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 0) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 0) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 0) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (x 2)) + (om (x 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E1 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E2 : (om (y 1) (y 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 2) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E5 : (om (x 0) (x 2)) + (om (x 0) (y 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E6 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E7 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E8 : (om (x 0) (x 1)) + (om (x 0) (y 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E9 : (om (x 0) (x 1)) + (om (x 1) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E10 : (om (x 0) (y 1)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E11 : (om (x 0) (y 0)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E12 : (om (x 1) (y 1)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E13 : (om (x 1) (y 0)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E2 + E5 + E6 + E8 + E10
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E2 + E6 + E10
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) E2 + E4 + E6 + E7 + E10
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) E10
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E2 + E5 + E6 + E10
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E0 + E2 + E5 + E6 + E8 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) E0 + E2 + E3 + E4 + E5 + E6 + E8 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) E0 + E1 + E5 + E6 + E8 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E2 + E5 + E6 + E8 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) E4
    ring_nf
    try reduce_mod_char
  have h_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_cp_cr : (om (x 2) (y 0)) * (om (x 2) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pabcq := om_pluecker (x 0) (x 1) (x 2) (y 1)
  simp only [h_ab, h_ac, h_bq, h_aq, h_bc] at Pabcq
  have z_cq_cr : (om (x 2) (y 1)) * (om (x 2) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcq
    ring_nf
    try reduce_mod_char
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_ac, h_br, h_ar, h_bc] at Pabcr
  have z_cr : (om (x 2) (y 2)) = 0 := by
    have h2 : (om (x 2) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_cr
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_cr
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) h_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 1 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 0 1 = x 1 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 0 2 = x 1 2 + x 2 2; rw [hy02, hx12, hx22, CharTwo.add_self_eq_zero])
          (by change y 0 3 = x 1 3 + x 2 3; rw [hy03, hx13, hx23, zero_add]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 1 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 1 1 = x 1 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 1 2 = x 1 2 + x 2 2; rw [hy12, hx12, hx22, CharTwo.add_self_eq_zero])
          (by change y 1 3 = x 1 3 + x 2 3; rw [hy13, hx13, hx23, zero_add]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 0 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 0 2 = x 0 2 + x 2 2; rw [hy02, hx02, hx22, CharTwo.add_self_eq_zero])
          (by change y 0 3 = x 0 3 + x 2 3; rw [hy03, hx03, hx23, zero_add]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 1 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 1 2 = x 0 2 + x 2 2; rw [hy12, hx02, hx22, CharTwo.add_self_eq_zero])
          (by change y 1 3 = x 0 3 + x 2 3; rw [hy13, hx03, hx23, zero_add]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩

/-- Pattern AAG of row 1 and BBG of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_AAG_BBG (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 0) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 0) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 0) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 0) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (x 2)) + (om (x 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (x 1) (y 1)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E2 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E3 : (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (x 1) (y 0)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 2) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E5 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E6 : (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E7 : (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 2) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E8 : (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E9 : (om (x 0) (x 2)) + (om (x 0) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E10 : (om (x 0) (y 1)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E11 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E12 : (om (x 0) (y 0)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 2) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E13 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E14 : (om (x 0) (x 1)) + (om (x 0) (y 2)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E15 : (om (x 0) (x 1)) + (om (x 1) (y 2)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (x 2) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E9 + E10 + E11 + E14
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (x 2) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E10 + E11
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) E12
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) E10
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (x 2) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E9 + E10 + E11
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (x 2) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) E4
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (x 2) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E1 + E2
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2 + E4 + E5 + E6
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have h_pq : (om (y 0) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E3 + E7
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2 + E4 + E5
    ring_nf
    try reduce_mod_char
  have Pcpqr := om_pluecker (x 2) (y 0) (y 1) (y 2)
  simp only [h_cp, h_cq, h_pr, h_pq] at Pcpqr
  have z_cr_qr : (om (x 2) (y 2)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pcpqr
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_cp, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have h2 : (om (y 1) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcp - z_cr_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_ac, h_br, h_ar, h_bc] at Pabcr
  have z_cr : (om (x 2) (y 2)) = 0 := by
    have h2 : (om (x 2) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcr - z_cr_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_cr + z_qr
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_cr + z_qr
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 0 0 + x 2 0; rw [lnk.1, hB.1, lc.1, zero_add])
          (by change y 1 1 = x 0 1 + x 2 1; rw [lnk.2, hB.2, lc.2, zero_add])
          (by change y 1 2 = x 0 2 + x 2 2; rw [hy12, hx02, hx22, CharTwo.add_self_eq_zero])
          (by change y 1 3 = x 0 3 + x 2 3; rw [hy13, hx03, hx23, zero_add]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 0 0 + x 2 0; rw [lnk.1, hB.1, lc.1, zero_add])
          (by change y 0 1 = x 0 1 + x 2 1; rw [lnk.2, hB.2, lc.2, zero_add])
          (by change y 0 2 = x 0 2 + x 2 2; rw [hy02, hx02, hx22, CharTwo.add_self_eq_zero])
          (by change y 0 3 = x 0 3 + x 2 3; rw [hy03, hx03, hx23, zero_add]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 0 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 0 2 = x 0 2 + x 2 2; rw [hy02, hx02, hx22, CharTwo.add_self_eq_zero])
          (by change y 0 3 = x 0 3 + x 2 3; rw [hy03, hx03, hx23, zero_add]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 1 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 1 2 = x 0 2 + x 2 2; rw [hy12, hx02, hx22, CharTwo.add_self_eq_zero])
          (by change y 1 3 = x 0 3 + x 2 3; rw [hy13, hx03, hx23, zero_add]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩

/-- Pattern AAG of row 1 and GGA of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_AAG_GGA (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 0) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 0) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 0) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (x 2)) + (om (x 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E1 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E2 : (om (x 1) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 2) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (x 1) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E5 : (om (x 0) (x 2)) + (om (x 0) (y 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E6 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E7 : (om (x 0) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 2) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E8 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 2) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E9 : (om (x 0) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E10 : (om (x 0) (x 1)) + (om (x 0) (y 1)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E11 : (om (x 0) (x 1)) + (om (x 0) (y 0)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E12 : (om (x 0) (x 1)) + (om (x 1) (y 1)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E13 : (om (x 0) (x 1)) + (om (x 1) (y 0)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E5 + E6 + E7 + E10
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E5 + E7
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E2 + E4 + E5 + E7 + E8
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E5 + E6 + E7
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E7
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E4
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E0 + E1 + E2
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2 + E4
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_cp_cr : (om (x 2) (y 0)) * (om (x 2) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pabcq := om_pluecker (x 0) (x 1) (x 2) (y 1)
  simp only [h_ab, h_ac, h_bq, h_aq, h_bc] at Pabcq
  have z_cq_cr : (om (x 2) (y 1)) * (om (x 2) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcq
    ring_nf
    try reduce_mod_char
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_ac, h_br, h_ar, h_bc] at Pabcr
  have z_cr : (om (x 2) (y 2)) = 0 := by
    have h2 : (om (x 2) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have Pacpq := om_pluecker (x 0) (x 2) (y 0) (y 1)
  simp only [h_ac, h_ap, h_aq] at Pacpq
  have z_pq_qr : (om (y 0) (y 1)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pacpq - z_cp_cr - z_cq_cr
    ring_nf
    try reduce_mod_char
  have t_ab : (om (x 0) (x 1)) = 0 := by
    linear_combination (norm := skip) h_ab + z_cr
    ring_nf
    try reduce_mod_char
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have e1 : (om (x 0) (x 2)) = (om (y 1) (y 2)) := by
      linear_combination (norm := skip) h_ac
      ring_nf
      try reduce_mod_char
    have e2 : (om (x 1) (x 2)) = (om (y 1) (y 2)) := by
      linear_combination (norm := skip) h_bc
      ring_nf
      try reduce_mod_char
    rcases pz_or_pz_of_om (x 0) (x 1) t_ab nxd with ⟨h, -⟩ | ⟨h, -⟩
    · rw [← e1]
      exact om_pz_left h _
    · rw [← e2]
      exact om_pz_left h _
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_cr
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_cr
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_cr
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_cr
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_qr
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_qr
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩

/-- Pattern AAG of row 1 and GGB of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_AAG_GGB (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 0) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 0) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 0) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (x 1) (x 2)) + (om (x 1) (y 1)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E2 : (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E3 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (x 1) (x 2)) + (om (x 1) (y 0)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 2) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E5 : (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E6 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E7 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 2) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E8 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E9 : (om (x 0) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E10 : (om (x 0) (x 2)) + (om (x 0) (y 1)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 2) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E11 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E12 : (om (x 0) (x 2)) + (om (x 0) (y 0)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 2) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E13 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 2) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E14 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 2) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E15 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F16 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E16 : (om (x 0) (x 1)) + (om (x 0) (y 1)) = 0 := by
    have h := F16
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F17 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E17 : (om (x 0) (x 1)) + (om (x 0) (y 0)) = 0 := by
    have h := F17
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F18 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E18 : (om (x 0) (x 1)) + (om (x 1) (y 1)) = 0 := by
    have h := F18
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F19 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E19 : (om (x 0) (x 1)) + (om (x 1) (y 0)) = 0 := by
    have h := F19
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E4 + E7 + E9 + E10 + E11 + E16
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E4 + E7 + E9 + E11
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E4 + E7 + E9 + E11 + E12
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E4 + E7 + E9 + E10 + E11
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = 0 := by
    linear_combination (norm := skip) E9
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E4 + E7
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E7
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E1 + E3 + E4 + E7
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = 0 := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E2 + E3 + E4 + E5 + E6 + E7
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E4 + E7
    ring_nf
    try reduce_mod_char
  have h_cr : (om (x 2) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2 + E5
    ring_nf
    try reduce_mod_char
  have Pcpqr := om_pluecker (x 2) (y 0) (y 1) (y 2)
  simp only [h_cp, h_cq, h_pr, h_cr] at Pcpqr
  have z_pq_qr : (om (y 0) (y 1)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pcpqr
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_cp, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcp - z_pq_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_cr, h_ac, h_br, h_ar, h_bc] at Pabcr
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have h2 : (om (y 1) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcr - z_pq_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 0 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 0 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 0 2 + x 2 2; rw [hy22, hx02, hx22, CharTwo.add_self_eq_zero])
          (by change y 2 3 = x 0 3 + x 2 3; rw [hy23, hx03, hx23, zero_add]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 0 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 0 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 0 2 + x 2 2; rw [hy22, hx02, hx22, CharTwo.add_self_eq_zero])
          (by change y 2 3 = x 0 3 + x 2 3; rw [hy23, hx03, hx23, zero_add]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 1 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 1 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 1 2 + x 2 2; rw [hy22, hx12, hx22, CharTwo.add_self_eq_zero])
          (by change y 2 3 = x 1 3 + x 2 3; rw [hy23, hx13, hx23, zero_add]))
      exact hxy 1 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 1 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 1 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 1 2 + x 2 2; rw [hy22, hx12, hx22, CharTwo.add_self_eq_zero])
          (by change y 2 3 = x 1 3 + x 2 3; rw [hy23, hx13, hx23, zero_add]))
      exact hxy 1 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩

/-- Pattern BBA of row 1 and ABG of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_BBA_ABG (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 0) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 0) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 0) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 0) (hy12 : y 1 2 = 0) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hys : y 0 + y 1 + y 2 ≠ 0)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nys : ¬ (y 0 0 + y 1 0 + y 2 0 = 0 ∧ y 0 1 + y 1 1 + y 2 1 = 0) :=
    not_psum_of_ne _ _ _ hys (by rw [hy02, hy12, hy22]; decide)
      (by rw [hy03, hy13, hy23]; decide)
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (x 1) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E2 : (om (x 1) (x 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E3 : (om (y 0) (y 1)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E4 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E5 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 0) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E6 : (om (x 0) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E7 : (om (x 0) (x 2)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 0) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E8 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E9 : (om (x 1) (y 0)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E10 : (om (x 0) (x 1)) + (om (x 1) (y 2)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 1) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E11 : (om (x 0) (y 0)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 1) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E12 : (om (x 0) (x 1)) + (om (x 0) (y 2)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E13 : (om (x 0) (x 1)) + (om (x 1) (y 1)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E14 : (om (x 0) (x 1)) + (om (x 0) (y 1)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E4 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) E7
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) E2 + E4 + E7 + E8 + E9
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E6
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2 + E3 + E4 + E5 + E7 + E9
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) E9
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E4 + E9
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = 0 := by
    linear_combination (norm := skip) E2 + E3 + E4 + E9
    ring_nf
    try reduce_mod_char
  have h_pq : (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_cp_qr : (om (x 2) (y 0)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_ac, h_br, h_ar, h_bc] at Pabcr
  have z_cr_qr : (om (x 2) (y 2)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcr
    ring_nf
    try reduce_mod_char
  have Pabpr := om_pluecker (x 0) (x 1) (y 0) (y 2)
  simp only [h_ab, h_ap, h_br, h_ar, h_bp] at Pabpr
  have z_pr_qr : (om (y 0) (y 2)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabpr
    ring_nf
    try reduce_mod_char
  have Pabqr := om_pluecker (x 0) (x 1) (y 1) (y 2)
  simp only [h_ab, h_aq, h_br, h_ar, h_bq] at Pabqr
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have h2 : (om (y 1) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabqr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ab : (om (x 0) (x 1)) = 0 := by
    linear_combination (norm := skip) h_ab + z_qr
    ring_nf
    try reduce_mod_char
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_qr
    ring_nf
    try reduce_mod_char
  have t_ar : (om (x 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_ar + z_qr
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_qr
    ring_nf
    try reduce_mod_char
  have t_br : (om (x 1) (y 2)) = 0 := by
    linear_combination (norm := skip) h_br + z_qr
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc
    ring_nf
    try reduce_mod_char
  rcases pz_or_pz_of_om (x 0) (x 1) t_ab nxd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (y 0) (y 1) (y 2) (x 1) hBn (om_swap_zero t_bp)
      (om_swap_zero t_bq) (om_swap_zero t_br) nys hyz01 hyz02 hyz12
    have lc : PEq (x 2) (x 1) :=
      peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
    have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [l0.1, lc.1])
        (by rw [l0.2, lc.2])
        (by rw [hy02, hx22])
        (by rw [hy03, hx23]))
    have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_add (vec_eq4 _ _
        (by change y 2 0 = x 0 0 + x 2 0; rw [l2.1, hB.1, lc.1, zero_add])
        (by change y 2 1 = x 0 1 + x 2 1; rw [l2.2, hB.2, lc.2, zero_add])
        (by change y 2 2 = x 0 2 + x 2 2; rw [hy22, hx02, hx22, zero_add])
        (by change y 2 3 = x 0 3 + x 2 3; rw [hy23, hx03, hx23, add_zero]))
    exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (y 0) (y 1) (y 2) (x 0) hBn (om_swap_zero t_ap)
      (om_swap_zero t_aq) (om_swap_zero t_ar) nys hyz01 hyz02 hyz12
    have lc : PEq (x 2) (x 0) :=
      peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
    have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [l0.1, lc.1])
        (by rw [l0.2, lc.2])
        (by rw [hy02, hx22])
        (by rw [hy03, hx23]))
    have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_left (vec_eq4 _ _
        (by rw [l1.1])
        (by rw [l1.2])
        (by rw [hy12, hx02])
        (by rw [hy13, hx03]))
    exact hxy 0 2 0 1 (by decide) (by decide) ⟨mm0, mm1⟩

/-- Pattern BBA of row 1 and AAB of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_BBA_AAB (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 0) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 0) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 0) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 0) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 0)
    (hy22 : y 2 2 = 0) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (y 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E2 : (om (x 1) (x 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (y 0) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 0) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E5 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E6 : (om (x 0) (x 2)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 0) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E7 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E8 : (om (x 1) (y 0)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E9 : (om (x 1) (y 1)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E10 : (om (x 0) (y 0)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E11 : (om (x 0) (y 1)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) E6
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) E2 + E4 + E6 + E7 + E8
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) E0 + E2 + E3 + E4 + E5 + E6 + E8
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) E8
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) E0 + E1 + E3 + E4 + E8
    ring_nf
    try reduce_mod_char
  have h_cr : (om (x 2) (y 2)) = 0 := by
    linear_combination (norm := skip) E2 + E3 + E4 + E8
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have h_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_ab_cp : (om (x 0) (x 1)) * (om (x 2) (y 0)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pabcq := om_pluecker (x 0) (x 1) (x 2) (y 1)
  simp only [h_ac, h_bq, h_aq, h_bc] at Pabcq
  have z_ab_cq : (om (x 0) (x 1)) * (om (x 2) (y 1)) = 0 := by
    linear_combination (norm := skip) Pabcq
    ring_nf
    try reduce_mod_char
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_ab_pq : (om (x 0) (x 1)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pabpq
    ring_nf
    try reduce_mod_char
  have Pacpr := om_pluecker (x 0) (x 2) (y 0) (y 2)
  simp only [h_ac, h_pr, h_ap, h_cr] at Pacpr
  have z_ar_cp : (om (x 0) (y 2)) * (om (x 2) (y 0)) = 0 := by
    linear_combination (norm := skip) Pacpr
    ring_nf
    try reduce_mod_char
  have Pacqr := om_pluecker (x 0) (x 2) (y 1) (y 2)
  simp only [h_ac, h_qr, h_aq, h_cr] at Pacqr
  have z_ar_cq : (om (x 0) (y 2)) * (om (x 2) (y 1)) = 0 := by
    linear_combination (norm := skip) Pacqr
    ring_nf
    try reduce_mod_char
  have Papqr := om_pluecker (x 0) (y 0) (y 1) (y 2)
  simp only [h_ap, h_qr, h_aq, h_pr] at Papqr
  have z_ar_pq : (om (x 0) (y 2)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Papqr
    ring_nf
    try reduce_mod_char
  have Pbcpr := om_pluecker (x 1) (x 2) (y 0) (y 2)
  simp only [h_bc, h_pr, h_bp, h_cr] at Pbcpr
  have z_br_cp : (om (x 1) (y 2)) * (om (x 2) (y 0)) = 0 := by
    linear_combination (norm := skip) Pbcpr
    ring_nf
    try reduce_mod_char
  have Pbcqr := om_pluecker (x 1) (x 2) (y 1) (y 2)
  simp only [h_bc, h_qr, h_bq, h_cr] at Pbcqr
  have z_br_cq : (om (x 1) (y 2)) * (om (x 2) (y 1)) = 0 := by
    linear_combination (norm := skip) Pbcqr
    ring_nf
    try reduce_mod_char
  have Pbpqr := om_pluecker (x 1) (y 0) (y 1) (y 2)
  simp only [h_bp, h_qr, h_bq, h_pr] at Pbpqr
  have z_br_pq : (om (x 1) (y 2)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pbpqr
    ring_nf
    try reduce_mod_char
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) h_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩

/-- Pattern BBA of row 1 and AAG of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_BBA_AAG (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 0) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 0) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 0) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 0) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 0)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E2 : (om (x 1) (x 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E5 : (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E6 : (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 0) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E7 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 2) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E8 : (om (x 0) (x 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E9 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E10 : (om (x 1) (y 0)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E11 : (om (x 1) (y 1)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E12 : (om (x 0) (y 0)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E13 : (om (x 0) (y 1)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) E8
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) E2 + E4 + E8 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) E0 + E2 + E3 + E4 + E5 + E6 + E7 + E8 + E10
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) E10
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) E0 + E1 + E3 + E4 + E5 + E6 + E10
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E5 + E6
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have h_cr : (om (x 2) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2 + E3 + E4 + E5 + E6 + E10
    ring_nf
    try reduce_mod_char
  have h_pq : (om (y 0) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E6
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E5 + E6
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_cp, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_ab_qr : (om (x 0) (x 1)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pacpr := om_pluecker (x 0) (x 2) (y 0) (y 2)
  simp only [h_ac, h_pr, h_ap, h_cr, h_cp] at Pacpr
  have z_ar_qr : (om (x 0) (y 2)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pacpr
    ring_nf
    try reduce_mod_char
  have Pbcpr := om_pluecker (x 1) (x 2) (y 0) (y 2)
  simp only [h_bc, h_pr, h_bp, h_cr, h_cp] at Pbcpr
  have z_br_qr : (om (x 1) (y 2)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pbcpr
    ring_nf
    try reduce_mod_char
  have Pcpqr := om_pluecker (x 2) (y 0) (y 1) (y 2)
  simp only [h_cp, h_cq, h_pr, h_cr, h_pq] at Pcpqr
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have h2 : (om (y 1) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pcpqr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 0 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 0 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 0 2 + x 2 2; rw [hy22, hx02, hx22, zero_add])
          (by change y 2 3 = x 0 3 + x 2 3; rw [hy23, hx03, hx23, add_zero]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 0 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 0 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 0 2 + x 2 2; rw [hy22, hx02, hx22, zero_add])
          (by change y 2 3 = x 0 3 + x 2 3; rw [hy23, hx03, hx23, add_zero]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 1 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 1 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 1 2 + x 2 2; rw [hy22, hx12, hx22, zero_add])
          (by change y 2 3 = x 1 3 + x 2 3; rw [hy23, hx13, hx23, add_zero]))
      exact hxy 1 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 1 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 1 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 1 2 + x 2 2; rw [hy22, hx12, hx22, zero_add])
          (by change y 2 3 = x 1 3 + x 2 3; rw [hy23, hx13, hx23, add_zero]))
      exact hxy 1 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩

/-- Pattern BBA of row 1 and BBA of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_BBA_BBA (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 0) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 0) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 0) (hy02 : y 0 2 = 0) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 0) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 0) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (_hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (_hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (_hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (_hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have F0 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E0 : (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E1 : (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 0) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E2 : (om (x 0) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 0) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E3 : (om (x 0) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E4 : (om (x 0) (x 1)) + (om (x 1) (y 1)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E5 : (om (x 0) (x 1)) + (om (x 0) (y 1)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 0) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E6 : (om (x 0) (x 1)) + (om (x 1) (y 0)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 1) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E7 : (om (x 0) (x 1)) + (om (x 0) (y 0)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E4
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ab, h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabpq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩

/-- Pattern BBA of row 1 and BBG of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_BBA_BBG (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 0) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 0) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 0) (hy02 : y 0 2 = 0) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 0) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (_hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (_hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (_hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (_hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have F0 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E0 : (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E1 : (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 0) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E2 : (om (x 0) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 0) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E3 : (om (x 0) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E4 : (om (x 0) (x 1)) + (om (x 1) (y 1)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E5 : (om (x 0) (x 1)) + (om (x 0) (y 1)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 0) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E6 : (om (x 0) (x 1)) + (om (x 1) (y 0)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 1) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E7 : (om (x 0) (x 1)) + (om (x 0) (y 0)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E4
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ab, h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabpq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩

/-- Pattern BBA of row 1 and GGA of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_BBA_GGA (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 0) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 0) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 0) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 0) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E2 : (om (x 1) (x 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E5 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E6 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E7 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E8 : (om (x 0) (x 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E9 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E10 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 0) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E11 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E12 : (om (x 0) (x 1)) + (om (x 1) (y 1)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 0) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E13 : (om (x 1) (y 2)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E14 : (om (x 0) (x 1)) + (om (x 0) (y 1)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 1) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E15 : (om (x 0) (y 2)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F16 : flatY (x 0) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E16 : (om (x 0) (x 1)) + (om (x 1) (y 0)) = 0 := by
    have h := F16
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F17 : flatY (x 1) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E17 : (om (x 0) (x 1)) + (om (x 0) (y 0)) = 0 := by
    have h := F17
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E3 + E4 + E5 + E12 + E13
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) E8
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2 + E8 + E11 + E13
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2 + E3 + E4 + E8 + E10 + E13
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = 0 := by
    linear_combination (norm := skip) E0 + E2 + E7 + E8 + E13
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E6 + E13
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E3 + E4 + E5 + E13
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = 0 := by
    linear_combination (norm := skip) E13
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2 + E3 + E4 + E13
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2 + E13
    ring_nf
    try reduce_mod_char
  have h_cr : (om (x 2) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E4
    ring_nf
    try reduce_mod_char
  have Pcpqr := om_pluecker (x 2) (y 0) (y 1) (y 2)
  simp only [h_cp, h_cq, h_pr, h_cr] at Pcpqr
  have z_pq_qr : (om (y 0) (y 1)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pcpqr
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_cp, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have h2 : (om (y 1) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcp - z_pq_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ab, h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabpq - z_pq_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 0 0 + x 2 0; rw [lnk.1, hB.1, lc.1, zero_add])
          (by change y 1 1 = x 0 1 + x 2 1; rw [lnk.2, hB.2, lc.2, zero_add])
          (by change y 1 2 = x 0 2 + x 2 2; rw [hy12, hx02, hx22, zero_add])
          (by change y 1 3 = x 0 3 + x 2 3; rw [hy13, hx03, hx23, add_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 0 0 + x 2 0; rw [lnk.1, hB.1, lc.1, zero_add])
          (by change y 0 1 = x 0 1 + x 2 1; rw [lnk.2, hB.2, lc.2, zero_add])
          (by change y 0 2 = x 0 2 + x 2 2; rw [hy02, hx02, hx22, zero_add])
          (by change y 0 3 = x 0 3 + x 2 3; rw [hy03, hx03, hx23, add_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 0 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 0 2 = x 0 2 + x 2 2; rw [hy02, hx02, hx22, zero_add])
          (by change y 0 3 = x 0 3 + x 2 3; rw [hy03, hx03, hx23, add_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 1 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 1 2 = x 0 2 + x 2 2; rw [hy12, hx02, hx22, zero_add])
          (by change y 1 3 = x 0 3 + x 2 3; rw [hy13, hx03, hx23, add_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩

/-- Pattern BBA of row 1 and GGB of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_BBA_GGB (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 0) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 0) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 0) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 0) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E2 : (om (x 1) (x 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (x 1) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E5 : (om (x 0) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 0) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E6 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E7 : (om (x 0) (x 2)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 0) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E8 : (om (x 0) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E9 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E10 : (om (x 0) (x 1)) + (om (x 1) (y 2)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 1) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E11 : (om (x 0) (x 1)) + (om (x 0) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E12 : (om (x 0) (x 1)) + (om (x 1) (y 0)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E13 : (om (x 0) (x 1)) + (om (x 1) (y 1)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E14 : (om (x 0) (x 1)) + (om (x 0) (y 0)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E15 : (om (x 0) (x 1)) + (om (x 0) (y 1)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E10
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) E7
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2 + E4 + E7 + E9 + E10 + E12
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2 + E3 + E4 + E6 + E7 + E10 + E12
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E5
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E10 + E12
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E3 + E4 + E10 + E12
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have h_cr : (om (x 2) (y 2)) = 0 := by
    linear_combination (norm := skip) E2 + E3 + E4 + E10 + E12
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_cp_qr : (om (x 2) (y 0)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pabcq := om_pluecker (x 0) (x 1) (x 2) (y 1)
  simp only [h_ab, h_ac, h_bq, h_aq, h_bc] at Pabcq
  have z_cq_qr : (om (x 2) (y 1)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcq
    ring_nf
    try reduce_mod_char
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ab, h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_pq_qr : (om (y 0) (y 1)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabpq
    ring_nf
    try reduce_mod_char
  have Pabpr := om_pluecker (x 0) (x 1) (y 0) (y 2)
  simp only [h_ab, h_pr, h_ap, h_br, h_ar, h_bp] at Pabpr
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have h2 : (om (y 1) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabpr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_qr
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_qr
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_qr
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_qr
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 1 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 0 1 = x 1 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 0 2 = x 1 2 + x 2 2; rw [hy02, hx12, hx22, zero_add])
          (by change y 0 3 = x 1 3 + x 2 3; rw [hy03, hx13, hx23, add_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 1 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 1 1 = x 1 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 1 2 = x 1 2 + x 2 2; rw [hy12, hx12, hx22, zero_add])
          (by change y 1 3 = x 1 3 + x 2 3; rw [hy13, hx13, hx23, add_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 0 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 0 2 = x 0 2 + x 2 2; rw [hy02, hx02, hx22, zero_add])
          (by change y 0 3 = x 0 3 + x 2 3; rw [hy03, hx03, hx23, add_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 1 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 1 2 = x 0 2 + x 2 2; rw [hy12, hx02, hx22, zero_add])
          (by change y 1 3 = x 0 3 + x 2 3; rw [hy13, hx03, hx23, add_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩

/-- Pattern BBG of row 1 and ABG of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_BBG_ABG (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 0) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 0) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 0) (hy12 : y 1 2 = 0) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hys : y 0 + y 1 + y 2 ≠ 0)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nys : ¬ (y 0 0 + y 1 0 + y 2 0 = 0 ∧ y 0 1 + y 1 1 + y 2 1 = 0) :=
    not_psum_of_ne _ _ _ hys (by rw [hy02, hy12, hy22]; decide)
      (by rw [hy03, hy13, hy23]; decide)
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (x 1) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E2 : (om (x 1) (x 2)) + (om (x 1) (y 1)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E3 : (om (y 0) (y 1)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E4 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E5 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 0) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E6 : (om (x 0) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E7 : (om (x 0) (x 2)) + (om (x 0) (y 1)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 0) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E8 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E9 : (om (x 0) (x 1)) + (om (x 1) (y 1)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E10 : (om (x 0) (x 1)) + (om (x 0) (y 1)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 0) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E11 : (om (x 1) (y 0)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E12 : (om (x 0) (x 1)) + (om (x 1) (y 2)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 1) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E13 : (om (x 0) (y 0)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 1) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E14 : (om (x 0) (x 1)) + (om (x 0) (y 2)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E9
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E6 + E7
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) E1 + E2 + E4 + E6 + E7 + E8 + E11
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E6
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2 + E3 + E4 + E5 + E6 + E7 + E11
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) E11
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E4 + E11
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2 + E3 + E4 + E11
    ring_nf
    try reduce_mod_char
  have h_pq : (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_cp_qr : (om (x 2) (y 0)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pabcq := om_pluecker (x 0) (x 1) (x 2) (y 1)
  simp only [h_ab, h_cq, h_ac, h_bq, h_aq, h_bc] at Pabcq
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have h2 : (om (y 1) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ab : (om (x 0) (x 1)) = 0 := by
    linear_combination (norm := skip) h_ab + z_qr
    ring_nf
    try reduce_mod_char
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_qr
    ring_nf
    try reduce_mod_char
  have t_ar : (om (x 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_ar + z_qr
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_qr
    ring_nf
    try reduce_mod_char
  have t_br : (om (x 1) (y 2)) = 0 := by
    linear_combination (norm := skip) h_br + z_qr
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_qr
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_qr
    ring_nf
    try reduce_mod_char
  rcases pz_or_pz_of_om (x 0) (x 1) t_ab nxd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (y 0) (y 1) (y 2) (x 1) hBn (om_swap_zero t_bp)
      (om_swap_zero t_bq) (om_swap_zero t_br) nys hyz01 hyz02 hyz12
    have lc : PEq (x 2) (x 1) :=
      peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
    have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_add (vec_eq4 _ _
        (by change y 0 0 = x 0 0 + x 2 0; rw [l0.1, hB.1, lc.1, zero_add])
        (by change y 0 1 = x 0 1 + x 2 1; rw [l0.2, hB.2, lc.2, zero_add])
        (by change y 0 2 = x 0 2 + x 2 2; rw [hy02, hx02, hx22, zero_add])
        (by change y 0 3 = x 0 3 + x 2 3; rw [hy03, hx03, hx23, CharTwo.add_self_eq_zero]))
    have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [l2.1, lc.1])
        (by rw [l2.2, lc.2])
        (by rw [hy22, hx22])
        (by rw [hy23, hx23]))
    exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (y 0) (y 1) (y 2) (x 0) hBn (om_swap_zero t_ap)
      (om_swap_zero t_aq) (om_swap_zero t_ar) nys hyz01 hyz02 hyz12
    have lc : PEq (x 2) (x 0) :=
      peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
    have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_left (vec_eq4 _ _
        (by rw [l1.1])
        (by rw [l1.2])
        (by rw [hy12, hx02])
        (by rw [hy13, hx03]))
    have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [l2.1, lc.1])
        (by rw [l2.2, lc.2])
        (by rw [hy22, hx22])
        (by rw [hy23, hx23]))
    exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩

/-- Pattern BBG of row 1 and AAB of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_BBG_AAB (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 0) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 0) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 0) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 0)
    (hy22 : y 2 2 = 0) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (y 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E2 : (om (x 1) (x 2)) + (om (x 1) (y 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (y 0) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 0) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E5 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E6 : (om (x 0) (x 2)) + (om (x 0) (y 2)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 0) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E7 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 0) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E8 : (om (x 0) (x 1)) + (om (x 1) (y 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 1) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E9 : (om (x 0) (x 1)) + (om (x 0) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E10 : (om (x 1) (y 0)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E11 : (om (x 1) (y 1)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E12 : (om (x 0) (y 0)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E13 : (om (x 0) (y 1)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E2 + E3 + E4 + E8 + E10
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E2 + E3 + E4 + E6 + E8 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) E2 + E4 + E6 + E7 + E8 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) E0 + E2 + E3 + E4 + E5 + E6 + E8 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E2 + E3 + E4 + E8 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E3 + E4 + E10
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) E10
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) E0 + E1 + E3 + E4 + E10
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E2 + E3 + E4 + E10
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have h_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_cp_cr : (om (x 2) (y 0)) * (om (x 2) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pabcq := om_pluecker (x 0) (x 1) (x 2) (y 1)
  simp only [h_ab, h_ac, h_bq, h_aq, h_bc] at Pabcq
  have z_cq_cr : (om (x 2) (y 1)) * (om (x 2) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcq
    ring_nf
    try reduce_mod_char
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_ac, h_br, h_ar, h_bc] at Pabcr
  have z_cr : (om (x 2) (y 2)) = 0 := by
    have h2 : (om (x 2) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_cr
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_cr
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) h_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 1 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 0 1 = x 1 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 0 2 = x 1 2 + x 2 2; rw [hy02, hx12, hx22, zero_add])
          (by change y 0 3 = x 1 3 + x 2 3; rw [hy03, hx13, hx23, CharTwo.add_self_eq_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 1 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 1 1 = x 1 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 1 2 = x 1 2 + x 2 2; rw [hy12, hx12, hx22, zero_add])
          (by change y 1 3 = x 1 3 + x 2 3; rw [hy13, hx13, hx23, CharTwo.add_self_eq_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 0 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 0 2 = x 0 2 + x 2 2; rw [hy02, hx02, hx22, zero_add])
          (by change y 0 3 = x 0 3 + x 2 3; rw [hy03, hx03, hx23, CharTwo.add_self_eq_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 1 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 1 2 = x 0 2 + x 2 2; rw [hy12, hx02, hx22, zero_add])
          (by change y 1 3 = x 0 3 + x 2 3; rw [hy13, hx03, hx23, CharTwo.add_self_eq_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩

/-- Pattern BBG of row 1 and AAG of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_BBG_AAG (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 0) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 0) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 0) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 0)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E2 : (om (x 1) (y 1)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E3 : (om (x 1) (x 2)) + (om (x 1) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E4 : (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E5 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E6 : (om (x 1) (y 0)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E7 : (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E8 : (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E9 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E10 : (om (x 0) (y 1)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 2) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E11 : (om (x 0) (x 2)) + (om (x 0) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E12 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 2) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E13 : (om (x 0) (y 0)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 0) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E14 : (om (x 0) (x 1)) + (om (x 1) (y 2)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 1) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E15 : (om (x 0) (x 1)) + (om (x 0) (y 2)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (x 2) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2 + E3 + E14
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (x 2) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E9 + E10
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) E1 + E2 + E5 + E6 + E9 + E10 + E12
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) E10
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (x 2) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E9 + E10 + E11
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (x 2) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) E6
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (x 2) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2 + E3
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2 + E4 + E5 + E6
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have h_pq : (om (y 0) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2 + E4 + E5 + E6 + E7
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2 + E5 + E6
    ring_nf
    try reduce_mod_char
  have Pcpqr := om_pluecker (x 2) (y 0) (y 1) (y 2)
  simp only [h_cp, h_cq, h_pr, h_pq] at Pcpqr
  have z_cr_qr : (om (x 2) (y 2)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pcpqr
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_cp, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have h2 : (om (y 1) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcp - z_cr_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_ac, h_br, h_ar, h_bc] at Pabcr
  have z_cr : (om (x 2) (y 2)) = 0 := by
    have h2 : (om (x 2) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcr - z_cr_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_cr + z_qr
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_cr + z_qr
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 0 0 + x 2 0; rw [lnk.1, hB.1, lc.1, zero_add])
          (by change y 1 1 = x 0 1 + x 2 1; rw [lnk.2, hB.2, lc.2, zero_add])
          (by change y 1 2 = x 0 2 + x 2 2; rw [hy12, hx02, hx22, zero_add])
          (by change y 1 3 = x 0 3 + x 2 3; rw [hy13, hx03, hx23, CharTwo.add_self_eq_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 0 0 + x 2 0; rw [lnk.1, hB.1, lc.1, zero_add])
          (by change y 0 1 = x 0 1 + x 2 1; rw [lnk.2, hB.2, lc.2, zero_add])
          (by change y 0 2 = x 0 2 + x 2 2; rw [hy02, hx02, hx22, zero_add])
          (by change y 0 3 = x 0 3 + x 2 3; rw [hy03, hx03, hx23, CharTwo.add_self_eq_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 0 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 0 2 = x 0 2 + x 2 2; rw [hy02, hx02, hx22, zero_add])
          (by change y 0 3 = x 0 3 + x 2 3; rw [hy03, hx03, hx23, CharTwo.add_self_eq_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 1 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 1 2 = x 0 2 + x 2 2; rw [hy12, hx02, hx22, zero_add])
          (by change y 1 3 = x 0 3 + x 2 3; rw [hy13, hx03, hx23, CharTwo.add_self_eq_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩

/-- Pattern BBG of row 1 and BBA of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_BBG_BBA (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 0) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 0) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 0) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 0) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 0) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (_hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (_hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (_hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (_hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have F0 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E0 : (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E1 : (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 0) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E2 : (om (x 0) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 0) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E3 : (om (x 0) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E4 : (om (x 0) (x 1)) + (om (x 1) (y 1)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E5 : (om (x 0) (x 1)) + (om (x 0) (y 1)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 0) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E6 : (om (x 0) (x 1)) + (om (x 1) (y 0)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 1) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E7 : (om (x 0) (x 1)) + (om (x 0) (y 0)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E4
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ab, h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabpq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩

/-- Pattern BBG of row 1 and BBG of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_BBG_BBG (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 0) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 0) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 0) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 0) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (_hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (_hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (_hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (_hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have F0 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E0 : (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E1 : (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 0) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E2 : (om (x 0) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 0) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E3 : (om (x 0) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E4 : (om (x 0) (x 1)) + (om (x 1) (y 1)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E5 : (om (x 0) (x 1)) + (om (x 0) (y 1)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 0) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E6 : (om (x 0) (x 1)) + (om (x 1) (y 0)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 1) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E7 : (om (x 0) (x 1)) + (om (x 0) (y 0)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E4
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ab, h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabpq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩

/-- Pattern BBG of row 1 and GGA of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_BBG_GGA (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 0) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 0) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 0) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E2 : (om (x 1) (x 2)) + (om (x 1) (y 1)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E3 : (om (x 1) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E4 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E5 : (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E6 : (om (x 1) (x 2)) + (om (x 1) (y 0)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E7 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E8 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E9 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E10 : (om (x 0) (x 2)) + (om (x 0) (y 1)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 2) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E11 : (om (x 0) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E12 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 2) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E13 : (om (x 0) (x 2)) + (om (x 0) (y 0)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 0) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E14 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 0) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E15 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F16 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E16 : (om (x 0) (x 1)) + (om (x 1) (y 0)) = 0 := by
    have h := F16
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F17 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E17 : (om (x 0) (x 1)) + (om (x 1) (y 1)) = 0 := by
    have h := F17
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F18 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E18 : (om (x 0) (x 1)) + (om (x 0) (y 0)) = 0 := by
    have h := F18
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F19 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E19 : (om (x 0) (x 1)) + (om (x 0) (y 1)) = 0 := by
    have h := F19
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2 + E3 + E4 + E5 + E6 + E7 + E16
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E1 + E2 + E4 + E5 + E7 + E9 + E11
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E1 + E2 + E4 + E5 + E7 + E9 + E11 + E13
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E1 + E2 + E4 + E5 + E7 + E9 + E10 + E11
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = 0 := by
    linear_combination (norm := skip) E11
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2 + E3 + E4 + E5 + E7
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2 + E3 + E4 + E5 + E6 + E7
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E3 + E4 + E5 + E7
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = 0 := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E2 + E7
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E1 + E2 + E4 + E5 + E7
    ring_nf
    try reduce_mod_char
  have h_cr : (om (x 2) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E5
    ring_nf
    try reduce_mod_char
  have Pcpqr := om_pluecker (x 2) (y 0) (y 1) (y 2)
  simp only [h_cp, h_cq, h_pr, h_cr] at Pcpqr
  have z_pq_qr : (om (y 0) (y 1)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pcpqr
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_cp, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcp - z_pq_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_cr, h_ac, h_br, h_ar, h_bc] at Pabcr
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have h2 : (om (y 1) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcr - z_pq_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_pq + z_qr
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 0 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 0 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 0 2 + x 2 2; rw [hy22, hx02, hx22, zero_add])
          (by change y 2 3 = x 0 3 + x 2 3; rw [hy23, hx03, hx23, CharTwo.add_self_eq_zero]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 0 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 0 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 0 2 + x 2 2; rw [hy22, hx02, hx22, zero_add])
          (by change y 2 3 = x 0 3 + x 2 3; rw [hy23, hx03, hx23, CharTwo.add_self_eq_zero]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 1 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 1 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 1 2 + x 2 2; rw [hy22, hx12, hx22, zero_add])
          (by change y 2 3 = x 1 3 + x 2 3; rw [hy23, hx13, hx23, CharTwo.add_self_eq_zero]))
      exact hxy 1 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 1 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 1 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 1 2 + x 2 2; rw [hy22, hx12, hx22, zero_add])
          (by change y 2 3 = x 1 3 + x 2 3; rw [hy23, hx13, hx23, CharTwo.add_self_eq_zero]))
      exact hxy 1 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩

/-- Pattern BBG of row 1 and GGB of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_BBG_GGB (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 0) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 0) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 0) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E2 : (om (x 1) (x 2)) + (om (x 1) (y 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (x 1) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E5 : (om (x 0) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 0) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E6 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E7 : (om (x 0) (x 2)) + (om (x 0) (y 2)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 0) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E8 : (om (x 0) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E9 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E10 : (om (x 0) (x 1)) + (om (x 1) (y 0)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E11 : (om (x 0) (x 1)) + (om (x 1) (y 1)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E12 : (om (x 0) (x 1)) + (om (x 0) (y 0)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E13 : (om (x 0) (x 1)) + (om (x 0) (y 1)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E2 + E3 + E4 + E10
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E5 + E7
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E5 + E7 + E9
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E5 + E6 + E7
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E5
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E2 + E3 + E4
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E0 + E1 + E2
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_cp_cr : (om (x 2) (y 0)) * (om (x 2) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pabcq := om_pluecker (x 0) (x 1) (x 2) (y 1)
  simp only [h_ab, h_ac, h_bq, h_aq, h_bc] at Pabcq
  have z_cq_cr : (om (x 2) (y 1)) * (om (x 2) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcq
    ring_nf
    try reduce_mod_char
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_ac, h_br, h_ar, h_bc] at Pabcr
  have z_cr : (om (x 2) (y 2)) = 0 := by
    have h2 : (om (x 2) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have Pacpq := om_pluecker (x 0) (x 2) (y 0) (y 1)
  simp only [h_ac, h_ap, h_aq] at Pacpq
  have z_pq_qr : (om (y 0) (y 1)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pacpq - z_cp_cr - z_cq_cr
    ring_nf
    try reduce_mod_char
  have t_ab : (om (x 0) (x 1)) = 0 := by
    linear_combination (norm := skip) h_ab + z_cr
    ring_nf
    try reduce_mod_char
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have e1 : (om (x 0) (x 2)) = (om (y 1) (y 2)) := by
      linear_combination (norm := skip) h_ac
      ring_nf
      try reduce_mod_char
    have e2 : (om (x 1) (x 2)) = (om (y 1) (y 2)) := by
      linear_combination (norm := skip) h_bc
      ring_nf
      try reduce_mod_char
    rcases pz_or_pz_of_om (x 0) (x 1) t_ab nxd with ⟨h, -⟩ | ⟨h, -⟩
    · rw [← e1]
      exact om_pz_left h _
    · rw [← e2]
      exact om_pz_left h _
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_cr
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_cr
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_cr
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_cr
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_qr
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_qr
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩

/-- Pattern GGA of row 1 and ABG of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_GGA_ABG (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 0) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 0) (hy12 : y 1 2 = 0) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hys : y 0 + y 1 + y 2 ≠ 0)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nys : ¬ (y 0 0 + y 1 0 + y 2 0 = 0 ∧ y 0 1 + y 1 1 + y 2 1 = 0) :=
    not_psum_of_ne _ _ _ hys (by rw [hy02, hy12, hy22]; decide)
      (by rw [hy03, hy13, hy23]; decide)
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (x 1) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E2 : (om (x 1) (x 2)) + (om (x 2) (y 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E3 : (om (x 2) (y 1)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E4 : (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E5 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E6 : (om (x 1) (x 2)) + (om (x 2) (y 0)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E7 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 0) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E8 : (om (x 0) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E9 : (om (x 0) (x 2)) + (om (x 2) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E10 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 2) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E11 : (om (x 0) (x 2)) + (om (x 2) (y 0)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E12 : (om (x 1) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 0) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E13 : (om (x 0) (x 1)) + (om (x 0) (y 0)) + (om (x 1) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 1) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E14 : (om (x 0) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 1) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E15 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F16 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E16 : (om (y 0) (y 1)) = 0 := by
    have h := F16
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F17 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E17 : (om (x 0) (x 1)) + (om (x 0) (y 0)) + (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F17
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F18 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E18 : (om (x 0) (x 1)) + (om (x 0) (y 1)) + (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F18
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 0) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E4 + E6 + E9 + E10 + E13
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E2 + E4 + E6 + E9
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E9 + E10
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E8
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (y 0) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2 + E3 + E4 + E6 + E7 + E9
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E4 + E6
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E2 + E5
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (y 0) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E4 + E6
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E4
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = 0 := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have h_cr : (om (x 2) (y 2)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E2 + E4 + E6
    ring_nf
    try reduce_mod_char
  have h_pq : (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) E16
    ring_nf
    try reduce_mod_char
  have Pacpq := om_pluecker (x 0) (x 2) (y 0) (y 1)
  simp only [h_ac, h_pq, h_ap, h_cq, h_aq, h_cp] at Pacpq
  have z_pr_qr : (om (y 0) (y 2)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pacpq
    ring_nf
    try reduce_mod_char
  have Pacpr := om_pluecker (x 0) (x 2) (y 0) (y 2)
  simp only [h_ac, h_ap, h_cr, h_ar, h_cp] at Pacpr
  have z_pr : (om (y 0) (y 2)) = 0 := by
    have h2 : (om (y 0) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pacpr - z_pr_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have Pabqr := om_pluecker (x 0) (x 1) (y 1) (y 2)
  simp only [h_ab, h_aq, h_br, h_ar, h_bq] at Pabqr
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have h2 : (om (y 1) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabqr - z_pr_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ab : (om (x 0) (x 1)) = 0 := by
    linear_combination (norm := skip) h_ab + z_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pr
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_qr
    ring_nf
    try reduce_mod_char
  have t_ar : (om (x 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_ar + z_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pr
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_qr
    ring_nf
    try reduce_mod_char
  have t_br : (om (x 1) (y 2)) = 0 := by
    linear_combination (norm := skip) h_br + z_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_pr
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_pr
    ring_nf
    try reduce_mod_char
  rcases pz_or_pz_of_om (x 0) (x 1) t_ab nxd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (y 0) (y 1) (y 2) (x 1) hBn (om_swap_zero t_bp)
      (om_swap_zero t_bq) (om_swap_zero t_br) nys hyz01 hyz02 hyz12
    have lc : PEq (x 2) (x 1) :=
      peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
    have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [l0.1, lc.1])
        (by rw [l0.2, lc.2])
        (by rw [hy02, hx22])
        (by rw [hy03, hx23]))
    have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_add (vec_eq4 _ _
        (by change y 1 0 = x 0 0 + x 2 0; rw [l1.1, hB.1, lc.1, zero_add])
        (by change y 1 1 = x 0 1 + x 2 1; rw [l1.2, hB.2, lc.2, zero_add])
        (by change y 1 2 = x 0 2 + x 2 2; rw [hy12, hx02, hx22, CharTwo.add_self_eq_zero])
        (by change y 1 3 = x 0 3 + x 2 3; rw [hy13, hx03, hx23, add_zero]))
    exact hxy 0 2 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (y 0) (y 1) (y 2) (x 0) hBn (om_swap_zero t_ap)
      (om_swap_zero t_aq) (om_swap_zero t_ar) nys hyz01 hyz02 hyz12
    have lc : PEq (x 2) (x 0) :=
      peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
    have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [l0.1, lc.1])
        (by rw [l0.2, lc.2])
        (by rw [hy02, hx22])
        (by rw [hy03, hx23]))
    have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_left (vec_eq4 _ _
        (by rw [l2.1])
        (by rw [l2.2])
        (by rw [hy22, hx02])
        (by rw [hy23, hx03]))
    exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩

/-- Pattern GGA of row 1 and AAB of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_GGA_AAB (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 0) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 0) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 0)
    (hy22 : y 2 2 = 0) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (y 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E2 : (om (x 1) (x 2)) + (om (x 2) (y 1)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (y 0) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 2) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E5 : (om (x 1) (x 2)) + (om (x 2) (y 0)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E6 : (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E7 : (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 0) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E8 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 2) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E9 : (om (x 0) (x 2)) + (om (x 2) (y 1)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E10 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 2) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E11 : (om (x 0) (x 2)) + (om (x 2) (y 0)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E12 : (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E13 : (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E14 : (om (x 0) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E15 : (om (x 0) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E2 + E5 + E6 + E9
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E2 + E4 + E9 + E10 + E12
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E2 + E3 + E4 + E8 + E9 + E12
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E5 + E6
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E12
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E1 + E3 + E4 + E12
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E6
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E2 + E5 + E6
    ring_nf
    try reduce_mod_char
  have h_cr : (om (x 2) (y 2)) = 0 := by
    linear_combination (norm := skip) E3 + E4 + E5 + E6 + E12
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have h_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_cp, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_ab_pq : (om (x 0) (x 1)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pacpq := om_pluecker (x 0) (x 2) (y 0) (y 1)
  simp only [h_ac, h_ap, h_cq, h_aq, h_cp] at Pacpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pacpq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_pq
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_pq
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) h_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 0 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 0 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 0 2 + x 2 2; rw [hy22, hx02, hx22, CharTwo.add_self_eq_zero])
          (by change y 2 3 = x 0 3 + x 2 3; rw [hy23, hx03, hx23, add_zero]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 0 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 0 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 0 2 + x 2 2; rw [hy22, hx02, hx22, CharTwo.add_self_eq_zero])
          (by change y 2 3 = x 0 3 + x 2 3; rw [hy23, hx03, hx23, add_zero]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 1 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 1 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 1 2 + x 2 2; rw [hy22, hx12, hx22, CharTwo.add_self_eq_zero])
          (by change y 2 3 = x 1 3 + x 2 3; rw [hy23, hx13, hx23, add_zero]))
      exact hxy 1 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 1 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 1 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 1 2 + x 2 2; rw [hy22, hx12, hx22, CharTwo.add_self_eq_zero])
          (by change y 2 3 = x 1 3 + x 2 3; rw [hy23, hx13, hx23, add_zero]))
      exact hxy 1 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩

/-- Pattern GGA of row 1 and AAG of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_GGA_AAG (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 0) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 0) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 0)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E2 : (om (x 1) (x 2)) + (om (x 2) (y 1)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 2) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E5 : (om (x 1) (x 2)) + (om (x 2) (y 0)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 0) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E6 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E7 : (om (x 0) (x 2)) + (om (x 2) (y 1)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 0) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E8 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 2) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E9 : (om (x 0) (x 2)) + (om (x 2) (y 0)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E10 : (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E11 : (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E12 : (om (x 0) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E13 : (om (x 0) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E7
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E2 + E4 + E7 + E8 + E10
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E3 + E4 + E5 + E6 + E7 + E10
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E10
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E1 + E2 + E3 + E4 + E5 + E10
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2 + E5
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have h_cr : (om (x 2) (y 2)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E3 + E4 + E5 + E10
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2 + E3 + E5
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_cp, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_ab_qr : (om (x 0) (x 1)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_ab_pq : (om (x 0) (x 1)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pabpq
    ring_nf
    try reduce_mod_char
  have Pacpq := om_pluecker (x 0) (x 2) (y 0) (y 1)
  simp only [h_ac, h_ap, h_cq, h_aq, h_cp] at Pacpq
  have z_pq_qr : (om (y 0) (y 1)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pacpq
    ring_nf
    try reduce_mod_char
  have Papqr := om_pluecker (x 0) (y 0) (y 1) (y 2)
  simp only [h_ap, h_aq, h_pr] at Papqr
  have z_ar_pq : (om (x 0) (y 2)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Papqr
    ring_nf
    try reduce_mod_char
  have Pbpqr := om_pluecker (x 1) (y 0) (y 1) (y 2)
  simp only [h_bp, h_bq, h_pr] at Pbpqr
  have z_br_pq : (om (x 1) (y 2)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pbpqr
    ring_nf
    try reduce_mod_char
  have Pcpqr := om_pluecker (x 2) (y 0) (y 1) (y 2)
  simp only [h_cp, h_cq, h_pr, h_cr] at Pcpqr
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pcpqr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_pq : (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) z_pq
    ring_nf
    try reduce_mod_char
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have e1 : (om (x 2) (y 0)) = (om (y 1) (y 2)) := by
      linear_combination (norm := skip) h_cp
      ring_nf
      try reduce_mod_char
    have e2 : (om (x 2) (y 1)) = (om (y 1) (y 2)) := by
      linear_combination (norm := skip) h_cq
      ring_nf
      try reduce_mod_char
    rcases pz_or_pz_of_om (y 0) (y 1) t_pq nyd with ⟨h, -⟩ | ⟨h, -⟩
    · rw [← e1]
      exact om_pz_right h _
    · rw [← e2]
      exact om_pz_right h _
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_qr
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_qr
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩

/-- Pattern GGA of row 1 and BBA of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_GGA_BBA (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 0) (hy02 : y 0 2 = 0) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 0) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 0) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E2 : (om (x 1) (x 2)) + (om (x 2) (y 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E5 : (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E6 : (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E7 : (om (x 2) (y 1)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 2) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E8 : (om (x 2) (y 0)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E9 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E10 : (om (x 0) (x 2)) + (om (x 2) (y 2)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 0) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E11 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E12 : (om (x 0) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 0) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E13 : (om (x 0) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E14 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E15 : (om (x 0) (x 1)) + (om (x 0) (y 1)) + (om (x 1) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F16 : flatY (x 0) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E16 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F16
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F17 : flatY (x 1) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E17 : (om (x 0) (x 1)) + (om (x 0) (y 0)) + (om (x 1) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F17
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (x 2) (y 2)) + (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E5 + E7 + E9 + E10 + E14
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E10
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E13
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E12
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E1 + E7 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E6
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E5
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E0 + E1 + E2 + E7
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = 0 := by
    linear_combination (norm := skip) E0 + E1 + E3 + E4 + E7
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = 0 := by
    linear_combination (norm := skip) E7
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) E4
    ring_nf
    try reduce_mod_char
  have h_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have Pacpq := om_pluecker (x 0) (x 2) (y 0) (y 1)
  simp only [h_ac, h_ap, h_cq, h_aq, h_cp] at Pacpq
  have z_cr_pq : (om (x 2) (y 2)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pacpq
    ring_nf
    try reduce_mod_char
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_ac, h_br, h_ar, h_bc] at Pabcr
  have z_cr : (om (x 2) (y 2)) = 0 := by
    have h2 : (om (x 2) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcr - z_cr_pq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ab, h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabpq - z_cr_pq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_cr
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_cr
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) h_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 0 0 + x 2 0; rw [lnk.1, hB.1, lc.1, zero_add])
          (by change y 1 1 = x 0 1 + x 2 1; rw [lnk.2, hB.2, lc.2, zero_add])
          (by change y 1 2 = x 0 2 + x 2 2; rw [hy12, hx02, hx22, CharTwo.add_self_eq_zero])
          (by change y 1 3 = x 0 3 + x 2 3; rw [hy13, hx03, hx23, add_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 0 0 + x 2 0; rw [lnk.1, hB.1, lc.1, zero_add])
          (by change y 0 1 = x 0 1 + x 2 1; rw [lnk.2, hB.2, lc.2, zero_add])
          (by change y 0 2 = x 0 2 + x 2 2; rw [hy02, hx02, hx22, CharTwo.add_self_eq_zero])
          (by change y 0 3 = x 0 3 + x 2 3; rw [hy03, hx03, hx23, add_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 0 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 0 2 = x 0 2 + x 2 2; rw [hy02, hx02, hx22, CharTwo.add_self_eq_zero])
          (by change y 0 3 = x 0 3 + x 2 3; rw [hy03, hx03, hx23, add_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 1 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 1 2 = x 0 2 + x 2 2; rw [hy12, hx02, hx22, CharTwo.add_self_eq_zero])
          (by change y 1 3 = x 0 3 + x 2 3; rw [hy13, hx03, hx23, add_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩

/-- Pattern GGA of row 1 and BBG of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_GGA_BBG (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 0) (hy02 : y 0 2 = 0) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 0) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (x 1) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E2 : (om (x 1) (x 2)) + (om (x 2) (y 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E3 : (om (x 2) (y 1)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E4 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E5 : (om (x 1) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E6 : (om (x 2) (y 0)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E7 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 0) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E8 : (om (x 0) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E9 : (om (x 0) (x 2)) + (om (x 2) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E10 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 0) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E11 : (om (x 0) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E12 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E13 : (om (x 0) (x 1)) + (om (x 0) (y 1)) + (om (x 1) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 0) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E14 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 1) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E15 : (om (x 0) (x 1)) + (om (x 0) (y 0)) + (om (x 1) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F16 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E16 : (om (x 0) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F16
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F17 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E17 : (om (x 0) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F17
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F18 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E18 : (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F18
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F19 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E19 : (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F19
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (x 2) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E3 + E7 + E9 + E12
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E9
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E4 + E6 + E11
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E8
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (x 2) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E3 + E7 + E9
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E4 + E5 + E6
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (x 2) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2 + E3
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = 0 := by
    linear_combination (norm := skip) E6
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = 0 := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have h_pq : (om (y 0) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E8 + E16
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E4 + E6
    ring_nf
    try reduce_mod_char
  have Pacpq := om_pluecker (x 0) (x 2) (y 0) (y 1)
  simp only [h_ac, h_pq, h_ap, h_cq, h_aq, h_cp] at Pacpq
  have z_cr_qr : (om (x 2) (y 2)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pacpq
    ring_nf
    try reduce_mod_char
  have Papqr := om_pluecker (x 0) (y 0) (y 1) (y 2)
  simp only [h_ap, h_aq, h_pr, h_ar, h_pq] at Papqr
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have h2 : (om (y 1) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Papqr - z_cr_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_ac, h_br, h_ar, h_bc] at Pabcr
  have z_cr : (om (x 2) (y 2)) = 0 := by
    have h2 : (om (x 2) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcr - z_cr_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_qr
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_qr
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_qr
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_qr
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_cr
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_cr
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 1 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 0 1 = x 1 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 0 2 = x 1 2 + x 2 2; rw [hy02, hx12, hx22, CharTwo.add_self_eq_zero])
          (by change y 0 3 = x 1 3 + x 2 3; rw [hy03, hx13, hx23, add_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 1 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 1 1 = x 1 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 1 2 = x 1 2 + x 2 2; rw [hy12, hx12, hx22, CharTwo.add_self_eq_zero])
          (by change y 1 3 = x 1 3 + x 2 3; rw [hy13, hx13, hx23, add_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 0 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 0 2 = x 0 2 + x 2 2; rw [hy02, hx02, hx22, CharTwo.add_self_eq_zero])
          (by change y 0 3 = x 0 3 + x 2 3; rw [hy03, hx03, hx23, add_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 1 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 1 2 = x 0 2 + x 2 2; rw [hy12, hx02, hx22, CharTwo.add_self_eq_zero])
          (by change y 1 3 = x 0 3 + x 2 3; rw [hy13, hx03, hx23, add_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩

/-- Pattern GGA of row 1 and GGA of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_GGA_GGA (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 0) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 0) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have F0 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E0 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E1 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E2 : (om (x 1) (x 2)) + (om (x 2) (y 1)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E3 : (om (x 1) (x 2)) + (om (x 2) (y 0)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 0) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E4 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 0) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E5 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E6 : (om (x 0) (x 2)) + (om (x 2) (y 1)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E7 : (om (x 0) (x 2)) + (om (x 2) (y 0)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E8 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E9 : (om (x 1) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E10 : (om (x 0) (x 1)) + (om (x 0) (y 1)) + (om (x 1) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 1) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E11 : (om (x 0) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E12 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 0) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E13 : (om (x 1) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 1) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E14 : (om (x 0) (x 1)) + (om (x 0) (y 0)) + (om (x 1) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 1) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E15 : (om (x 0) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E2 + E3 + E4 + E6 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (x 2) (y 1)) := by
    linear_combination (norm := skip) E6
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E5 + E6
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E2 + E3 + E4 + E6
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2 + E4 + E6 + E8 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (x 2) (y 1)) := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E1 + E2
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E3
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E9
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (x 2) (y 1)) := by
    linear_combination (norm := skip) E2 + E3
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E1 + E2 + E3 + E8 + E12
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_cp, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_cq_pq : (om (x 2) (y 1)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_ac, h_br, h_ar, h_bc] at Pabcr
  have z_cr_pq : (om (x 2) (y 2)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pabcr
    ring_nf
    try reduce_mod_char
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ab, h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabpq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ab : (om (x 0) (x 1)) = 0 := by
    linear_combination (norm := skip) h_ab + z_pq
    ring_nf
    try reduce_mod_char
  have z_cq : (om (x 2) (y 1)) = 0 := by
    have e1 : (om (x 0) (x 2)) = (om (x 2) (y 1)) := by
      linear_combination (norm := skip) h_ac
      ring_nf
      try reduce_mod_char
    have e2 : (om (x 1) (x 2)) = (om (x 2) (y 1)) := by
      linear_combination (norm := skip) h_bc
      ring_nf
      try reduce_mod_char
    rcases pz_or_pz_of_om (x 0) (x 1) t_ab nxd with ⟨h, -⟩ | ⟨h, -⟩
    · rw [← e1]
      exact om_pz_left h _
    · rw [← e2]
      exact om_pz_left h _
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have e1 : (om (x 0) (y 2)) = (om (y 1) (y 2)) := by
      linear_combination (norm := skip) h_ar
      ring_nf
      try reduce_mod_char
    have e2 : (om (x 1) (y 2)) = (om (y 1) (y 2)) := by
      linear_combination (norm := skip) h_br
      ring_nf
      try reduce_mod_char
    rcases pz_or_pz_of_om (x 0) (x 1) t_ab nxd with ⟨h, -⟩ | ⟨h, -⟩
    · rw [← e1]
      exact om_pz_left h _
    · rw [← e2]
      exact om_pz_left h _
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_cq
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_cq
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩

/-- Pattern GGA of row 1 and GGB of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_GGA_GGB (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 1)
    (hx23 : x 2 3 = 0) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 0) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E0 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E1 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E2 : (om (x 1) (x 2)) + (om (x 2) (y 1)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E3 : (om (x 1) (x 2)) + (om (x 2) (y 0)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 0) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E4 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 0) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E5 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E6 : (om (x 0) (x 2)) + (om (x 2) (y 1)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E7 : (om (x 0) (x 2)) + (om (x 2) (y 0)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E8 : (om (x 0) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E9 : (om (x 0) (x 1)) + (om (x 0) (y 1)) + (om (x 1) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E10 : (om (x 1) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 1) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E11 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E12 : (om (x 0) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 0) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E13 : (om (x 0) (x 1)) + (om (x 0) (y 0)) + (om (x 1) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 1) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E14 : (om (x 1) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 1) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E15 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F16 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E16 : (om (x 0) (x 1)) + (om (x 0) (y 1)) + (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F16
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F17 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E17 : (om (x 0) (x 1)) + (om (x 0) (y 0)) + (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F17
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E2 + E3 + E4 + E6 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (x 2) (y 1)) := by
    linear_combination (norm := skip) E6
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E5 + E6
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E2 + E3 + E4 + E6
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E8
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (x 2) (y 1)) := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E1 + E2
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E3
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E10
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (x 2) (y 1)) := by
    linear_combination (norm := skip) E2 + E3
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E8 + E12
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_cp, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_cq_pq : (om (x 2) (y 1)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_ac, h_br, h_ar, h_bc] at Pabcr
  have z_cr_pq : (om (x 2) (y 2)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pabcr
    ring_nf
    try reduce_mod_char
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ab, h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabpq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ab : (om (x 0) (x 1)) = 0 := by
    linear_combination (norm := skip) h_ab + z_pq
    ring_nf
    try reduce_mod_char
  have z_cq : (om (x 2) (y 1)) = 0 := by
    have e1 : (om (x 0) (x 2)) = (om (x 2) (y 1)) := by
      linear_combination (norm := skip) h_ac
      ring_nf
      try reduce_mod_char
    have e2 : (om (x 1) (x 2)) = (om (x 2) (y 1)) := by
      linear_combination (norm := skip) h_bc
      ring_nf
      try reduce_mod_char
    rcases pz_or_pz_of_om (x 0) (x 1) t_ab nxd with ⟨h, -⟩ | ⟨h, -⟩
    · rw [← e1]
      exact om_pz_left h _
    · rw [← e2]
      exact om_pz_left h _
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have e1 : (om (x 0) (y 2)) = (om (y 1) (y 2)) := by
      linear_combination (norm := skip) h_ar
      ring_nf
      try reduce_mod_char
    have e2 : (om (x 1) (y 2)) = (om (y 1) (y 2)) := by
      linear_combination (norm := skip) h_br
      ring_nf
      try reduce_mod_char
    rcases pz_or_pz_of_om (x 0) (x 1) t_ab nxd with ⟨h, -⟩ | ⟨h, -⟩
    · rw [← e1]
      exact om_pz_left h _
    · rw [← e2]
      exact om_pz_left h _
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_cq
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_cq
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩

/-- Pattern GGB of row 1 and ABG of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_GGB_ABG (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 0)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 0) (hy12 : y 1 2 = 0) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hys : y 0 + y 1 + y 2 ≠ 0)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nys : ¬ (y 0 0 + y 1 0 + y 2 0 = 0 ∧ y 0 1 + y 1 1 + y 2 1 = 0) :=
    not_psum_of_ne _ _ _ hys (by rw [hy02, hy12, hy22]; decide)
      (by rw [hy03, hy13, hy23]; decide)
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (x 2)) + (om (x 2) (y 1)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E1 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E2 : (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (x 2) (y 0)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (x 1) (x 2)) + (om (x 2) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 2) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E5 : (om (x 1) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E6 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E7 : (om (x 0) (x 2)) + (om (x 2) (y 1)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E8 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 2) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E9 : (om (x 0) (x 2)) + (om (x 2) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 2) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E10 : (om (x 0) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 2) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E11 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E12 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 0) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E13 : (om (x 0) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E14 : (om (x 0) (x 1)) + (om (x 0) (y 1)) + (om (x 1) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 1) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E15 : (om (x 1) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F16 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E16 : (om (y 0) (y 1)) = 0 := by
    have h := F16
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F17 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E17 : (om (x 0) (x 1)) + (om (x 0) (y 0)) + (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F17
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F18 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E18 : (om (x 0) (x 1)) + (om (x 0) (y 1)) + (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F18
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 0) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E2 + E3 + E4 + E7 + E11 + E12
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2 + E7
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E10
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E4 + E7 + E8
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (y 0) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2 + E3 + E7 + E11
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 2)) := by
    linear_combination (norm := skip) E5
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E1 + E4
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (y 0) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2 + E3 + E6
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = 0 := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_cr : (om (x 2) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2 + E4
    ring_nf
    try reduce_mod_char
  have h_pq : (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) E16
    ring_nf
    try reduce_mod_char
  have Pacpq := om_pluecker (x 0) (x 2) (y 0) (y 1)
  simp only [h_ac, h_pq, h_ap, h_cq, h_aq, h_cp] at Pacpq
  have z_pr_qr : (om (y 0) (y 2)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pacpq
    ring_nf
    try reduce_mod_char
  have Pacqr := om_pluecker (x 0) (x 2) (y 1) (y 2)
  simp only [h_ac, h_aq, h_cr, h_ar, h_cq] at Pacqr
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have h2 : (om (y 1) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pacqr - z_pr_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have Pabpr := om_pluecker (x 0) (x 1) (y 0) (y 2)
  simp only [h_ab, h_ap, h_br, h_ar, h_bp] at Pabpr
  have z_pr : (om (y 0) (y 2)) = 0 := by
    have h2 : (om (y 0) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabpr - z_pr_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ab : (om (x 0) (x 1)) = 0 := by
    linear_combination (norm := skip) h_ab + z_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pr
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_qr
    ring_nf
    try reduce_mod_char
  have t_ar : (om (x 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_ar + z_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pr
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_qr
    ring_nf
    try reduce_mod_char
  have t_br : (om (x 1) (y 2)) = 0 := by
    linear_combination (norm := skip) h_br + z_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_qr
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_qr
    ring_nf
    try reduce_mod_char
  rcases pz_or_pz_of_om (x 0) (x 1) t_ab nxd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (y 0) (y 1) (y 2) (x 1) hBn (om_swap_zero t_bp)
      (om_swap_zero t_bq) (om_swap_zero t_br) nys hyz01 hyz02 hyz12
    have lc : PEq (x 2) (x 1) :=
      peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
    have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_add (vec_eq4 _ _
        (by change y 0 0 = x 0 0 + x 2 0; rw [l0.1, hB.1, lc.1, zero_add])
        (by change y 0 1 = x 0 1 + x 2 1; rw [l0.2, hB.2, lc.2, zero_add])
        (by change y 0 2 = x 0 2 + x 2 2; rw [hy02, hx02, hx22, add_zero])
        (by change y 0 3 = x 0 3 + x 2 3; rw [hy03, hx03, hx23, CharTwo.add_self_eq_zero]))
    have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [l1.1, lc.1])
        (by rw [l1.2, lc.2])
        (by rw [hy12, hx22])
        (by rw [hy13, hx23]))
    exact hxy 0 2 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
  · obtain ⟨l0, l1, l2⟩ := abg_line (y 0) (y 1) (y 2) (x 0) hBn (om_swap_zero t_ap)
      (om_swap_zero t_aq) (om_swap_zero t_ar) nys hyz01 hyz02 hyz12
    have lc : PEq (x 2) (x 0) :=
      peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
    have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_right (vec_eq4 _ _
        (by rw [l1.1, lc.1])
        (by rw [l1.2, lc.2])
        (by rw [hy12, hx22])
        (by rw [hy13, hx23]))
    have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
      mem_of_eq_left (vec_eq4 _ _
        (by rw [l2.1])
        (by rw [l2.2])
        (by rw [hy22, hx02])
        (by rw [hy23, hx03]))
    exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩

/-- Pattern GGB of row 1 and AAB of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_GGB_AAB (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 0)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 0) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 0)
    (hy22 : y 2 2 = 0) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have F0 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E0 : (om (x 1) (x 2)) + (om (x 2) (y 2)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E1 : (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E2 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (y 0) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 2) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E4 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E5 : (om (x 2) (y 0)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E6 : (om (x 2) (y 1)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E7 : (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 2) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E8 : (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E9 : (om (x 0) (x 2)) + (om (x 2) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 2) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E10 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 2) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E11 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 2) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E12 : (om (x 0) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 2) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E13 : (om (x 0) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 0) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E14 : (om (x 0) (x 1)) + (om (x 0) (y 1)) + (om (x 1) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 1) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E15 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F16 : flatY (x 0) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E16 : (om (x 0) (x 1)) + (om (x 0) (y 0)) + (om (x 1) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F16
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F17 : flatY (x 1) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E17 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F17
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (x 2) (y 2)) + (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E1 + E3 + E4 + E5 + E13 + E14
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E9
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E12
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E13
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E2 + E3 + E4 + E5 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E7
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E8
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E4 + E5
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = 0 := by
    linear_combination (norm := skip) E5
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = 0 := by
    linear_combination (norm := skip) E1 + E2 + E3 + E4 + E5
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) E3
    ring_nf
    try reduce_mod_char
  have h_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have Pacpq := om_pluecker (x 0) (x 2) (y 0) (y 1)
  simp only [h_ac, h_ap, h_cq, h_aq, h_cp] at Pacpq
  have z_cr_pq : (om (x 2) (y 2)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pacpq
    ring_nf
    try reduce_mod_char
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_ac, h_br, h_ar, h_bc] at Pabcr
  have z_cr : (om (x 2) (y 2)) = 0 := by
    have h2 : (om (x 2) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcr - z_cr_pq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ab, h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabpq - z_cr_pq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_cr
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_cr
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) h_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 0 0 + x 2 0; rw [lnk.1, hB.1, lc.1, zero_add])
          (by change y 1 1 = x 0 1 + x 2 1; rw [lnk.2, hB.2, lc.2, zero_add])
          (by change y 1 2 = x 0 2 + x 2 2; rw [hy12, hx02, hx22, add_zero])
          (by change y 1 3 = x 0 3 + x 2 3; rw [hy13, hx03, hx23, CharTwo.add_self_eq_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 0 0 + x 2 0; rw [lnk.1, hB.1, lc.1, zero_add])
          (by change y 0 1 = x 0 1 + x 2 1; rw [lnk.2, hB.2, lc.2, zero_add])
          (by change y 0 2 = x 0 2 + x 2 2; rw [hy02, hx02, hx22, add_zero])
          (by change y 0 3 = x 0 3 + x 2 3; rw [hy03, hx03, hx23, CharTwo.add_self_eq_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 0 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 0 2 = x 0 2 + x 2 2; rw [hy02, hx02, hx22, add_zero])
          (by change y 0 3 = x 0 3 + x 2 3; rw [hy03, hx03, hx23, CharTwo.add_self_eq_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 1 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 1 2 = x 0 2 + x 2 2; rw [hy12, hx02, hx22, add_zero])
          (by change y 1 3 = x 0 3 + x 2 3; rw [hy13, hx03, hx23, CharTwo.add_self_eq_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lr0, lc.1])
          (by rw [lr1, lc.2])
          (by rw [hy22, hx22])
          (by rw [hy23, hx23]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩

/-- Pattern GGB of row 1 and AAG of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_GGB_AAG (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 0)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 0) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 0)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 2) (y 1)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E1 : (om (x 1) (x 2)) + (om (x 2) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E2 : (om (x 1) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E3 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E4 : (om (x 2) (y 0)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 2) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E5 : (om (x 1) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E6 : (om (x 1) (x 2)) + (om (x 1) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 0) (y 2) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E7 : (om (x 0) (x 2)) + (om (x 2) (y 2)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx03, hy23, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E8 : (om (x 0) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 2) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m10
  have E9 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 2) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E10 : (om (x 0) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 2) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m11
  have E11 : (om (x 0) (x 2)) + (om (x 0) (y 2)) + (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx23, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E12 : (om (x 0) (x 1)) + (om (x 0) (y 1)) + (om (x 1) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 1) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E13 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 0) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E14 : (om (x 0) (x 1)) + (om (x 0) (y 0)) + (om (x 1) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 1) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E15 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F16 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E16 : (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F16
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F17 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E17 : (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F17
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F18 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E18 : (om (x 0) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F18
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F19 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E19 : (om (x 0) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F19
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (x 2) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E1 + E3 + E8 + E12
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E7
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E4 + E6 + E10
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E8
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (x 2) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E7 + E9
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (x 2) (y 2)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E4 + E5 + E6
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (x 2) (y 2)) + (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E1 + E3
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = 0 := by
    linear_combination (norm := skip) E4
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = 0 := by
    linear_combination (norm := skip) E0
    ring_nf
    try reduce_mod_char
  have h_pq : (om (y 0) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E4 + E5 + E6 + E16
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E4 + E6
    ring_nf
    try reduce_mod_char
  have Pacpq := om_pluecker (x 0) (x 2) (y 0) (y 1)
  simp only [h_ac, h_pq, h_ap, h_cq, h_aq, h_cp] at Pacpq
  have z_cr_qr : (om (x 2) (y 2)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pacpq
    ring_nf
    try reduce_mod_char
  have Papqr := om_pluecker (x 0) (y 0) (y 1) (y 2)
  simp only [h_ap, h_aq, h_pr, h_ar, h_pq] at Papqr
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have h2 : (om (y 1) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Papqr - z_cr_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_ac, h_br, h_ar, h_bc] at Pabcr
  have z_cr : (om (x 2) (y 2)) = 0 := by
    have h2 : (om (x 2) (y 2)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabcr - z_cr_qr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_qr
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_qr
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_qr
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_qr
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_cr
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_cr
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 1 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 0 1 = x 1 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 0 2 = x 1 2 + x 2 2; rw [hy02, hx12, hx22, add_zero])
          (by change y 0 3 = x 1 3 + x 2 3; rw [hy03, hx13, hx23, CharTwo.add_self_eq_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 1 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 1 1 = x 1 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 1 2 = x 1 2 + x 2 2; rw [hy12, hx12, hx22, add_zero])
          (by change y 1 3 = x 1 3 + x 2 3; rw [hy13, hx13, hx23, CharTwo.add_self_eq_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 0 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 0 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 0 2 = x 0 2 + x 2 2; rw [hy02, hx02, hx22, add_zero])
          (by change y 0 3 = x 0 3 + x 2 3; rw [hy03, hx03, hx23, CharTwo.add_self_eq_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 1 0 = x 0 0 + x 2 0; rw [hC.1, lc.1, CharTwo.add_self_eq_zero])
          (by change y 1 1 = x 0 1 + x 2 1; rw [hC.2, lc.2, CharTwo.add_self_eq_zero])
          (by change y 1 2 = x 0 2 + x 2 2; rw [hy12, hx02, hx22, add_zero])
          (by change y 1 3 = x 0 3 + x 2 3; rw [hy13, hx03, hx23, CharTwo.add_self_eq_zero]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩

/-- Pattern GGB of row 1 and BBA of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_GGB_BBA (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 0)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 0) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 0) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 0) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (x 2)) + (om (x 2) (y 1)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E1 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E2 : (om (y 1) (y 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (x 1) (x 2)) + (om (x 2) (y 0)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 2) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E4 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 2) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E5 : (om (y 0) (y 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E6 : (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E7 : (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E8 : (om (x 0) (x 2)) + (om (x 2) (y 1)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E9 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E10 : (om (x 0) (x 2)) + (om (x 2) (y 0)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 2) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E11 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E12 : (om (x 0) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E13 : (om (x 0) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E14 : (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E15 : (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E6 + E8
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E2 + E5 + E9 + E11 + E12
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E12
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E6
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E2 + E4 + E5 + E8 + E9 + E12
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E1 + E8 + E9 + E12
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E3 + E6
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E6
    ring_nf
    try reduce_mod_char
  have h_cr : (om (x 2) (y 2)) = 0 := by
    linear_combination (norm := skip) E2 + E6 + E8 + E9 + E12
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) E5
    ring_nf
    try reduce_mod_char
  have h_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_cp, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_ab_pq : (om (x 0) (x 1)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pacpq := om_pluecker (x 0) (x 2) (y 0) (y 1)
  simp only [h_ac, h_ap, h_cq, h_aq, h_cp] at Pacpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pacpq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_pq
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_pq
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) h_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 0 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 0 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 0 2 + x 2 2; rw [hy22, hx02, hx22, add_zero])
          (by change y 2 3 = x 0 3 + x 2 3; rw [hy23, hx03, hx23, CharTwo.add_self_eq_zero]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 0 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 0 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 0 2 + x 2 2; rw [hy22, hx02, hx22, add_zero])
          (by change y 2 3 = x 0 3 + x 2 3; rw [hy23, hx03, hx23, CharTwo.add_self_eq_zero]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 1 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 1 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 1 2 + x 2 2; rw [hy22, hx12, hx22, add_zero])
          (by change y 2 3 = x 1 3 + x 2 3; rw [hy23, hx13, hx23, CharTwo.add_self_eq_zero]))
      exact hxy 1 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_add (vec_eq4 _ _
          (by change y 2 0 = x 1 0 + x 2 0; rw [lr0, hB.1, lc.1, zero_add])
          (by change y 2 1 = x 1 1 + x 2 1; rw [lr1, hB.2, lc.2, zero_add])
          (by change y 2 2 = x 1 2 + x 2 2; rw [hy22, hx12, hx22, add_zero])
          (by change y 2 3 = x 1 3 + x 2 3; rw [hy23, hx13, hx23, CharTwo.add_self_eq_zero]))
      exact hxy 1 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩

/-- Pattern GGB of row 1 and BBG of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_GGB_BBG (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 0)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 0) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 0) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m00 : minor2 2 3 (x 0) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy02, hy03]
    decide
  have m01 : minor2 2 3 (x 0) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy12, hy13]
    decide
  have m10 : minor2 2 3 (x 1) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy02, hy03]
    decide
  have m11 : minor2 2 3 (x 1) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy12, hy13]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E0 : (om (x 1) (x 2)) + (om (x 2) (y 1)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 2) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m00
  have E1 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m00
  have E2 : (om (x 2) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 1) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E3 : (om (x 1) (x 2)) + (om (x 2) (y 0)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 2) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m01
  have E4 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 2) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m01
  have E5 : (om (x 2) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx23, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 0) (y 1) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E6 : (om (x 0) (x 2)) + (om (x 2) (y 1)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m10
  have E7 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 0) (y 0) (x 2) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E8 : (om (x 0) (x 2)) + (om (x 2) (y 0)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 2) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m11
  have E9 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E10 : (om (x 0) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E11 : (om (x 0) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 1) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E12 : (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 1) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E13 : (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2 + E6
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E2 + E3 + E5 + E7 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E10
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E2 + E3 + E4 + E5 + E6 + E7 + E10
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E1 + E6 + E7 + E10
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2 + E3
    ring_nf
    try reduce_mod_char
  have h_cq : (om (x 2) (y 1)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E2
    ring_nf
    try reduce_mod_char
  have h_cr : (om (x 2) (y 2)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E2 + E6 + E7 + E10
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E2 + E3 + E5
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_cp, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_ab_qr : (om (x 0) (x 1)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_ab_pq : (om (x 0) (x 1)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pabpq
    ring_nf
    try reduce_mod_char
  have Pacpq := om_pluecker (x 0) (x 2) (y 0) (y 1)
  simp only [h_ac, h_ap, h_cq, h_aq, h_cp] at Pacpq
  have z_pq_qr : (om (y 0) (y 1)) * (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) Pacpq
    ring_nf
    try reduce_mod_char
  have Papqr := om_pluecker (x 0) (y 0) (y 1) (y 2)
  simp only [h_ap, h_aq, h_pr] at Papqr
  have z_ar_pq : (om (x 0) (y 2)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Papqr
    ring_nf
    try reduce_mod_char
  have Pbpqr := om_pluecker (x 1) (y 0) (y 1) (y 2)
  simp only [h_bp, h_bq, h_pr] at Pbpqr
  have z_br_pq : (om (x 1) (y 2)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pbpqr
    ring_nf
    try reduce_mod_char
  have Pcpqr := om_pluecker (x 2) (y 0) (y 1) (y 2)
  simp only [h_cp, h_cq, h_pr, h_cr] at Pcpqr
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pcpqr
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_pq : (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) z_pq
    ring_nf
    try reduce_mod_char
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have e1 : (om (x 2) (y 0)) = (om (y 1) (y 2)) := by
      linear_combination (norm := skip) h_cp
      ring_nf
      try reduce_mod_char
    have e2 : (om (x 2) (y 1)) = (om (y 1) (y 2)) := by
      linear_combination (norm := skip) h_cq
      ring_nf
      try reduce_mod_char
    rcases pz_or_pz_of_om (y 0) (y 1) t_pq nyd with ⟨h, -⟩ | ⟨h, -⟩
    · rw [← e1]
      exact om_pz_right h _
    · rw [← e2]
      exact om_pz_right h _
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_qr
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_qr
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 1, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx12])
          (by rw [hy23, hx13]))
      exact hxy 1 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy12, hx22])
          (by rw [hy13, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 1 2 (by decide) (by decide) ⟨mm1, mm2⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1, lc.1])
          (by rw [lnk.2, lc.2])
          (by rw [hy02, hx22])
          (by rw [hy03, hx23]))
      have mm2 : y 2 ∈ Submodule.span (ZMod 2) {x 0, x 2} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lr0])
          (by rw [lr1])
          (by rw [hy22, hx02])
          (by rw [hy23, hx03]))
      exact hxy 0 2 0 2 (by decide) (by decide) ⟨mm0, mm2⟩

/-- Pattern GGB of row 1 and GGA of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_GGB_GGA (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 0)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 1) (hy23 : y 2 3 = 0) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have m22 : minor2 2 3 (x 2) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy22, hy23]
    decide
  have F0 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E0 : (om (x 1) (x 2)) + (om (x 2) (y 0)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E1 : (om (x 1) (x 2)) + (om (x 2) (y 1)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E2 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E3 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 0) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E4 : (om (x 0) (x 2)) + (om (x 2) (y 0)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 0) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E5 : (om (x 0) (x 2)) + (om (x 2) (y 1)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E6 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E7 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E8 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E9 : (om (x 1) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E10 : (om (x 0) (x 1)) + (om (x 0) (y 1)) + (om (x 1) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 1) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E11 : (om (x 0) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E12 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 0) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E13 : (om (x 1) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 1) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E14 : (om (x 0) (x 1)) + (om (x 0) (y 0)) + (om (x 1) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 1) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E15 : (om (x 0) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F16 : flatY (x 0) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m22
  have E16 : (om (x 0) (x 1)) + (om (x 0) (y 1)) + (om (x 1) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F16
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F17 : flatY (x 0) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m22
  have E17 : (om (x 0) (x 1)) + (om (x 0) (y 0)) + (om (x 1) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F17
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E4 + E7 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (x 2) (y 1)) := by
    linear_combination (norm := skip) E0 + E1 + E4
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E1 + E4 + E6
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E4 + E7
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E3 + E4 + E7 + E8 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (x 2) (y 1)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E1 + E2
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E3
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E9
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (x 2) (y 1)) := by
    linear_combination (norm := skip) E0 + E1
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E0 + E1 + E2 + E3 + E8 + E12
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_cp, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_cq_pq : (om (x 2) (y 1)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_ac, h_br, h_ar, h_bc] at Pabcr
  have z_cr_pq : (om (x 2) (y 2)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pabcr
    ring_nf
    try reduce_mod_char
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ab, h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabpq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ab : (om (x 0) (x 1)) = 0 := by
    linear_combination (norm := skip) h_ab + z_pq
    ring_nf
    try reduce_mod_char
  have z_cq : (om (x 2) (y 1)) = 0 := by
    have e1 : (om (x 0) (x 2)) = (om (x 2) (y 1)) := by
      linear_combination (norm := skip) h_ac
      ring_nf
      try reduce_mod_char
    have e2 : (om (x 1) (x 2)) = (om (x 2) (y 1)) := by
      linear_combination (norm := skip) h_bc
      ring_nf
      try reduce_mod_char
    rcases pz_or_pz_of_om (x 0) (x 1) t_ab nxd with ⟨h, -⟩ | ⟨h, -⟩
    · rw [← e1]
      exact om_pz_left h _
    · rw [← e2]
      exact om_pz_left h _
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have e1 : (om (x 0) (y 2)) = (om (y 1) (y 2)) := by
      linear_combination (norm := skip) h_ar
      ring_nf
      try reduce_mod_char
    have e2 : (om (x 1) (y 2)) = (om (y 1) (y 2)) := by
      linear_combination (norm := skip) h_br
      ring_nf
      try reduce_mod_char
    rcases pz_or_pz_of_om (x 0) (x 1) t_ab nxd with ⟨h, -⟩ | ⟨h, -⟩
    · rw [← e1]
      exact om_pz_left h _
    · rw [← e2]
      exact om_pz_left h _
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_cq
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_cq
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩

/-- Pattern GGB of row 1 and GGB of row 2 (classes A = (1, 0), B = (0, 1), G = (1, 1) in
coordinates 2, 3): failure of the fixed family forces a shared edge. -/
theorem yGood_GGB_GGB (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx02 : x 0 2 = 1) (hx03 : x 0 3 = 1) (hx12 : x 1 2 = 1) (hx13 : x 1 3 = 1) (hx22 : x 2 2 = 0)
    (hx23 : x 2 3 = 1) (hy02 : y 0 2 = 1) (hy03 : y 0 3 = 1) (hy12 : y 1 2 = 1) (hy13 : y 1 3 = 1)
    (hy22 : y 2 2 = 0) (hy23 : y 2 3 = 1) (hxd : x 0 ≠ x 1) (hyd : y 0 ≠ y 1)
    (_hxz01 : ¬ (PZ (x 0) ∧ PZ (x 1))) (hxz02 : ¬ (PZ (x 0) ∧ PZ (x 2)))
    (hxz12 : ¬ (PZ (x 1) ∧ PZ (x 2))) (_hyz01 : ¬ (PZ (y 0) ∧ PZ (y 1)))
    (hyz02 : ¬ (PZ (y 0) ∧ PZ (y 2))) (hyz12 : ¬ (PZ (y 1) ∧ PZ (y 2))) (hxy : NoTwo x y)
    (_hyx : NoTwo y x) :
    YGood x y := by
  by_contra hne
  have nxd : ¬ PEq (x 0) (x 1) :=
    not_peq_of_ne _ _ hxd (by rw [hx02, hx12]) (by rw [hx03, hx13])
  have nyd : ¬ PEq (y 0) (y 1) :=
    not_peq_of_ne _ _ hyd (by rw [hy02, hy12]) (by rw [hy03, hy13])
  have m02 : minor2 2 3 (x 0) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx02, hx03, hy22, hy23]
    decide
  have m12 : minor2 2 3 (x 1) (y 2) ≠ 0 := by
    unfold minor2
    rw [hx12, hx13, hy22, hy23]
    decide
  have m20 : minor2 2 3 (x 2) (y 0) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy02, hy03]
    decide
  have m21 : minor2 2 3 (x 2) (y 1) ≠ 0 := by
    unfold minor2
    rw [hx22, hx23, hy12, hy13]
    decide
  have F0 : flatY (x 1) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E0 : (om (x 1) (x 2)) + (om (x 2) (y 0)) = 0 := by
    have h := F0
    simp only [flatY_eq_rule, hx13, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F1 : flatY (x 1) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 1, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E1 : (om (x 1) (x 2)) + (om (x 2) (y 1)) = 0 := by
    have h := F1
    simp only [flatY_eq_rule, hx13, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F2 : flatY (x 2) (y 0) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m02
  have E2 : (om (x 1) (x 2)) + (om (x 1) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F2
    simp only [flatY_eq_rule, hx23, hy03, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F3 : flatY (x 2) (y 1) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![0, 2, 1] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m02
  have E3 : (om (x 1) (x 2)) + (om (x 1) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F3
    simp only [flatY_eq_rule, hx23, hy13, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F4 : flatY (x 0) (y 0) (x 2) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E4 : (om (x 0) (x 2)) + (om (x 2) (y 0)) = 0 := by
    have h := F4
    simp only [flatY_eq_rule, hx03, hy03, hx22, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F5 : flatY (x 0) (y 1) (x 2) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 0, 2] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E5 : (om (x 0) (x 2)) + (om (x 2) (y 1)) = 0 := by
    have h := F5
    simp only [flatY_eq_rule, hx03, hy13, hx22, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F6 : flatY (x 2) (y 0) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 0, 1] (by decide)) m12
  have E6 : (om (x 0) (x 2)) + (om (x 0) (y 0)) + (om (x 2) (y 1)) + (om (y 0) (y 1)) = 0 := by
    have h := F6
    simp only [flatY_eq_rule, hx23, hy03, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F7 : flatY (x 2) (y 1) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![1, 2, 0] (by decide))
      (perm3 ![2, 1, 0] (by decide)) m12
  have E7 : (om (x 0) (x 2)) + (om (x 0) (y 1)) + (om (x 2) (y 0)) + (om (y 0) (y 1)) = 0 := by
    have h := F7
    simp only [flatY_eq_rule, hx23, hy13, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F8 : flatY (x 0) (y 1) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E8 : (om (x 0) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F8
    simp only [flatY_eq_rule, hx03, hy13, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F9 : flatY (x 0) (y 2) (x 1) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E9 : (om (x 0) (x 1)) + (om (x 0) (y 1)) + (om (x 1) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F9
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F10 : flatY (x 1) (y 1) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 1, 2] (by decide)) m20
  have E10 : (om (x 1) (y 2)) + (om (y 1) (y 2)) = 0 := by
    have h := F10
    simp only [flatY_eq_rule, hx13, hy13, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F11 : flatY (x 1) (y 2) (x 0) (y 1) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![0, 2, 1] (by decide)) m20
  have E11 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 1)) + (om (y 1) (y 2)) = 0 := by
    have h := F11
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy12] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F12 : flatY (x 0) (y 0) (x 1) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E12 : (om (x 0) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F12
    simp only [flatY_eq_rule, hx03, hy03, hx12, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F13 : flatY (x 0) (y 2) (x 1) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 0, 1] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E13 : (om (x 0) (x 1)) + (om (x 0) (y 0)) + (om (x 1) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F13
    simp only [flatY_eq_rule, hx03, hy23, hx12, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F14 : flatY (x 1) (y 0) (x 0) (y 2) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 0, 2] (by decide)) m21
  have E14 : (om (x 1) (y 2)) + (om (y 0) (y 2)) = 0 := by
    have h := F14
    simp only [flatY_eq_rule, hx13, hy03, hx02, hy22] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have F15 : flatY (x 1) (y 2) (x 0) (y 0) = 0 :=
    flatY_eq_zero_of_not_yGood hne (perm3 ![2, 1, 0] (by decide))
      (perm3 ![1, 2, 0] (by decide)) m21
  have E15 : (om (x 0) (x 1)) + (om (x 0) (y 2)) + (om (x 1) (y 0)) + (om (y 0) (y 2)) = 0 := by
    have h := F15
    simp only [flatY_eq_rule, hx13, hy23, hx02, hy02] at h
    unfold om
    linear_combination (norm := skip) h
    ring_nf
    try reduce_mod_char
  have h_ab : (om (x 0) (x 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E4 + E7 + E9 + E10
    ring_nf
    try reduce_mod_char
  have h_ac : (om (x 0) (x 2)) = (om (x 2) (y 1)) := by
    linear_combination (norm := skip) E0 + E1 + E4
    ring_nf
    try reduce_mod_char
  have h_ap : (om (x 0) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E1 + E4 + E6
    ring_nf
    try reduce_mod_char
  have h_aq : (om (x 0) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E4 + E7
    ring_nf
    try reduce_mod_char
  have h_ar : (om (x 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E8
    ring_nf
    try reduce_mod_char
  have h_bc : (om (x 1) (x 2)) = (om (x 2) (y 1)) := by
    linear_combination (norm := skip) E1
    ring_nf
    try reduce_mod_char
  have h_bp : (om (x 1) (y 0)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E1 + E2
    ring_nf
    try reduce_mod_char
  have h_bq : (om (x 1) (y 1)) = (om (y 0) (y 1)) := by
    linear_combination (norm := skip) E0 + E3
    ring_nf
    try reduce_mod_char
  have h_br : (om (x 1) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E10
    ring_nf
    try reduce_mod_char
  have h_cp : (om (x 2) (y 0)) = (om (x 2) (y 1)) := by
    linear_combination (norm := skip) E0 + E1
    ring_nf
    try reduce_mod_char
  have h_pr : (om (y 0) (y 2)) = (om (y 1) (y 2)) := by
    linear_combination (norm := skip) E8 + E12
    ring_nf
    try reduce_mod_char
  have Pabcp := om_pluecker (x 0) (x 1) (x 2) (y 0)
  simp only [h_ab, h_cp, h_ac, h_bp, h_ap, h_bc] at Pabcp
  have z_cq_pq : (om (x 2) (y 1)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pabcp
    ring_nf
    try reduce_mod_char
  have Pabcr := om_pluecker (x 0) (x 1) (x 2) (y 2)
  simp only [h_ab, h_ac, h_br, h_ar, h_bc] at Pabcr
  have z_cr_pq : (om (x 2) (y 2)) * (om (y 0) (y 1)) = 0 := by
    linear_combination (norm := skip) Pabcr
    ring_nf
    try reduce_mod_char
  have Pabpq := om_pluecker (x 0) (x 1) (y 0) (y 1)
  simp only [h_ab, h_ap, h_bq, h_aq, h_bp] at Pabpq
  have z_pq : (om (y 0) (y 1)) = 0 := by
    have h2 : (om (y 0) (y 1)) ^ 2 = 0 := by
      linear_combination (norm := skip) Pabpq
      ring_nf
      try reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have t_ab : (om (x 0) (x 1)) = 0 := by
    linear_combination (norm := skip) h_ab + z_pq
    ring_nf
    try reduce_mod_char
  have z_cq : (om (x 2) (y 1)) = 0 := by
    have e1 : (om (x 0) (x 2)) = (om (x 2) (y 1)) := by
      linear_combination (norm := skip) h_ac
      ring_nf
      try reduce_mod_char
    have e2 : (om (x 1) (x 2)) = (om (x 2) (y 1)) := by
      linear_combination (norm := skip) h_bc
      ring_nf
      try reduce_mod_char
    rcases pz_or_pz_of_om (x 0) (x 1) t_ab nxd with ⟨h, -⟩ | ⟨h, -⟩
    · rw [← e1]
      exact om_pz_left h _
    · rw [← e2]
      exact om_pz_left h _
  have z_qr : (om (y 1) (y 2)) = 0 := by
    have e1 : (om (x 0) (y 2)) = (om (y 1) (y 2)) := by
      linear_combination (norm := skip) h_ar
      ring_nf
      try reduce_mod_char
    have e2 : (om (x 1) (y 2)) = (om (y 1) (y 2)) := by
      linear_combination (norm := skip) h_br
      ring_nf
      try reduce_mod_char
    rcases pz_or_pz_of_om (x 0) (x 1) t_ab nxd with ⟨h, -⟩ | ⟨h, -⟩
    · rw [← e1]
      exact om_pz_left h _
    · rw [← e2]
      exact om_pz_left h _
  have t_ap : (om (x 0) (y 0)) = 0 := by
    linear_combination (norm := skip) h_ap + z_pq
    ring_nf
    try reduce_mod_char
  have t_aq : (om (x 0) (y 1)) = 0 := by
    linear_combination (norm := skip) h_aq + z_pq
    ring_nf
    try reduce_mod_char
  have t_bp : (om (x 1) (y 0)) = 0 := by
    linear_combination (norm := skip) h_bp + z_pq
    ring_nf
    try reduce_mod_char
  have t_bq : (om (x 1) (y 1)) = 0 := by
    linear_combination (norm := skip) h_bq + z_pq
    ring_nf
    try reduce_mod_char
  have t_ac : (om (x 0) (x 2)) = 0 := by
    linear_combination (norm := skip) h_ac + z_cq
    ring_nf
    try reduce_mod_char
  have t_bc : (om (x 1) (x 2)) = 0 := by
    linear_combination (norm := skip) h_bc + z_cq
    ring_nf
    try reduce_mod_char
  have t_pr : (om (y 0) (y 2)) = 0 := by
    linear_combination (norm := skip) h_pr + z_qr
    ring_nf
    try reduce_mod_char
  have t_qr : (om (y 1) (y 2)) = 0 := by
    linear_combination (norm := skip) z_qr
    ring_nf
    try reduce_mod_char
  rcases k22_left (x 0) (x 1) (y 0) (y 1) t_ap t_aq t_bp t_bq nxd nyd with ⟨hB, hBn⟩ | ⟨hB, hBn⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 1) := peq_of_om _ _ (om_swap_zero t_bq) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 1) := peq_of_om _ _ (om_swap_zero t_bp) hCn hBn
      have lc : PEq (x 2) (x 1) :=
        peq_of_om _ _ (om_swap_zero t_bc) (fun h => hxz02 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 1 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 1 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
  · rcases k22_left (y 0) (y 1) (x 0) (x 1) (om_swap_zero t_ap) (om_swap_zero t_bp)
      (om_swap_zero t_aq) (om_swap_zero t_bq) nyd nxd with ⟨hC, hCn⟩ | ⟨hC, hCn⟩
    · have lnk : PEq (y 1) (x 0) := peq_of_om _ _ (om_swap_zero t_aq) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 1) :=
        peq_of_om _ _ (om_swap_zero t_qr) (fun h => hyz02 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy02, hx12])
          (by rw [hy03, hx13]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy12, hx02])
          (by rw [hy13, hx03]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩
    · have lnk : PEq (y 0) (x 0) := peq_of_om _ _ (om_swap_zero t_ap) hCn hBn
      have lc : PEq (x 2) (x 0) :=
        peq_of_om _ _ (om_swap_zero t_ac) (fun h => hxz12 ⟨hB, h⟩) hBn
      have lr : PEq (y 2) (y 0) :=
        peq_of_om _ _ (om_swap_zero t_pr) (fun h => hyz12 ⟨hC, h⟩) hCn
      have lr0 : y 2 0 = x 0 0 := lr.1.trans lnk.1
      have lr1 : y 2 1 = x 0 1 := lr.2.trans lnk.2
      have mm0 : y 0 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_left (vec_eq4 _ _
          (by rw [lnk.1])
          (by rw [lnk.2])
          (by rw [hy02, hx02])
          (by rw [hy03, hx03]))
      have mm1 : y 1 ∈ Submodule.span (ZMod 2) {x 0, x 1} :=
        mem_of_eq_right (vec_eq4 _ _
          (by rw [hC.1, hB.1])
          (by rw [hC.2, hB.2])
          (by rw [hy12, hx12])
          (by rw [hy13, hx13]))
      exact hxy 0 1 0 1 (by decide) (by decide) ⟨mm0, mm1⟩

end RotaBinary
