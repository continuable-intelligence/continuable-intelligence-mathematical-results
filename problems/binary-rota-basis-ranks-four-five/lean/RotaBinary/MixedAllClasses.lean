import RotaBinary.FlatChoice

/-!
# The Y-lemma of the mixed-plane case, all-classes pattern

Coordinates of the pivot row (row 0 the coordinate basis, P = span (e 0, e 1)); row 1 is
B 0..., B 3 with B 0 in P (column 0) and row 2 is C 0..., C 3 with C 0 in P (column 1). In the
all-classes pattern B 1, B 2, B 3 have the classes alpha = (1, 0), beta = (0, 1),
gamma = (1, 1) in V / P (coordinates 2, 3), and so do C 1, C 2, C 3.

* om s t: the pairing of the P-parts (coordinates 0, 1); flatY_eq_om writes the block Y of
  columns 2, 3 as om z2 z3 of the points z2, z3 of P on the hyperplanes of these columns.
* dd_core (L1, failure implies line): the thirteen failures of a fixed list of choices, as linear
  equations in the fifteen pairings of the P-parts, together with three Pluecker relations
  (om_pluecker), force the pairings of a, b, c, p and of a, p to vanish.
* three_line (L2, line implies equal P-parts): three pairwise dependent P-parts with a nonzero
  sum and at most one zero are equal and nonzero.
* yMX_allClasses: unless two vectors of one row have P-part zero (two vectors on the edge
  span (e 2, e 3) of row 0) or the two rows share two vectors, some choice of the X-pair and of
  the ordering of columns 2, 3 gives X /= 0 and Y /= 0.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- The pairing of the P-parts (coordinates 0, 1) of two vectors. -/
def om (s t : Fin 4 → ZMod 2) : ZMod 2 := s 1 * t 0 - s 0 * t 1

/-- The block Y of columns 2, 3 is the pairing of the two points of P on their hyperplanes. -/
theorem flatY_eq_om (x y x' y' : Fin 4 → ZMod 2) :
    flatY x y x' y' = om (x 3 • y + y 3 • x) (x' 2 • y' + y' 2 • x') := by
  rw [flatY_eq_rule]
  simp only [om, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- The Pluecker relation of four vectors of the plane P. -/
theorem om_pluecker (s t u v : Fin 4 → ZMod 2) :
    om s t * om u v - om s u * om t v + om s v * om t u = 0 := by
  unfold om
  ring

/-- The P-part of a vector is zero. -/
def PZ (v : Fin 4 → ZMod 2) : Prop := v 0 = 0 ∧ v 1 = 0

/-- Dependence in P: a zero pairing means a zero P-part or equal P-parts. (decide on the fixed
statement over the four coordinates in ZMod 2, a fact about the fixed plane, not a search.) -/
theorem om_eq_zero_cases (s t : Fin 4 → ZMod 2) (h : om s t = 0) :
    PZ s ∨ PZ t ∨ (s 0 = t 0 ∧ s 1 = t 1) := by
  unfold om at h
  unfold PZ
  generalize s 0 = s0 at *
  generalize s 1 = s1 at *
  generalize t 0 = t0 at *
  generalize t 1 = t1 at *
  revert s0 s1 t0 t1
  decide

/-- **L1 in the all-classes pattern.** Linear failure equations and three Pluecker relations. -/
theorem dd_core (ab ac ap aq ar bc bp bq br cp cq cr pq pr qr : ZMod 2)
    (E1 : ab = 0) (E3 : bq + qr = 0) (E4 : ac + ar = 0) (E5 : aq = 0)
    (E6 : ac + cr + aq + qr = 0) (E7 : cq + qr = 0) (E8 : cp + pr = 0) (E10 : bp = 0)
    (E11 : bc + br = 0) (E12 : ap + pr = 0) (E13 : ab + bp + ar + pr = 0) (E14 : pq = 0)
    (E16 : bc + bq = 0)
    (P1 : ab * qr + aq * br + ar * bq = 0) (P2 : bc * qr + bq * cr + br * cq = 0)
    (P3 : ac * pr + ap * cr + ar * cp = 0) :
    ab = 0 ∧ ac = 0 ∧ bc = 0 ∧ pq = 0 ∧ pr = 0 ∧ qr = 0 ∧ ap = 0 := by
  have hbq : bq = qr := by
    linear_combination (norm := skip) E3
    ring_nf
    reduce_mod_char
  have hcq : cq = qr := by
    linear_combination (norm := skip) E7
    ring_nf
    reduce_mod_char
  have hbc : bc = qr := by
    linear_combination (norm := skip) E16 + E3
    ring_nf
    reduce_mod_char
  have hbr : br = qr := by
    linear_combination (norm := skip) E11 + E16 + E3
    ring_nf
    reduce_mod_char
  have har : ar = pr := by
    linear_combination (norm := skip) E13 - E1 - E10
    ring_nf
    reduce_mod_char
  have hap : ap = pr := by
    linear_combination (norm := skip) E12
    ring_nf
    reduce_mod_char
  have hac : ac = pr := by
    linear_combination (norm := skip) E4 + E13 - E1 - E10
    ring_nf
    reduce_mod_char
  have hcp : cp = pr := by
    linear_combination (norm := skip) E8
    ring_nf
    reduce_mod_char
  have hcr : cr = qr + pr := by
    linear_combination (norm := skip) E6 - E5 + E4 + E13 - E1 - E10
    ring_nf
    reduce_mod_char
  have hXY : pr * qr = 0 := by
    rw [E1, E5, har, hbq] at P1
    linear_combination P1
  have hX : qr = 0 := by
    rw [hbc, hbq, hcr, hbr, hcq] at P2
    have h2 : qr ^ 2 = 0 := by
      linear_combination (norm := skip) P2 - hXY
      ring_nf
      reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have hY : pr = 0 := by
    rw [hac, hap, hcr, har, hcp] at P3
    have h2 : pr ^ 2 = 0 := by
      linear_combination (norm := skip) P3 - hXY
      ring_nf
      reduce_mod_char
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  refine ⟨E1, by rw [hac, hY], by rw [hbc, hX], E14, hY, hX, by rw [hap, hY]⟩

/-- A zero P-part among three pairwise dependent P-parts with nonzero sum forces a second zero. -/
theorem not_pz_of_three (a b c : Fin 4 → ZMod 2) (hbc : om b c = 0)
    (hs : ¬ (a 0 + b 0 + c 0 = 0 ∧ a 1 + b 1 + c 1 = 0)) (q1 : ¬ (PZ a ∧ PZ b))
    (q2 : ¬ (PZ a ∧ PZ c)) : ¬ PZ a := by
  intro ha
  rcases om_eq_zero_cases b c hbc with hb | hc | ⟨h0, h1⟩
  · exact q1 ⟨ha, hb⟩
  · exact q2 ⟨ha, hc⟩
  · apply hs
    rw [ha.1, ha.2, h0, h1, zero_add, zero_add, CharTwo.add_self_eq_zero,
      CharTwo.add_self_eq_zero]
    exact ⟨rfl, rfl⟩

/-- **L2 in one row.** Three pairwise dependent P-parts with nonzero sum and at most one zero are
equal and nonzero. -/
theorem three_line (a b c : Fin 4 → ZMod 2) (hab : om a b = 0) (hac : om a c = 0)
    (hbc : om b c = 0) (hs : ¬ (a 0 + b 0 + c 0 = 0 ∧ a 1 + b 1 + c 1 = 0))
    (q1 : ¬ (PZ a ∧ PZ b)) (q2 : ¬ (PZ a ∧ PZ c)) (q3 : ¬ (PZ b ∧ PZ c)) :
    ¬ PZ a ∧ (a 0 = b 0 ∧ a 1 = b 1) ∧ (a 0 = c 0 ∧ a 1 = c 1) := by
  have na := not_pz_of_three a b c hbc hs q1 q2
  have nb : ¬ PZ b := by
    refine not_pz_of_three b a c hac (fun h => hs ?_) (fun h => q1 ⟨h.2, h.1⟩) q3
    constructor
    · linear_combination h.1
    · linear_combination h.2
  have nc : ¬ PZ c := by
    refine not_pz_of_three c a b hab (fun h => hs ?_) (fun h => q2 ⟨h.2, h.1⟩)
      (fun h => q3 ⟨h.2, h.1⟩)
    constructor
    · linear_combination h.1
    · linear_combination h.2
  refine ⟨na, ?_, ?_⟩
  · rcases om_eq_zero_cases a b hab with h | h | h
    exacts [absurd h na, absurd h nb, h]
  · rcases om_eq_zero_cases a c hac with h | h | h
    exacts [absurd h na, absurd h nc, h]

/-- A permutation of Fin 4 given by its table. -/
noncomputable def perm4 (f : Fin 4 → Fin 4) (hf : Function.Bijective f) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective f hf

/-- **The mixed-plane Y-lemma lemma in the all-classes pattern.** Rows 1, 2 in the coordinates
of the pivot row, B 0 and C 0 the vectors of the mixed plane P (columns 0 and 1), B 1, B 2, B 3 and
C 1, C 2, C 3 of the classes alpha, beta, gamma. If the sums B 1 + B 2 + B 3 and C 1 + C 2 + C 3
are nonzero (both rows are bases), no two vectors of one row have P-part zero, and the rows do not
share B 1 and B 2, then some placement with B 0 in column 0 and C 0 in column 1 has X /= 0
(minor2 2 3 of the column-1 vector of row 1 and the column-0 vector of row 2) and Y /= 0. -/
theorem yMX_allClasses (B C : Fin 4 → Fin 4 → ZMod 2)
    (hB12 : B 1 2 = 1) (hB13 : B 1 3 = 0) (hB22 : B 2 2 = 0) (hB23 : B 2 3 = 1)
    (hB32 : B 3 2 = 1) (hB33 : B 3 3 = 1)
    (hC12 : C 1 2 = 1) (hC13 : C 1 3 = 0) (hC22 : C 2 2 = 0) (hC23 : C 2 3 = 1)
    (hC32 : C 3 2 = 1) (hC33 : C 3 3 = 1)
    (hBs : B 1 + B 2 + B 3 ≠ 0) (hCs : C 1 + C 2 + C 3 ≠ 0)
    (qB1 : ¬ (PZ (B 1) ∧ PZ (B 2))) (qB2 : ¬ (PZ (B 1) ∧ PZ (B 3)))
    (qB3 : ¬ (PZ (B 2) ∧ PZ (B 3)))
    (qC1 : ¬ (PZ (C 1) ∧ PZ (C 2))) (qC2 : ¬ (PZ (C 1) ∧ PZ (C 3)))
    (qC3 : ¬ (PZ (C 2) ∧ PZ (C 3)))
    (hBC : ¬ (B 1 = C 1 ∧ B 2 = C 2)) :
    ∃ β γ : Equiv.Perm (Fin 4), β 0 = 0 ∧ γ 1 = 0 ∧ minor2 2 3 (B (β 1)) (C (γ 0)) ≠ 0 ∧
      flatY (B (β 2)) (C (γ 2)) (B (β 3)) (C (γ 3)) ≠ 0 := by
  by_contra hne
  push Not at hne
  have m31 : minor2 2 3 (B 3) (C 1) ≠ 0 := by
    unfold minor2
    rw [hB32, hB33, hC12, hC13]
    decide
  have m21 : minor2 2 3 (B 2) (C 1) ≠ 0 := by
    unfold minor2
    rw [hB22, hB23, hC12, hC13]
    decide
  have m12 : minor2 2 3 (B 1) (C 2) ≠ 0 := by
    unfold minor2
    rw [hB12, hB13, hC22, hC23]
    decide
  have m32 : minor2 2 3 (B 3) (C 2) ≠ 0 := by
    unfold minor2
    rw [hB32, hB33, hC22, hC23]
    decide
  have m13 : minor2 2 3 (B 1) (C 3) ≠ 0 := by
    unfold minor2
    rw [hB12, hB13, hC32, hC33]
    decide
  have F1 : flatY (B 1) (C 2) (B 2) (C 3) = 0 :=
    hne (perm4 ![0, 3, 1, 2] (by decide)) (perm4 ![1, 0, 2, 3] (by decide)) rfl rfl m31
  have F3 : flatY (B 2) (C 3) (B 1) (C 2) = 0 :=
    hne (perm4 ![0, 3, 2, 1] (by decide)) (perm4 ![1, 0, 3, 2] (by decide)) rfl rfl m31
  have F4 : flatY (B 1) (C 2) (B 3) (C 3) = 0 :=
    hne (perm4 ![0, 2, 1, 3] (by decide)) (perm4 ![1, 0, 2, 3] (by decide)) rfl rfl m21
  have F5 : flatY (B 1) (C 3) (B 3) (C 2) = 0 :=
    hne (perm4 ![0, 2, 1, 3] (by decide)) (perm4 ![1, 0, 3, 2] (by decide)) rfl rfl m21
  have F6 : flatY (B 3) (C 2) (B 1) (C 3) = 0 :=
    hne (perm4 ![0, 2, 3, 1] (by decide)) (perm4 ![1, 0, 2, 3] (by decide)) rfl rfl m21
  have F7 : flatY (B 3) (C 3) (B 1) (C 2) = 0 :=
    hne (perm4 ![0, 2, 3, 1] (by decide)) (perm4 ![1, 0, 3, 2] (by decide)) rfl rfl m21
  have F8 : flatY (B 2) (C 1) (B 3) (C 3) = 0 :=
    hne (perm4 ![0, 1, 2, 3] (by decide)) (perm4 ![2, 0, 1, 3] (by decide)) rfl rfl m12
  have F10 : flatY (B 3) (C 1) (B 2) (C 3) = 0 :=
    hne (perm4 ![0, 1, 3, 2] (by decide)) (perm4 ![2, 0, 1, 3] (by decide)) rfl rfl m12
  have F11 : flatY (B 3) (C 3) (B 2) (C 1) = 0 :=
    hne (perm4 ![0, 1, 3, 2] (by decide)) (perm4 ![2, 0, 3, 1] (by decide)) rfl rfl m12
  have F12 : flatY (B 2) (C 1) (B 1) (C 3) = 0 :=
    hne (perm4 ![0, 3, 2, 1] (by decide)) (perm4 ![2, 0, 1, 3] (by decide)) rfl rfl m32
  have F13 : flatY (B 2) (C 3) (B 1) (C 1) = 0 :=
    hne (perm4 ![0, 3, 2, 1] (by decide)) (perm4 ![2, 0, 3, 1] (by decide)) rfl rfl m32
  have F14 : flatY (B 2) (C 1) (B 3) (C 2) = 0 :=
    hne (perm4 ![0, 1, 2, 3] (by decide)) (perm4 ![3, 0, 1, 2] (by decide)) rfl rfl m13
  have F16 : flatY (B 3) (C 2) (B 2) (C 1) = 0 :=
    hne (perm4 ![0, 1, 3, 2] (by decide)) (perm4 ![3, 0, 2, 1] (by decide)) rfl rfl m13
  simp only [flatY_eq_om, hB12, hB13, hB22, hB23, hB32, hB33, hC12, hC13, hC22, hC23, hC32, hC33,
    one_smul, zero_smul, zero_add, add_zero] at F1 F3 F4 F5 F6 F7 F8 F10 F11 F12 F13 F14 F16
  unfold om at F1 F3 F4 F5 F6 F7 F8 F10 F11 F12 F13 F14 F16
  simp only [Pi.add_apply] at F1 F3 F4 F5 F6 F7 F8 F10 F11 F12 F13 F14 F16
  have key := dd_core (om (B 1) (B 2)) (om (B 1) (B 3)) (om (B 1) (C 1)) (om (B 1) (C 2))
    (om (B 1) (C 3)) (om (B 2) (B 3)) (om (B 2) (C 1)) (om (B 2) (C 2)) (om (B 2) (C 3))
    (om (B 3) (C 1)) (om (B 3) (C 2)) (om (B 3) (C 3)) (om (C 1) (C 2)) (om (C 1) (C 3))
    (om (C 2) (C 3))
    (by unfold om; linear_combination F1)
    (by unfold om; linear_combination (norm := skip) F3; ring_nf; reduce_mod_char)
    (by unfold om; linear_combination F4)
    (by unfold om; linear_combination F5)
    (by unfold om; linear_combination (norm := skip) F6; ring_nf; reduce_mod_char)
    (by unfold om; linear_combination (norm := skip) F7; ring_nf; reduce_mod_char)
    (by unfold om; linear_combination (norm := skip) F8; ring_nf; reduce_mod_char)
    (by unfold om; linear_combination (norm := skip) F10; ring_nf; reduce_mod_char)
    (by unfold om; linear_combination (norm := skip) F11; ring_nf; reduce_mod_char)
    (by unfold om; linear_combination (norm := skip) F12; ring_nf; reduce_mod_char)
    (by unfold om; linear_combination (norm := skip) F13; ring_nf; reduce_mod_char)
    (by unfold om; linear_combination F14)
    (by unfold om; linear_combination (norm := skip) F16; ring_nf; reduce_mod_char)
    (by unfold om; ring_nf; reduce_mod_char)
    (by unfold om; ring_nf; reduce_mod_char)
    (by unfold om; ring_nf; reduce_mod_char)
  obtain ⟨hab, hac, hbc, hpq, hpr, hqr, hap⟩ := key
  have sB : ¬ (B 1 0 + B 2 0 + B 3 0 = 0 ∧ B 1 1 + B 2 1 + B 3 1 = 0) := by
    rintro ⟨h0, h1⟩
    apply hBs
    funext k
    fin_cases k
    · exact h0
    · exact h1
    · change B 1 2 + B 2 2 + B 3 2 = 0
      rw [hB12, hB22, hB32]
      decide
    · change B 1 3 + B 2 3 + B 3 3 = 0
      rw [hB13, hB23, hB33]
      decide
  have sC : ¬ (C 1 0 + C 2 0 + C 3 0 = 0 ∧ C 1 1 + C 2 1 + C 3 1 = 0) := by
    rintro ⟨h0, h1⟩
    apply hCs
    funext k
    fin_cases k
    · exact h0
    · exact h1
    · change C 1 2 + C 2 2 + C 3 2 = 0
      rw [hC12, hC22, hC32]
      decide
    · change C 1 3 + C 2 3 + C 3 3 = 0
      rw [hC13, hC23, hC33]
      decide
  obtain ⟨nB, ⟨eB0, eB1⟩, -⟩ := three_line (B 1) (B 2) (B 3) hab hac hbc sB qB1 qB2 qB3
  obtain ⟨nC, ⟨eC0, eC1⟩, -⟩ := three_line (C 1) (C 2) (C 3) hpq hpr hqr sC qC1 qC2 qC3
  obtain ⟨eBC0, eBC1⟩ : B 1 0 = C 1 0 ∧ B 1 1 = C 1 1 := by
    rcases om_eq_zero_cases (B 1) (C 1) hap with h | h | h
    exacts [absurd h nB, absurd h nC, h]
  apply hBC
  constructor
  · funext k
    fin_cases k
    · exact eBC0
    · exact eBC1
    · change B 1 2 = C 1 2
      rw [hB12, hC12]
    · change B 1 3 = C 1 3
      rw [hB13, hC13]
  · funext k
    fin_cases k
    · change B 2 0 = C 2 0
      rw [← eB0, ← eC0, eBC0]
    · change B 2 1 = C 2 1
      rw [← eB1, ← eC1, eBC1]
    · change B 2 2 = C 2 2
      rw [hB22, hC22]
    · change B 2 3 = C 2 3
      rw [hB23, hC23]

/-- Row 2 of the witness frame: e 0, e 1 + e 2, e 1 + e 3, e 1 + e 2 + e 3. -/
def wC : Fin 4 → Fin 4 → ZMod 2 :=
  ![![1, 0, 0, 0], ![0, 1, 1, 0], ![0, 1, 0, 1], ![0, 1, 1, 1]]

/-- Satisfiability of the hypotheses of yMX_allClasses at one fixed pair of rows (lineB of
HalfChoice is not imported here; the rows are written out). decide only on these fixed rows. -/
theorem yMX_allClasses_witness :
    ∃ B C : Fin 4 → Fin 4 → ZMod 2,
      B 1 2 = 1 ∧ B 1 3 = 0 ∧ B 2 2 = 0 ∧ B 2 3 = 1 ∧ B 3 2 = 1 ∧ B 3 3 = 1 ∧
      C 1 2 = 1 ∧ C 1 3 = 0 ∧ C 2 2 = 0 ∧ C 2 3 = 1 ∧ C 3 2 = 1 ∧ C 3 3 = 1 ∧
      B 1 + B 2 + B 3 ≠ 0 ∧ C 1 + C 2 + C 3 ≠ 0 ∧
      ¬ (PZ (B 1) ∧ PZ (B 2)) ∧ ¬ (PZ (B 1) ∧ PZ (B 3)) ∧ ¬ (PZ (B 2) ∧ PZ (B 3)) ∧
      ¬ (PZ (C 1) ∧ PZ (C 2)) ∧ ¬ (PZ (C 1) ∧ PZ (C 3)) ∧ ¬ (PZ (C 2) ∧ PZ (C 3)) ∧
      ¬ (B 1 = C 1 ∧ B 2 = C 2) := by
  refine ⟨![![0, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1], ![1, 0, 1, 1]], wC, ?_⟩
  unfold PZ wC
  decide

end RotaBinary
