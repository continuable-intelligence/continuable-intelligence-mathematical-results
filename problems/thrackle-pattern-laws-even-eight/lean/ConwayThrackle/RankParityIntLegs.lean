import ConwayThrackle.RankParityInt

set_option autoImplicit false

/-!
# Integer leg counts of the double sum

Hence an edge with both ends in `S` has `mSZ(e, f) = 1` (`mSZ_both`) and an edge with both ends in
`S'` has `mTZ(f, e) = 1` (`mTZ_both`), and an edge with no end in `S` (in `S'`) has `mSZ = 0` (`mTZ
= 0`). These evaluate the left-hand side of `edges_int_eq_rhs` on the interior pairs to `Σ sgn(e,
f)`: the interior part of the integer identity is the algebraic count of crossings between the two
arcs of `Cₙ - {aᵢ, aⱼ}`.
-/

namespace ConwayThrackle.RankParity

variable {n : ℕ}

/-- The legs of `e` at vertices with property `p` (integer form of `sum_legs`). -/
theorem sum_legs_int (hn : 2 ≤ n) (p : Fin n → Prop) [DecidablePred p] (e : Fin n)
    (G : Fin n → ℤ) :
    ∑ z : Fin n, indZ (p z ∧ Incident e z) * G z
      = indZ (p (tl e)) * G (tl e) + indZ (p (hd e)) * G (hd e) := by
  have hne := tl_ne_hd hn e
  have : ∀ z : Fin n, indZ (p z ∧ Incident e z) * G z
      = (if tl e = z then indZ (p (tl e)) * G (tl e) else 0)
        + (if hd e = z then indZ (p (hd e)) * G (hd e) else 0) := by
    intro z
    by_cases h1 : tl e = z
    · subst h1
      have h2 : hd e ≠ tl e := fun h => hne h.symm
      simp [indZ, Incident, h2]
    · by_cases h2 : hd e = z
      · subst h2
        simp [indZ, Incident, h1, Ne.symm h1]
      · have h3 : ¬ Incident e z := by
          rintro (h | h)
          · exact h1 h.symm
          · exact h2 h.symm
        simp [indZ, h1, h2, h3]
  rw [Finset.sum_congr rfl (fun z _ => this z), Finset.sum_add_distrib]
  simp

theorem meets_one_leg_int (P : Pattern n) (hn : 2 ≤ n) {r e f : Fin n} (hi : Indep e r)
    (hf : Indep e f) (hfr : f ≠ r) :
    indZ (MeetsLeg P r e (tl e) f) + indZ (MeetsLeg P r e (hd e) f) = 1 := by
  rw [indZ, indZ, if_congr (meets_tl P hn hi) rfl rfl, if_congr (meets_hd P hn hi) rfl rfl]
  rcases P.lt_total e f r hf hi hfr with h | h
  · rw [if_pos h, if_neg (by simp [lt_asymm P h])]
    rfl
  · rw [if_neg (by simp [lt_asymm P h]), if_pos h]
    rfl

/-- An edge with both ends in `S` is independent of `r = aᵢ`. -/
theorem indep_of_both_inS {i j e : Fin n} (h1 : inS i j (tl e)) (h2 : inS i j (hd e)) :
    Indep e i := by
  have := nxt_spec i
  have := nxt_spec e
  simp only [Indep, inS, tl, hd, ne_eq, Fin.ext_iff] at *
  omega

/-- An edge with both ends in `S'` is independent of `r = aᵢ` (for `i < j`). -/
theorem indep_of_both_inT {i j f : Fin n} (hij : i < j) (h1 : inT i j (tl f))
    (h2 : inT i j (hd f)) : Indep f i := by
  have := nxt_spec i
  have := nxt_spec f
  have := j.isLt
  have h' : i.val < j.val := hij
  simp only [Indep, inT, tl, hd, ne_eq, Fin.ext_iff] at *
  omega

/-- An edge with both ends in `S` has `mSZ(e, f) = 1` for every `f ∈ I(e)`, `f ≠ aᵢ`. -/
theorem mSZ_both (P : Pattern n) (hn : 2 ≤ n) {i j e f : Fin n} (h1 : inS i j (tl e))
    (h2 : inS i j (hd e)) (hf : Indep e f) (hfi : f ≠ i) : mSZ P i j e f = 1 := by
  unfold mSZ
  rw [sum_legs_int hn (inS i j) e (fun z => indZ (MeetsLeg P i e z f)), indZ_pos h1, indZ_pos h2,
    one_mul, one_mul]
  exact meets_one_leg_int P hn (indep_of_both_inS h1 h2) hf hfi

/-- An edge with both ends in `S'` has `mTZ(f, e) = 1` for every `e ∈ I(f)`, `e ≠ aᵢ`. -/
theorem mTZ_both (P : Pattern n) (hn : 2 ≤ n) {i j e f : Fin n} (hij : i < j)
    (h1 : inT i j (tl f)) (h2 : inT i j (hd f)) (he : Indep f e) (hei : e ≠ i) :
    mTZ P i j f e = 1 := by
  unfold mTZ
  rw [sum_legs_int hn (inT i j) f (fun w => indZ (MeetsLeg P i f w e)), indZ_pos h1, indZ_pos h2,
    one_mul, one_mul]
  exact meets_one_leg_int P hn (indep_of_both_inT hij h1 h2) he hei

/-- An edge with no end in `S` has `mSZ(e, f) = 0`. -/
theorem mSZ_none (P : Pattern n) (hn : 2 ≤ n) {i j e f : Fin n} (h1 : ¬ inS i j (tl e))
    (h2 : ¬ inS i j (hd e)) : mSZ P i j e f = 0 := by
  unfold mSZ
  rw [sum_legs_int hn (inS i j) e (fun z => indZ (MeetsLeg P i e z f)), indZ_neg h1, indZ_neg h2]
  ring

/-- An edge with no end in `S'` has `mTZ(f, e) = 0`. -/
theorem mTZ_none (P : Pattern n) (hn : 2 ≤ n) {i j e f : Fin n} (h1 : ¬ inT i j (tl f))
    (h2 : ¬ inT i j (hd f)) : mTZ P i j f e = 0 := by
  unfold mTZ
  rw [sum_legs_int hn (inT i j) f (fun w => indZ (MeetsLeg P i f w e)), indZ_neg h1, indZ_neg h2]
  ring

/-- **Interior pairs of the integer identity.** For an edge `e` with both ends in `S` and an edge
`f` with both ends in `S'` (`i < j`), the summand of `total_eq_edges_int` is `[e ∥ f] sgn(e, f)`. -/
theorem summand_interior (P : Pattern n) (hn : 2 ≤ n) {i j e f : Fin n} (hij : i < j)
    (he1 : inS i j (tl e)) (he2 : inS i j (hd e)) (hf1 : inT i j (tl f)) (hf2 : inT i j (hd f)) :
    indZ (Indep e f) * P.sgn e f * mSZ P i j e f * mTZ P i j f e
      = indZ (Indep e f) * P.sgn e f := by
  by_cases h : Indep e f
  · have hfi : f ≠ i := fun h' => (indep_of_both_inT hij hf1 hf2).1 h'
    have hei : e ≠ i := fun h' => (indep_of_both_inS he1 he2).1 h'
    rw [mSZ_both P hn he1 he2 h hfi, mTZ_both P hn hij hf1 hf2 ((indep_comm e f).mp h) hei]
    ring
  · rw [indZ_neg h]
    ring

end ConwayThrackle.RankParity
