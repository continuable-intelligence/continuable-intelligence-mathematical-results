import ConwayThrackle.GenTheta

set_option autoImplicit false

/-!
# No 4-cycle in a graph with a (K2)-pattern

Filković (arXiv:2612.01414v1), Section 2.3, "Example: refuting C4 by (K2)": the cycle `C₄` has no
abstract pattern satisfying (K2). Here: a graph that contains a 4-cycle, with any directions of its
edges, has no pattern satisfying (K2). Cut along the edge `r = v₀v₁` and take the legs of
`v₁v₂, v₂v₃` at `v₂` and of `v₃v₀, v₂v₃` at `v₃`: the only independent pair `(v₁v₂, v₃v₀)` meets on
the legs (both are adjacent to `r`), so the left-hand side of (K2) is odd; the four leg ends lie at
the two corners and on the two sides of `r`, which makes the right-hand side even.

With `theta_law` this gives Filković's Lemma 3.3 (c) for every theta graph: a theta whose three
paths have at most two edges each contains a 4-cycle.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (bz ind ind_pos ind_neg nxt prv)

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

/-- The two legs of `e ∈ I(r)` at its two ends end on the two sides of `r`. -/
theorem legEnd_sides (P : Pattern G) {r e : E} (hi : G.Indep e r) {z w : V}
    (hzw : (z = G.tl e ∧ w = G.hd e) ∨ (z = G.hd e ∧ w = G.tl e)) :
    (legEnd P r e z = .left e ∧ legEnd P r e w = .right e) ∨
      (legEnd P r e z = .right e ∧ legEnd P r e w = .left e) := by
  have hth : G.hd e ≠ G.tl e := (G.tl_ne_hd e).symm
  rcases hzw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold legEnd <;> rw [if_pos hi, if_pos hi] <;>
    by_cases hs : P.sgn e r = 1 <;> simp [hs, hth]

/-- **A graph with a (K2)-pattern has no 4-cycle** (Filković's refutation of `C₄` by (K2), for any
graph containing a 4-cycle and any directions of its edges). -/
theorem no_four_cycle (P : Pattern G) (hK : CondK2 P) (C : GCycle G 4) : False := by
  have hvne : ∀ i j : Fin 4, i.val ≠ j.val → C.v i ≠ C.v j :=
    fun i j h e => h (congrArg Fin.val (C.v_inj e))
  -- the edges `a k` join `v k` and `v (k + 1)`
  have i01 : G.Incident (C.a 0) (C.v 0) := C.inc_v 0
  have i11 : G.Incident (C.a 0) (C.v 1) := (C.incident_iff 0 _).mpr (Or.inr rfl)
  have j11 : G.Incident (C.a 1) (C.v 1) := C.inc_v 1
  have j12 : G.Incident (C.a 1) (C.v 2) := (C.incident_iff 1 _).mpr (Or.inr rfl)
  have k22 : G.Incident (C.a 2) (C.v 2) := C.inc_v 2
  have k23 : G.Incident (C.a 2) (C.v 3) := (C.incident_iff 2 _).mpr (Or.inr rfl)
  have l33 : G.Incident (C.a 3) (C.v 3) := C.inc_v 3
  have l30 : G.Incident (C.a 3) (C.v 0) := (C.incident_iff 3 _).mpr (Or.inr rfl)
  set r := C.a 0 with hr
  have hz : Off G r (C.v 2) := C.off_of (by simp) (by simp [nxt])
  have hw : Off G r (C.v 3) := C.off_of (by simp) (by simp [nxt])
  have hzw : C.v 2 ≠ C.v 3 := hvne 2 3 (by simp)
  have he : C.a 1 ≠ C.a 2 := fun h => absurd (C.a_inj (by norm_num) h) (by simp)
  have hf : C.a 3 ≠ C.a 2 := fun h => absurd (C.a_inj (by norm_num) h) (by simp)
  have h := K2_mod2 P hK hzw hz hw he j12 k22 hf l33 k23
  -- the crossing indicators
  have hI13 : G.Indep (C.a 1) (C.a 3) := by
    apply indep_of (fun h => absurd (C.a_inj (by norm_num) h) (by simp))
    intro x h1 h3
    rcases (C.incident_iff 1 x).mp h1 with hx | hx <;>
      rcases (C.incident_iff 3 x).mp h3 with h | h
    · exact hvne 1 3 (by simp) (hx.symm.trans h)
    · exact hvne 1 0 (by simp) (hx.symm.trans h)
    · exact hvne 2 3 (by simp) (hx.symm.trans h)
    · exact hvne 2 0 (by simp) (hx.symm.trans h)
  have m1 : mi P r (C.a 1) (C.v 2) (C.a 3) (C.v 3) = 1 :=
    ind_pos ⟨hI13, Or.inl (not_indep_of_common j11 i11),
      Or.inl (not_indep_of_common l30 i01)⟩
  have m2 : mi P r (C.a 1) (C.v 2) (C.a 2) (C.v 3) = 0 := mi_common P j12 k22
  have m3 : mi P r (C.a 2) (C.v 2) (C.a 3) (C.v 3) = 0 := mi_common P k23 l33
  have m4 : mi P r (C.a 2) (C.v 2) (C.a 2) (C.v 3) = 0 := mi_common P k22 k22
  -- the leg ends: two corners and the two sides of `r`
  have hI2 : G.Indep (C.a 2) r := by
    apply indep_of (fun h => absurd (C.a_inj (by norm_num) h) (by simp))
    intro x h2 h0
    rcases (C.incident_iff 2 x).mp h2 with hx | hx <;>
      rcases (C.incident_iff 0 x).mp h0 with h | h
    · exact hvne 2 0 (by simp) (hx.symm.trans h)
    · exact hvne 2 1 (by simp) (hx.symm.trans h)
    · exact hvne 3 0 (by simp) (hx.symm.trans h)
    · exact hvne 3 1 (by simp) (hx.symm.trans h)
  have hside := legEnd_sides P (r := r) hI2 (z := C.v 2) (w := C.v 3) (by
    rcases C.a_ends 2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm.trans rfl⟩
    · exact Or.inr ⟨h2.symm, h1.symm.trans rfl⟩)
  have hn1 : ¬ G.Indep (C.a 1) r := not_indep_of_common j11 i11
  have hn3 : ¬ G.Indep (C.a 3) r := not_indep_of_common l30 i01
  have n10 : ¬ G.Incident (C.a 1) (C.v 0) := by
    intro h1
    rcases (C.incident_iff 1 _).mp h1 with h | h
    · exact hvne 0 1 (by simp) h
    · exact hvne 0 2 (by simp) (h.trans rfl)
  have n31 : ¬ G.Incident (C.a 3) (C.v 1) := by
    intro h1
    rcases (C.incident_iff 3 _).mp h1 with h | h
    · exact hvne 1 3 (by simp) h
    · exact hvne 1 0 (by simp) (h.trans rfl)
  have hcorner :
      (legEnd P r (C.a 1) (C.v 2) = .cornerY (C.a 1) ∧
        legEnd P r (C.a 3) (C.v 3) = .cornerX (C.a 3)) ∨
      (legEnd P r (C.a 1) (C.v 2) = .cornerX (C.a 1) ∧
        legEnd P r (C.a 3) (C.v 3) = .cornerY (C.a 3)) := by
    unfold legEnd
    rw [if_neg hn1, if_neg hn3]
    rcases C.a_ends 0 with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · left
      have y1 : G.Incident (C.a 1) (G.hd r) := by rw [hr, hh]; exact j11
      have y3 : ¬ G.Incident (C.a 3) (G.hd r) := by rw [hr, hh]; exact n31
      rw [if_pos y1, if_neg y3]
      exact ⟨rfl, rfl⟩
    · right
      have y1 : ¬ G.Incident (C.a 1) (G.hd r) := by rw [hr, hh]; exact n10
      have y3 : G.Incident (C.a 3) (G.hd r) := by rw [hr, hh]; exact l30
      rw [if_neg y1, if_pos y3]
      exact ⟨rfl, rfl⟩
  have hpc : pc P r (C.a 1) (C.v 2) (C.a 3) (C.v 3) + pc P r (C.a 1) (C.v 2) (C.a 2) (C.v 3)
      + pc P r (C.a 2) (C.v 2) (C.a 3) (C.v 3) + pc P r (C.a 2) (C.v 2) (C.a 2) (C.v 3) = 0 := by
    unfold pc
    rcases hcorner with ⟨c1, c3⟩ | ⟨c1, c3⟩ <;> rcases hside with ⟨s2, s3⟩ | ⟨s2, s3⟩ <;>
      rw [c1, c3, s2, s3] <;> rfl
  unfold F at h
  rw [m1, m2, m3, m4] at h
  have : (1 : ZMod 2) = 0 := by linear_combination h - hpc
  exact one_ne_zero this

end ConwayThrackle.Gen
