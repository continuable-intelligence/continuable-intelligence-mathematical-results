import DepolarizingThreshold.ErasureTwoUsesSquares

/-! The Gram tables of the certificate of two uses with the half-erasure channel.

A restricted square contributes nothing to a Gram entry whose first label pair lies outside its
block (`gramTerm_restrict_of_meets_eq_false`), so the Gram sum of an entry equals its sum over the
squares that meet it (`gram_of_filter`). The kernel checks the filtered sums row by row: five
rows `g₁` of `5 × 33` entries on each side. `pzTwo_gram`, `nzTwo_gram` are the hypotheses `hP`,
`hN` of `schwarz_identity_two_of`.

Tactic marks: `decide +kernel` 10 uses, each on one row of a fixed table of the certificate
(`pzTwo_gram_zero` ... `pzTwo_gram_four`, `nzTwo_gram_zero` ... `nzTwo_gram_four`); `fin_cases`
1 use (`forall_fin_five`); `omega`: none.
-/

set_option autoImplicit false

namespace DepolarizingThreshold

namespace HalfErasure

/-- Whether the first label pair of the Gram entry `(g, h)` lies in the block of a square. -/
def PairSquare.meets (g : Fin 5 × Fin 5) (h : Fin 33) (q : PairSquare) : Bool :=
  decide (dType (dPairOne g.1) = q.tA ∧ dType (dPairOne g.2) = q.tB ∧ eType (flagPairOne h) = q.tE)

theorem cmul_zero_left (b : CubicExt) : cmul 0 b = 0 := by
  ext <;> simp [cmul]

theorem cmul_zero_right (a : CubicExt) : cmul a 0 = 0 := by
  ext <;> simp [cmul]

/-- A restricted square contributes nothing to a Gram entry outside its block. -/
theorem gramTerm_restrict_of_meets_eq_false (g : Fin 5 × Fin 5) (h : Fin 33) (r : PairSquare)
    (hm : r.restrict.meets g h = false) : gramTerm g h r.restrict = 0 := by
  have hv : r.restrict.v (dPairOne g.1) (dPairOne g.2) (flagPairOne h) = 0 := by
    simp only [PairSquare.meets, PairSquare.restrict] at hm ⊢
    rw [if_neg (of_decide_eq_false hm)]
  rw [gramTerm, hv, cmul_zero_left, cmul_zero_right]

theorem sum_map_filter_of_eq_zero (l : List PairSquare) (p : PairSquare → Bool)
    (f : PairSquare → CubicExt) (hf : ∀ q ∈ l, p q = false → f q = 0) :
    (l.map f).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => rfl
  | cons q rest ih =>
    have hrest : ∀ q' ∈ rest, p q' = false → f q' = 0 := fun q' hq' => hf q' (by simp [hq'])
    by_cases hq : p q = true
    · simp [hq, ih hrest]
    · have h0 : f q = 0 := hf q (by simp) (by simpa using hq)
      simp [hq, h0, ih hrest]

/-- A Gram table of restricted squares from its entries summed over the squares that meet them. -/
theorem gram_of_filter (cert : List PairSquare) (z : Fin 5 × Fin 5 → Fin 33 → CubicExt)
    (H : ∀ g h, z g h = (((cert.map PairSquare.restrict).filter (PairSquare.meets g h)).map
      (gramTerm g h)).sum) :
    ∀ g h, z g h = ((cert.map PairSquare.restrict).map (gramTerm g h)).sum := by
  intro g h
  rw [H g h]
  refine (sum_map_filter_of_eq_zero _ _ _ fun q hq hm => ?_).symm
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hq
  exact gramTerm_restrict_of_meets_eq_false g h r hm

theorem forall_fin_five {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) : ∀ i, P i := by
  intro i
  fin_cases i
  exacts [h0, h1, h2, h3, h4]

/-- The Gram table of the side `x ⊗ conj L` on the row `g₁ = 0` (fixed certificate,
`decide +kernel`). -/
theorem pzTwo_gram_zero : ∀ g₂ h, pzTwo (0, g₂) h =
    ((certP.filter (PairSquare.meets (0, g₂) h)).map (gramTerm (0, g₂) h)).sum := by
  decide +kernel

/-- The Gram table of the side `x ⊗ conj L` on the row `g₁ = 1` (fixed certificate,
`decide +kernel`). -/
theorem pzTwo_gram_one : ∀ g₂ h, pzTwo (1, g₂) h =
    ((certP.filter (PairSquare.meets (1, g₂) h)).map (gramTerm (1, g₂) h)).sum := by
  decide +kernel

/-- The Gram table of the side `x ⊗ conj L` on the row `g₁ = 2` (fixed certificate,
`decide +kernel`). -/
theorem pzTwo_gram_two : ∀ g₂ h, pzTwo (2, g₂) h =
    ((certP.filter (PairSquare.meets (2, g₂) h)).map (gramTerm (2, g₂) h)).sum := by
  decide +kernel

/-- The Gram table of the side `x ⊗ conj L` on the row `g₁ = 3` (fixed certificate,
`decide +kernel`). -/
theorem pzTwo_gram_three : ∀ g₂ h, pzTwo (3, g₂) h =
    ((certP.filter (PairSquare.meets (3, g₂) h)).map (gramTerm (3, g₂) h)).sum := by
  decide +kernel

/-- The Gram table of the side `x ⊗ conj L` on the row `g₁ = 4` (fixed certificate,
`decide +kernel`). -/
theorem pzTwo_gram_four : ∀ g₂ h, pzTwo (4, g₂) h =
    ((certP.filter (PairSquare.meets (4, g₂) h)).map (gramTerm (4, g₂) h)).sum := by
  decide +kernel

/-- The Gram table of the side `x ⊗ conj L`. -/
theorem pzTwo_gram : ∀ g h, pzTwo g h = (certP.map (gramTerm g h)).sum :=
  gram_of_filter certPData pzTwo fun g h =>
    forall_fin_five (P := fun g₁ => ∀ g₂ h, pzTwo (g₁, g₂) h =
      ((certP.filter (PairSquare.meets (g₁, g₂) h)).map (gramTerm (g₁, g₂) h)).sum)
      pzTwo_gram_zero pzTwo_gram_one pzTwo_gram_two pzTwo_gram_three pzTwo_gram_four g.1 g.2 h

/-- The Gram table of the side `x ⊗ L` on the row `g₁ = 0` (fixed certificate,
`decide +kernel`). -/
theorem nzTwo_gram_zero : ∀ g₂ h, nzTwo (0, g₂) h =
    ((certN.filter (PairSquare.meets (0, g₂) h)).map (gramTerm (0, g₂) h)).sum := by
  decide +kernel

/-- The Gram table of the side `x ⊗ L` on the row `g₁ = 1` (fixed certificate,
`decide +kernel`). -/
theorem nzTwo_gram_one : ∀ g₂ h, nzTwo (1, g₂) h =
    ((certN.filter (PairSquare.meets (1, g₂) h)).map (gramTerm (1, g₂) h)).sum := by
  decide +kernel

/-- The Gram table of the side `x ⊗ L` on the row `g₁ = 2` (fixed certificate,
`decide +kernel`). -/
theorem nzTwo_gram_two : ∀ g₂ h, nzTwo (2, g₂) h =
    ((certN.filter (PairSquare.meets (2, g₂) h)).map (gramTerm (2, g₂) h)).sum := by
  decide +kernel

/-- The Gram table of the side `x ⊗ L` on the row `g₁ = 3` (fixed certificate,
`decide +kernel`). -/
theorem nzTwo_gram_three : ∀ g₂ h, nzTwo (3, g₂) h =
    ((certN.filter (PairSquare.meets (3, g₂) h)).map (gramTerm (3, g₂) h)).sum := by
  decide +kernel

/-- The Gram table of the side `x ⊗ L` on the row `g₁ = 4` (fixed certificate,
`decide +kernel`). -/
theorem nzTwo_gram_four : ∀ g₂ h, nzTwo (4, g₂) h =
    ((certN.filter (PairSquare.meets (4, g₂) h)).map (gramTerm (4, g₂) h)).sum := by
  decide +kernel

/-- The Gram table of the side `x ⊗ L`. -/
theorem nzTwo_gram : ∀ g h, nzTwo g h = (certN.map (gramTerm g h)).sum :=
  gram_of_filter certNData nzTwo fun g h =>
    forall_fin_five (P := fun g₁ => ∀ g₂ h, nzTwo (g₁, g₂) h =
      ((certN.filter (PairSquare.meets (g₁, g₂) h)).map (gramTerm (g₁, g₂) h)).sum)
      nzTwo_gram_zero nzTwo_gram_one nzTwo_gram_two nzTwo_gram_three nzTwo_gram_four g.1 g.2 h

end HalfErasure

end DepolarizingThreshold
