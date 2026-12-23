import RotaBinary.ChowDescent
import RotaBinary.ColumnKernel

/-!
# A satisfiability witness for Chow's `C(k)`: rank two, two bases

`chowAt_two_two : ChowAt 2 2` is the satisfiability witness of the subject of
`vectorStatementAt_of_chowAt` (`2 ≤ k ≤ n`, here `k = n = 2`).

Proof (structural, no listing of labellings). Let the two bases be `{p, q}` and `{s, t}`; over
`𝔽₂` two vectors are independent iff both are nonzero and they differ.

* If some prescribed row `I r` contains a whole basis `{p, q}`, the rows of the grid are the two
  bases (row `r` is `{p, q}`, the other row is `{s, t}`; a third element of `I r` is excluded by
  `#I r ≤ 2`), and the columns are a cross matching `{p, s'}, {q, t'}` with `φ p ≠ φ s'` and
  `φ q ≠ φ t'`: of the two cross matchings at least one has this property, because a failure of
  both forces `φ p = φ q` or `φ s = φ t`.
* Otherwise the columns are the two bases themselves and the rows are transversals: on each basis
  the row labels `a, a + 1` are forced by at most one prescription each, which never conflict.
-/

set_option autoImplicit false

namespace RotaBinary

open Finset

/-- Two nonzero distinct vectors over `𝔽₂` are linearly independent. -/
theorem linearIndepOn_pair_zmod_two {E : Type} (φ : E → Fin 2 → ZMod 2) {u w : E} (huw : u ≠ w)
    (hu : φ u ≠ 0) (hw : φ w ≠ 0) (hne : φ u ≠ φ w) : LinearIndepOn (ZMod 2) φ {u, w} := by
  rw [linearIndepOn_pair_iff φ huw hu]
  intro c
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul]
    exact fun h => hw h.symm
  · rw [zmod_two_eq_one_of_ne_zero c hc, one_smul]
    exact hne

/-- In `Fin 2` two different elements differ by one. -/
theorem fin_two_eq_add_one_of_ne {a b : Fin 2} (h : a ≠ b) : a = b + 1 := by
  fin_cases a <;> fin_cases b <;> simp_all

/-- In `Fin 2` adding one twice is the identity. -/
theorem fin_two_add_one_add_one (a : Fin 2) : a + 1 + 1 = a := by
  fin_cases a <;> rfl

/-- In `Fin 2` adding one moves. -/
theorem fin_two_add_one_ne (a : Fin 2) : a + 1 ≠ a := by
  fin_cases a <;> simp

/-- In `Fin 2` every element is `a` or `a + 1`. -/
theorem fin_two_eq_or_eq_add_one (a b : Fin 2) : b = a ∨ b = a + 1 := by
  by_cases h : b = a
  · exact Or.inl h
  · exact Or.inr (fin_two_eq_add_one_of_ne h)

/-- A row label for a basis `{p, q}` used as a transversal: `p` goes to row `a`, `q` to row
`a + 1`, compatible with the prescriptions `o₁` of `p` and `o₂` of `q` unless both name the same
row. -/
theorem exists_fin_two_label (o₁ o₂ : Option (Fin 2)) (h : ¬∃ r, o₁ = some r ∧ o₂ = some r) :
    ∃ a : Fin 2, (∀ r, o₁ = some r → a = r) ∧ ∀ r, o₂ = some r → a + 1 = r := by
  rcases o₁ with _ | r₁ <;> rcases o₂ with _ | r₂
  · exact ⟨0, by simp, by simp⟩
  · exact ⟨r₂ + 1, by simp, by rintro r ⟨⟩; exact fin_two_add_one_add_one r₂⟩
  · exact ⟨r₁, by rintro r ⟨⟩; rfl, by simp⟩
  · have hne : r₂ ≠ r₁ := fun he => h ⟨r₁, rfl, by rw [he]⟩
    exact ⟨r₁, by rintro r ⟨⟩; rfl, by rintro r ⟨⟩; exact (fin_two_eq_add_one_of_ne hne).symm⟩

/-- A prescribed row with two elements excludes a third. -/
theorem row_ne_of_pair {E : Type} [Fintype E] (row : E → Option (Fin 2))
    (hrowc : ∀ r, #{x | row x = some r} ≤ 2) {p q s : E} (hpq : p ≠ q) (hps : p ≠ s)
    (hqs : q ≠ s) {r : Fin 2} (hp : row p = some r) (hq : row q = some r) : row s ≠ some r := by
  classical
  intro hs
  have h3 : ({p, q, s} : Finset E) ⊆ ({x | row x = some r} : Finset E) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simpa
  have hc : #({p, q, s} : Finset E) = 3 := card_eq_three.2 ⟨p, q, s, hpq, hps, hqs, rfl⟩
  have := (card_le_card h3).trans (hrowc r)
  omega

/-- **Case 1: the rows are the two bases.** Row `r` is `{p, q}` (both prescribed to `r`), the
other row is `{s, t}`; the columns are a cross matching with different labels in each column. -/
theorem chow_two_two_rows_bases {E ι : Type} [Fintype E]
    (φ : E → Fin 2 → ZMod 2) (β : E → ι) (row : E → Option (Fin 2))
    (hrowc : ∀ r, #{x | row x = some r} ≤ 2) {l0 l1 : ι} (hl : l0 ≠ l1)
    (hcov : ∀ l, l = l0 ∨ l = l1) {p q s t : E} (hp : β p = l0) (hq : β q = l0)
    (hs : β s = l1) (ht : β t = l1) (hpq : p ≠ q) (hst : s ≠ t)
    (hc0 : ∀ x, β x = l0 → x = p ∨ x = q) (hc1 : ∀ x, β x = l1 → x = s ∨ x = t)
    (hφ0 : LinearIndepOn (ZMod 2) φ {x | β x = l0})
    (hφ1 : LinearIndepOn (ZMod 2) φ {x | β x = l1}) {r : Fin 2} (hpr : row p = some r)
    (hqr : row q = some r) :
    ∃ (R : E → Fin 2) (C : E → ι),
      (∀ x r, row x = some r → R x = r) ∧
      Function.Bijective (fun x => (R x, C x)) ∧
      ∀ l, LinearIndepOn (ZMod 2) φ {x | C x = l} := by
  classical
  have hφpq : φ p ≠ φ q := fun h => hpq (hφ0.injOn hp hq h)
  have hφst : φ s ≠ φ t := fun h => hst (hφ1.injOn hs ht h)
  -- of the two cross matchings `{p s, q t}`, `{p t, q s}` one separates the labels
  obtain ⟨s', t', hs't', hs', ht', hc1', hps', hqt'⟩ : ∃ s' t' : E, s' ≠ t' ∧ β s' = l1 ∧
      β t' = l1 ∧ (∀ x, β x = l1 → x = s' ∨ x = t') ∧ φ p ≠ φ s' ∧ φ q ≠ φ t' := by
    by_cases h1 : φ p = φ s ∨ φ q = φ t
    · refine ⟨t, s, hst.symm, ht, hs, fun x hx => (hc1 x hx).symm, fun hpt => ?_,
        fun hqs => ?_⟩
      · rcases h1 with h1 | h1
        · exact hφst (h1.symm.trans hpt)
        · exact hφpq (hpt.trans h1.symm)
      · rcases h1 with h1 | h1
        · exact hφpq (h1.trans hqs.symm)
        · exact hφst (hqs.symm.trans h1)
    · have h1 := not_or.1 h1
      exact ⟨s, t, hst, hs, ht, hc1, h1.1, h1.2⟩
  have hne : ∀ {x y : E}, β x = l0 → β y = l1 → x ≠ y := fun hx hy h => hl (by rw [← hx, h, hy])
  have hrs : row s' ≠ some r := row_ne_of_pair row hrowc hpq (hne hp hs') (hne hq hs') hpr hqr
  have hrt : row t' ≠ some r := row_ne_of_pair row hrowc hpq (hne hp ht') (hne hq ht') hpr hqr
  have hr1 : r + 1 ≠ r := fin_two_add_one_ne r
  obtain ⟨R, hR⟩ : ∃ R : E → Fin 2, ∀ x, R x = if β x = l0 then r else r + 1 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : E → ι, ∀ x,
      C x = if β x = l0 then (if x = p then l0 else l1) else (if x = s' then l0 else l1) :=
    ⟨_, fun _ => rfl⟩
  have hRp : R p = r := by rw [hR, if_pos hp]
  have hRq : R q = r := by rw [hR, if_pos hq]
  have hRs : R s' = r + 1 := by rw [hR, if_neg (by rw [hs']; exact hl.symm)]
  have hRt : R t' = r + 1 := by rw [hR, if_neg (by rw [ht']; exact hl.symm)]
  have hCp : C p = l0 := by rw [hC, if_pos hp, if_pos rfl]
  have hCq : C q = l1 := by rw [hC, if_pos hq, if_neg hpq.symm]
  have hCs : C s' = l0 := by rw [hC, if_neg (by rw [hs']; exact hl.symm), if_pos rfl]
  have hCt : C t' = l1 := by rw [hC, if_neg (by rw [ht']; exact hl.symm), if_neg hs't'.symm]
  have cover : ∀ z, z = p ∨ z = q ∨ z = s' ∨ z = t' := fun z => by
    rcases hcov (β z) with h | h
    · rcases hc0 z h with h' | h' <;> simp [h']
    · rcases hc1' z h with h' | h' <;> simp [h']
  refine ⟨R, C, fun x r' hx => ?_, ?_, fun l => ?_⟩
  · rcases cover x with rfl | rfl | rfl | rfl
    · rw [hRp]; rw [hpr] at hx; exact Option.some.inj hx
    · rw [hRq]; rw [hqr] at hx; exact Option.some.inj hx
    · rw [hRs]; exact (fin_two_eq_add_one_of_ne fun h => hrs (by rw [← h]; exact hx)).symm
    · rw [hRt]; exact (fin_two_eq_add_one_of_ne fun h => hrt (by rw [← h]; exact hx)).symm
  · -- the inverse map of the grid
    let g : Fin 2 × ι → E := fun y =>
      if y.1 = r then (if y.2 = l0 then p else q) else (if y.2 = l0 then s' else t')
    have hli : Function.LeftInverse g fun x => (R x, C x) := by
      intro x
      rcases cover x with rfl | rfl | rfl | rfl
      · simp [g, hRp, hCp]
      · simp [g, hRq, hCq, hl.symm]
      · simp [g, hRs, hCs, hr1]
      · simp [g, hRt, hCt, hr1, hl.symm]
    have hri : Function.RightInverse g fun x => (R x, C x) := by
      rintro ⟨r', l⟩
      rcases fin_two_eq_or_eq_add_one r r' with h1 | h1 <;> rcases hcov l with h2 | h2 <;>
        rw [h1, h2]
      · simp [g, hRp, hCp]
      · simp [g, hRq, hCq, hl.symm]
      · simp [g, hRs, hCs, hr1]
      · simp [g, hRt, hCt, hr1, hl.symm]
    exact ⟨hli.injective, hri.surjective⟩
  · have hz : ∀ {x}, β x = l0 ∨ β x = l1 → φ x ≠ 0 := fun hx =>
      hx.elim (fun h => hφ0.ne_zero h) (fun h => hφ1.ne_zero h)
    rcases hcov l with h | h <;> rw [h]
    · refine (linearIndepOn_pair_zmod_two φ (hne hp hs') (hz (Or.inl hp)) (hz (Or.inr hs'))
        hps').mono fun x hx => ?_
      have hx : C x = l0 := hx
      rcases cover x with rfl | rfl | rfl | rfl
      · simp
      · exact absurd (hCq.symm.trans hx) hl.symm
      · simp
      · exact absurd (hCt.symm.trans hx) hl.symm
    · refine (linearIndepOn_pair_zmod_two φ (hne hq ht') (hz (Or.inl hq)) (hz (Or.inr ht'))
        hqt').mono fun x hx => ?_
      have hx : C x = l1 := hx
      rcases cover x with rfl | rfl | rfl | rfl
      · exact absurd (hCp.symm.trans hx) hl
      · simp
      · exact absurd (hCs.symm.trans hx) hl
      · simp

/-- **Case 2: the columns are the two bases.** No prescribed row contains a whole basis; the rows
are transversals, with row labels `a, a + 1` on `{p, q}` and `b, b + 1` on `{s, t}`. -/
theorem chow_two_two_transversal {E ι : Type} (φ : E → Fin 2 → ZMod 2) (β : E → ι)
    (row : E → Option (Fin 2)) {l0 l1 : ι} (hl : l0 ≠ l1) (hcov : ∀ l, l = l0 ∨ l = l1)
    {p q s t : E} (hp : β p = l0) (hq : β q = l0) (hs : β s = l1) (ht : β t = l1)
    (hpq : p ≠ q) (hst : s ≠ t)
    (hc0 : ∀ x, β x = l0 → x = p ∨ x = q) (hc1 : ∀ x, β x = l1 → x = s ∨ x = t)
    (hφ : ∀ l, LinearIndepOn (ZMod 2) φ {x | β x = l})
    (hP : ¬∃ r, row p = some r ∧ row q = some r) (hS : ¬∃ r, row s = some r ∧ row t = some r) :
    ∃ (R : E → Fin 2) (C : E → ι),
      (∀ x r, row x = some r → R x = r) ∧
      Function.Bijective (fun x => (R x, C x)) ∧
      ∀ l, LinearIndepOn (ZMod 2) φ {x | C x = l} := by
  classical
  obtain ⟨a, ha1, ha2⟩ := exists_fin_two_label (row p) (row q) hP
  obtain ⟨b, hb1, hb2⟩ := exists_fin_two_label (row s) (row t) hS
  obtain ⟨R, hR⟩ : ∃ R : E → Fin 2, ∀ x,
      R x = if β x = l0 then (if x = p then a else a + 1) else (if x = s then b else b + 1) :=
    ⟨_, fun _ => rfl⟩
  have hRp : R p = a := by rw [hR, if_pos hp, if_pos rfl]
  have hRq : R q = a + 1 := by rw [hR, if_pos hq, if_neg hpq.symm]
  have hRs : R s = b := by rw [hR, if_neg (by rw [hs]; exact hl.symm), if_pos rfl]
  have hRt : R t = b + 1 := by rw [hR, if_neg (by rw [ht]; exact hl.symm), if_neg hst.symm]
  have cover : ∀ z, z = p ∨ z = q ∨ z = s ∨ z = t := fun z => by
    rcases hcov (β z) with h | h
    · rcases hc0 z h with h' | h' <;> simp [h']
    · rcases hc1 z h with h' | h' <;> simp [h']
  refine ⟨R, β, fun x r' hx => ?_, ?_, hφ⟩
  · rcases cover x with h | h | h | h <;> rw [h] at hx ⊢
    · rw [hRp]; exact ha1 r' hx
    · rw [hRq]; exact ha2 r' hx
    · rw [hRs]; exact hb1 r' hx
    · rw [hRt]; exact hb2 r' hx
  · let g : Fin 2 × ι → E := fun y =>
      if y.2 = l0 then (if y.1 = a then p else q) else (if y.1 = b then s else t)
    have hli : Function.LeftInverse g fun x => (R x, β x) := by
      intro x
      rcases cover x with h | h | h | h <;> rw [h]
      · simp [g, hRp, hp]
      · simp [g, hRq, hq]
      · simp [g, hRs, hs, hl.symm]
      · simp [g, hRt, ht, hl.symm]
    have hri : Function.RightInverse g fun x => (R x, β x) := by
      rintro ⟨r', l⟩
      rcases hcov l with h2 | h2 <;> rw [h2]
      · rcases fin_two_eq_or_eq_add_one a r' with h1 | h1 <;> rw [h1]
        · simp [g, hRp, hp]
        · simp [g, hRq, hq]
      · rcases fin_two_eq_or_eq_add_one b r' with h1 | h1 <;> rw [h1]
        · simp [g, hRs, hs, hl.symm]
        · simp [g, hRt, ht, hl.symm]
    exact ⟨hli.injective, hri.surjective⟩

/-- **Satisfiability witness of the subject `ChowAt`**: Chow's `C(2)` holds at rank `2` over
`𝔽₂` (two bases of `𝔽₂²`, two disjoint independent prescribed rows of size at most two). -/
theorem chowAt_two_two : ChowAt 2 2 := by
  intro E ι _ _ _ _ hι φ β hβ row hrowc _
  classical
  let e : ι ≃ Fin 2 := Fintype.equivFinOfCardEq hι
  obtain ⟨l0, hl0⟩ : ∃ l, e l = 0 := ⟨e.symm 0, by simp⟩
  obtain ⟨l1, hl1⟩ : ∃ l, e l = 1 := ⟨e.symm 1, by simp⟩
  have hl : l0 ≠ l1 := fun h => by
    rw [h, hl1] at hl0
    exact absurd hl0 (by simp)
  have hcov : ∀ l, l = l0 ∨ l = l1 := fun l => by
    rcases fin_two_eq_or_eq_add_one 0 (e l) with h | h
    · exact Or.inl (e.injective (h.trans hl0.symm))
    · exact Or.inr (e.injective (h.trans hl1.symm))
  obtain ⟨p, q, hpq, hB0⟩ := card_eq_two.1 (hβ l0).1
  obtain ⟨s, t, hst, hB1⟩ := card_eq_two.1 (hβ l1).1
  have hmem : ∀ l x, x ∈ ({x | β x = l} : Finset E) ↔ β x = l := fun l x => by simp
  have hp : β p = l0 := (hmem l0 p).1 (by rw [hB0]; simp)
  have hq : β q = l0 := (hmem l0 q).1 (by rw [hB0]; simp)
  have hs : β s = l1 := (hmem l1 s).1 (by rw [hB1]; simp)
  have ht : β t = l1 := (hmem l1 t).1 (by rw [hB1]; simp)
  have hc0 : ∀ x, β x = l0 → x = p ∨ x = q := fun x hx => by
    have := (hmem l0 x).2 hx
    rw [hB0] at this
    simpa using this
  have hc1 : ∀ x, β x = l1 → x = s ∨ x = t := fun x hx => by
    have := (hmem l1 x).2 hx
    rw [hB1] at this
    simpa using this
  by_cases hP : ∃ r, row p = some r ∧ row q = some r
  · obtain ⟨r, hpr, hqr⟩ := hP
    exact chow_two_two_rows_bases φ β row hrowc hl hcov hp hq hs ht hpq hst hc0 hc1 (hβ l0).2
      (hβ l1).2 hpr hqr
  by_cases hS : ∃ r, row s = some r ∧ row t = some r
  · obtain ⟨r, hsr, htr⟩ := hS
    exact chow_two_two_rows_bases φ β row hrowc hl.symm (fun l => (hcov l).symm) hs ht hp hq hst
      hpq hc1 hc0 (hβ l1).2 (hβ l0).2 hsr htr
  exact chow_two_two_transversal φ β row hl hcov hp hq hs ht hpq hst hc0 hc1 (fun l => (hβ l).2)
    hP hS

end RotaBinary
