import RotaBinary.LightRestLaw

/-!
# Admissible occupied flats for fewer bases than the dimension

For `m` bases of `𝔽₂ᴺ` with `3 ≤ m < N` some row has a codimension-two flat that holds a vector of
another row and carries an admissible pair (`AdmissibleOccupied`). The frame of `R2' n`, that is
`n` bases of `𝔽₂ⁿ⁺¹`, is the case `m = n`, `N = n + 1`.

The law is a count of ones functionals against the coordinate forms of one pivot row.

* `flatForm_cases`: a nonzero form vanishing on the flat `F_ab` of a row is the coordinate form
  `a`, the coordinate form `b`, or their sum.
* `onesF_coord_of_not_admissibleAt`: at a flat `F_ab` with no admissible pair, if the coordinate
  form `a` is no ones functional, then the coordinate form `b` and the sum of the two coordinate
  forms are ones functionals (two distinct ones functionals vanish on such a flat).
* `admissibleOccupied_of_shared`: two rows sharing a vector give an admissible occupied flat. In
  the coordinates of one of them the shared vector has a zero at every index but one, so all but
  one of those coordinate forms are ones functionals of the other rows: `N - 2 ≤ m - 2`.
* **`admissibleOccupied_of_lt`** (every `3 ≤ m < N`): with no shared vector, a coordinate form `c`
  of the pivot row that is no ones functional meets a vector of another row with zeros `c` and
  `d`; then the coordinate form `d` and the sum of the forms `c` and `d` are ones functionals.
  Sending each index `c` to a row with the ones functional so obtained is injective, so `N ≤ m`.
* `admissibleOccupied_succ`: the frame of `R2' n` for `n ≥ 3`; `admissibleOccupied_of_five_le`
  states it for `n ≥ 5`.

The law tells `𝔽₂` from `𝔽₄` through the ones functional (a nonzero value is `1`).

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Finset

/-- A nonzero form vanishing on the flat `F_ab` of a row is the coordinate form `a`, the
coordinate form `b`, or their sum. -/
theorem flatForm_cases {N : ℕ} (v : Fin N → Fin N → ZMod 2) (hv : LinearIndependent (ZMod 2) v)
    {a b : Fin N} (hab : a ≠ b) {φ : Module.Dual (ZMod 2) (Fin N → ZMod 2)}
    (hφ : FlatForm v a b φ) (h0 : φ ≠ 0) :
    φ = (rowBasis v hv).coord a ∨ φ = (rowBasis v hv).coord b ∨
      φ = (rowBasis v hv).coord a + (rowBasis v hv).coord b := by
  have key : ∀ x y : ZMod 2, φ (v a) = x → φ (v b) = y →
      φ = x • (rowBasis v hv).coord a + y • (rowBasis v hv).coord b := by
    intro x y hx hy
    refine dual_eq_of_row v hv _ _ fun k => ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, coord_row, smul_eq_mul]
    by_cases hka : k = a
    · rw [hka]
      simp [hx, hab]
    · by_cases hkb : k = b
      · rw [hkb]
        simp [hy, Ne.symm hab]
      · simp [hka, hkb, hφ k hka hkb]
  rcases zmod_two_zero_or_one (φ (v a)) with ha | ha <;>
    rcases zmod_two_zero_or_one (φ (v b)) with hb | hb
  · exact absurd (by simpa using key 0 0 ha hb) h0
  · exact Or.inr (Or.inl (by simpa using key 0 1 ha hb))
  · exact Or.inl (by simpa using key 1 0 ha hb)
  · exact Or.inr (Or.inr (by simpa using key 1 1 ha hb))

/-- At a flat `F_ab` of the row `i` with no admissible pair, if the coordinate form `a` of the row
`i` is no ones functional, then the coordinate form `b` and the sum of the two coordinate forms
are ones functionals. -/
theorem onesF_coord_of_not_admissibleAt {N m : ℕ} (A : Fin m → Fin N → Fin N → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (i : Fin m) {a b : Fin N} (hab : a ≠ b)
    (h : ¬ AdmissibleAt A i a b)
    (ha : ∀ p, onesF (A p) (hA p) ≠ (rowBasis (A i) (hA i)).coord a) :
    (∃ p, onesF (A p) (hA p) = (rowBasis (A i) (hA i)).coord b) ∧
      ∃ q, onesF (A q) (hA q) =
        (rowBasis (A i) (hA i)).coord a + (rowBasis (A i) (hA i)).coord b := by
  obtain ⟨p, q, fp, fq, hpq⟩ := exists_two_of_not_admissible A hA i a b hab h
  have cp := flatForm_cases (A i) (hA i) hab fp (onesF_ne_zero (A p) (hA p) a)
  have cq := flatForm_cases (A i) (hA i) hab fq (onesF_ne_zero (A q) (hA q) a)
  rcases cp with ep | ep | ep
  · exact absurd ep (ha p)
  · rcases cq with eq | eq | eq
    · exact absurd eq (ha q)
    · exact absurd (ep.trans eq.symm) hpq
    · exact ⟨⟨p, ep⟩, q, eq⟩
  · rcases cq with eq | eq | eq
    · exact absurd eq (ha q)
    · exact ⟨⟨q, eq⟩, p, ep⟩
    · exact absurd (ep.trans eq.symm) hpq

/-- Two distinct rows sharing a vector give an admissible occupied flat when there are fewer rows
than the dimension. -/
theorem admissibleOccupied_of_shared {N m : ℕ} (A : Fin m → Fin N → Fin N → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (hmN : m < N) {j j' : Fin m} (hjj : j' ≠ j)
    {k k' : Fin N} (hx : A j' k' = A j k) : AdmissibleOccupied A := by
  classical
  by_contra hno
  -- every flat `F_ab (A j)` with `a, b ≠ k` holds the shared vector
  have nadm : ∀ a b, a ≠ b → a ≠ k → b ≠ k → ¬ AdmissibleAt A j a b := by
    intro a b hab hak hbk hadm
    refine hno ⟨j, j', hjj, k', a, b, hab, ?_, hadm⟩
    rw [hx]
    exact Submodule.subset_span ⟨k, ⟨fun h => hak h.symm, fun h => hbk h.symm⟩, rfl⟩
  -- at most one index `a ≠ k` has a coordinate form that is no ones functional
  have one : ∀ a b, a ≠ k → b ≠ k →
      (¬ ∃ p, onesF (A p) (hA p) = (rowBasis (A j) (hA j)).coord a) →
      (¬ ∃ p, onesF (A p) (hA p) = (rowBasis (A j) (hA j)).coord b) → a = b := by
    intro a b hak hbk ha hb
    by_contra hab
    exact hb (onesF_coord_of_not_admissibleAt A hA j hab (nadm a b hab hak hbk)
      fun p hp => ha ⟨p, hp⟩).1
  have hch : ∀ a, ∃ p : Fin m, (∃ p', onesF (A p') (hA p') = (rowBasis (A j) (hA j)).coord a) →
      onesF (A p) (hA p) = (rowBasis (A j) (hA j)).coord a := by
    intro a
    by_cases h : ∃ p', onesF (A p') (hA p') = (rowBasis (A j) (hA j)).coord a
    · obtain ⟨p, hp⟩ := h
      exact ⟨p, fun _ => hp⟩
    · exact ⟨j, fun h' => absurd h' h⟩
  choose f hf using hch
  set s : Finset (Fin N) := univ.erase k with hs
  set good := s.filter fun a => ∃ p, onesF (A p) (hA p) = (rowBasis (A j) (hA j)).coord a
    with hgood
  set bad := s.filter fun a => ¬ ∃ p, onesF (A p) (hA p) = (rowBasis (A j) (hA j)).coord a
    with hbad
  have hsplit : good.card + bad.card = s.card := card_filter_add_card_filter_not _
  have hbad1 : bad.card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    obtain ⟨has, ha'⟩ := mem_filter.1 ha
    obtain ⟨hbs, hb'⟩ := mem_filter.1 hb
    exact one a b (ne_of_mem_erase has) (ne_of_mem_erase hbs) ha' hb'
  have hscard : s.card = N - 1 := by
    rw [hs, card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
  set P : Finset (Fin m) := (univ.erase j).erase j' with hP
  have hPcard : P.card = m - 2 := by
    rw [hP, card_erase_of_mem (mem_erase.2 ⟨hjj, mem_univ j'⟩), card_erase_of_mem (mem_univ j),
      card_univ, Fintype.card_fin]
    omega
  have hmaps : Set.MapsTo f good P := by
    intro a ha
    obtain ⟨has, hR⟩ := mem_filter.1 (mem_coe.1 ha)
    have hak : a ≠ k := ne_of_mem_erase has
    have e := hf a hR
    have ev := congrArg (fun φ => φ (A j k)) e
    simp only [coord_row, if_neg (Ne.symm hak)] at ev
    refine mem_coe.2 (mem_erase.2 ⟨fun h => ?_, mem_erase.2 ⟨fun h => ?_, mem_univ _⟩⟩)
    · rw [h, ← hx, onesF_row] at ev
      exact one_ne_zero ev
    · rw [h, onesF_row] at ev
      exact one_ne_zero ev
  have hinj : Set.InjOn f good := by
    intro a ha a' ha' hfa
    obtain ⟨-, hR⟩ := mem_filter.1 (mem_coe.1 ha)
    obtain ⟨-, hR'⟩ := mem_filter.1 (mem_coe.1 ha')
    have e1 := hf a hR
    have e2 := hf a' hR'
    rw [hfa] at e1
    have ev := congrArg (fun φ => φ (A j a)) (e1.symm.trans e2)
    by_contra hne
    simp only [coord_row] at ev
    simp [hne] at ev
  have hle := card_le_card_of_injOn f hmaps hinj
  have hm2 : 2 ≤ m := by
    have h1 := j.isLt
    have h2 := j'.isLt
    have h3 : (j' : ℕ) ≠ j := fun h => hjj (Fin.ext h)
    omega
  omega

/-- **Admissible occupied flats for fewer bases than the dimension.** Every frame of `m` bases of
`𝔽₂ᴺ` with `3 ≤ m < N` has an occupied flat with an admissible pair. -/
theorem admissibleOccupied_of_lt {N m : ℕ} (A : Fin m → Fin N → Fin N → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (hm : 3 ≤ m) (hmN : m < N) :
    AdmissibleOccupied A := by
  classical
  by_contra hno
  set i : Fin m := ⟨0, by omega⟩ with hi
  set j1 : Fin m := ⟨1, by omega⟩ with hj1
  set j2 : Fin m := ⟨2, by omega⟩ with hj2
  have h1 : j1 ≠ i := by simp [hi, hj1, Fin.ext_iff]
  have h2 : j2 ≠ i := by simp [hi, hj2, Fin.ext_iff]
  have h12 : j2 ≠ j1 := by simp [hj1, hj2, Fin.ext_iff]
  -- a coordinate form that is no ones functional has a zero in every row
  have zero_at : ∀ c, (∀ p, onesF (A p) (hA p) ≠ (rowBasis (A i) (hA i)).coord c) →
      ∀ j : Fin m, ∃ k, rowCoord (A i) (hA i) (A j k) c = 0 := by
    intro c hc j
    by_contra hk
    push Not at hk
    refine hc j (eq_onesF_of_ne_zero (A j) (hA j) _ fun k => ?_).symm
    rw [Module.Basis.coord_apply]
    exact hk k
  -- a coordinate form that is no ones functional sits beside one that is
  have pair : ∀ c, (∀ p, onesF (A p) (hA p) ≠ (rowBasis (A i) (hA i)).coord c) →
      ∃ d, d ≠ c ∧ (∃ p, onesF (A p) (hA p) = (rowBasis (A i) (hA i)).coord d) ∧
        ∃ q, onesF (A q) (hA q) =
          (rowBasis (A i) (hA i)).coord c + (rowBasis (A i) (hA i)).coord d := by
    intro c hc
    have second : ∀ j, j ≠ i → ∀ k, rowCoord (A i) (hA i) (A j k) c = 0 →
        (∃ d, d ≠ c ∧ rowCoord (A i) (hA i) (A j k) d = 0) →
        ∃ d, d ≠ c ∧ (∃ p, onesF (A p) (hA p) = (rowBasis (A i) (hA i)).coord d) ∧
          ∃ q, onesF (A q) (hA q) =
            (rowBasis (A i) (hA i)).coord c + (rowBasis (A i) (hA i)).coord d := by
      rintro j hj k hk ⟨d, hdc, hd⟩
      have hmem := mem_span_of_two_zero (A i) (hA i) (A j k) c d hk hd
      have hnadm : ¬ AdmissibleAt A i c d := fun hadm =>
        hno ⟨i, j, hj, k, c, d, Ne.symm hdc, hmem, hadm⟩
      obtain ⟨hb, hsum⟩ := onesF_coord_of_not_admissibleAt A hA i (Ne.symm hdc) hnadm hc
      exact ⟨d, hdc, hb, hsum⟩
    obtain ⟨k1, hk1⟩ := zero_at c hc j1
    obtain ⟨k2, hk2⟩ := zero_at c hc j2
    by_cases e1 : ∃ d, d ≠ c ∧ rowCoord (A i) (hA i) (A j1 k1) d = 0
    · exact second j1 h1 k1 hk1 e1
    by_cases e2 : ∃ d, d ≠ c ∧ rowCoord (A i) (hA i) (A j2 k2) d = 0
    · exact second j2 h2 k2 hk2 e2
    exfalso
    push Not at e1 e2
    have hx : A j2 k2 = A j1 k1 := by
      apply rowCoord_injective (A i) (hA i)
      funext d
      by_cases hdc : d = c
      · rw [hdc, hk1, hk2]
      · rw [(zmod_two_zero_or_one _).resolve_left (e1 d hdc),
          (zmod_two_zero_or_one _).resolve_left (e2 d hdc)]
    exact hno (admissibleOccupied_of_shared A hA hmN h12 hx)
  -- every index receives a ones functional, `coord c` or `coord c + coord d`
  have hch : ∀ c, ∃ p : Fin m,
      ((∃ p', onesF (A p') (hA p') = (rowBasis (A i) (hA i)).coord c) →
        onesF (A p) (hA p) = (rowBasis (A i) (hA i)).coord c) ∧
      ((¬ ∃ p', onesF (A p') (hA p') = (rowBasis (A i) (hA i)).coord c) →
        ∃ d, d ≠ c ∧ (∃ p', onesF (A p') (hA p') = (rowBasis (A i) (hA i)).coord d) ∧
          onesF (A p) (hA p) =
            (rowBasis (A i) (hA i)).coord c + (rowBasis (A i) (hA i)).coord d) := by
    intro c
    by_cases hc : ∃ p', onesF (A p') (hA p') = (rowBasis (A i) (hA i)).coord c
    · obtain ⟨p, hp⟩ := hc
      exact ⟨p, fun _ => hp, fun h => absurd ⟨p, hp⟩ h⟩
    · obtain ⟨d, hdc, hd, q, hq⟩ := pair c fun p hp => hc ⟨p, hp⟩
      exact ⟨q, fun h => absurd h hc, fun _ => ⟨d, hdc, hd, hq⟩⟩
  choose f hf using hch
  have hinj : Function.Injective f := by
    intro c c' hcc
    by_contra hne
    have e : onesF (A (f c)) (hA (f c)) = onesF (A (f c')) (hA (f c')) := by rw [hcc]
    by_cases hc : ∃ p', onesF (A p') (hA p') = (rowBasis (A i) (hA i)).coord c <;>
      by_cases hc' : ∃ p', onesF (A p') (hA p') = (rowBasis (A i) (hA i)).coord c'
    · have ev := congrArg (fun φ => φ (A i c)) (((hf c).1 hc).symm.trans (e.trans ((hf c').1 hc')))
      simp only [coord_row] at ev
      simp [hne] at ev
    · obtain ⟨d', hd'c', -, hq'⟩ := (hf c').2 hc'
      have ev := congrArg (fun φ => φ (A i c')) (((hf c).1 hc).symm.trans (e.trans hq'))
      simp only [LinearMap.add_apply, coord_row] at ev
      simp [Ne.symm hne, Ne.symm hd'c'] at ev
    · obtain ⟨d, hdc, -, hq⟩ := (hf c).2 hc
      have ev := congrArg (fun φ => φ (A i c)) (hq.symm.trans (e.trans ((hf c').1 hc')))
      simp only [LinearMap.add_apply, coord_row] at ev
      simp [hne, Ne.symm hdc] at ev
    · obtain ⟨d, hdc, -, hq⟩ := (hf c).2 hc
      obtain ⟨d', -, hd', hq'⟩ := (hf c').2 hc'
      by_cases hcd : c = d'
      · rw [← hcd] at hd'
        exact hc hd'
      · have ev := congrArg (fun φ => φ (A i c)) (hq.symm.trans (e.trans hq'))
        simp only [LinearMap.add_apply, coord_row] at ev
        simp [hne, hcd, Ne.symm hdc] at ev
  have hle := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hle
  omega

/-- **The frame of `R2' n`.** For `n ≥ 3`, every `n` bases of `𝔽₂ⁿ⁺¹` have an occupied flat with
an admissible pair. -/
theorem admissibleOccupied_succ {n : ℕ} (hn : 3 ≤ n)
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) :
    AdmissibleOccupied A :=
  admissibleOccupied_of_lt A hA hn (Nat.lt_succ_self n)

/-- The admissible occupied flat for every `n ≥ 5`, the dimensions above
`exists_admissible_flat`. -/
theorem admissibleOccupied_of_five_le :
    ∀ n : ℕ, 5 ≤ n → ∀ A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2,
      (∀ i, LinearIndependent (ZMod 2) (A i)) → AdmissibleOccupied A :=
  fun _ hn A hA => admissibleOccupied_succ (by omega) A hA

end RotaBinary
