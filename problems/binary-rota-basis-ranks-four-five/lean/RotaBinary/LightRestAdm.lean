import RotaBinary.LightPivot

/-!
# Admissible occupied flats exist

* `onesF v hv`: the ones functional of an independent row `v`, the sum of its coordinates; it is
  `1` on every vector of the row (`onesF_row`) and it is the only form with no zero on the row
  (`eq_onesF_of_ne_zero`, the entry of `𝔽₂`: a nonzero value is `1`).
* `FlatForm v a b φ`: the form `φ` vanishes on the vectors of `v` other than `v a`, `v b`, that is
  on the codimension-two flat `F_ab` of the row `v`.
* `AdmissibleAt A i0 a b`: two distinct nonzero forms vanishing on `F_ab (A i0)` such that every
  row has two distinct vectors, one in each kernel (the X-columns of the block law).
* **`admissibleAt_of_unique`** (the admissibility lemma, every `N`, every number of rows): if all
  ones functionals of rows that vanish on the flat are equal, the flat is admissible. A pair
  `(φ0, φ1)` fails at a row only when the ones functional of that row is `φ0` or `φ1`
  (`exists_pair_of_ne_onesF`).
* **`admissible_of_three_zero`** (the two-flat lemma, four rows): a vector of row `j` with three
  zero coordinates `a, b, d` in the coordinates of row `i` makes `F_ab (A i)` or `F_ad (A i)`
  admissible. Both failing puts the ones functionals of the two rows other than `i, j` on both
  flats, so they vanish on four vectors of row `i` and are equal.
* `one_zero_of_even`: a vector of `𝔽₂⁵` with coordinate sum `0` and no three zeros has exactly one
  zero (its weight is even and at least three).
* `admissibleOccupied_of_three_zero`: the two-flat lemma with the occupancy of the flat it returns.

The law tells `𝔽₂` from `𝔽₄`: the ones functional is the only form avoiding a basis because every
nonzero scalar is `1`, and `one_zero_of_even` uses `1 + 1 = 0`.

## decide sites

None. The index fact `fin4_other` (four distinct rows of `Fin 4`) is closed by `omega` on the
values of the indices.
-/

set_option autoImplicit false

namespace RotaBinary

open Finset

/-- The ones functional of an independent row: the sum of its coordinate forms. -/
noncomputable def onesF {N : ℕ} (v : Fin N → Fin N → ZMod 2) (hv : LinearIndependent (ZMod 2) v) :
    Module.Dual (ZMod 2) (Fin N → ZMod 2) :=
  ∑ c, (rowBasis v hv).coord c

theorem onesF_apply {N : ℕ} (v : Fin N → Fin N → ZMod 2) (hv : LinearIndependent (ZMod 2) v)
    (x : Fin N → ZMod 2) : onesF v hv x = ∑ c, rowCoord v hv x c := by
  simp [onesF, rowCoord, LinearMap.sum_apply]

theorem onesF_row {N : ℕ} (v : Fin N → Fin N → ZMod 2) (hv : LinearIndependent (ZMod 2) v)
    (k : Fin N) : onesF v hv (v k) = 1 := by
  rw [onesF_apply, rowCoord_self]
  simp

/-- The coordinate form `a` of the row on the vector `v c`. -/
theorem coord_row {N : ℕ} (v : Fin N → Fin N → ZMod 2) (hv : LinearIndependent (ZMod 2) v)
    (a c : Fin N) : (rowBasis v hv).coord a (v c) = if c = a then 1 else 0 := by
  rw [Module.Basis.coord_apply, ← rowBasis_apply v hv c, Module.Basis.repr_self,
    Finsupp.single_apply]

/-- Two forms agreeing on an independent row are equal. -/
theorem dual_eq_of_row {N : ℕ} (v : Fin N → Fin N → ZMod 2) (hv : LinearIndependent (ZMod 2) v)
    (φ ψ : Module.Dual (ZMod 2) (Fin N → ZMod 2)) (h : ∀ k, φ (v k) = ψ (v k)) : φ = ψ :=
  (rowBasis v hv).ext fun k => by rw [rowBasis_apply]; exact h k

/-- A form with no zero on an independent row is its ones functional. -/
theorem eq_onesF_of_ne_zero {N : ℕ} (v : Fin N → Fin N → ZMod 2)
    (hv : LinearIndependent (ZMod 2) v) (φ : Module.Dual (ZMod 2) (Fin N → ZMod 2))
    (h : ∀ k, φ (v k) ≠ 0) : φ = onesF v hv :=
  dual_eq_of_row v hv _ _ fun k => by
    rw [onesF_row]
    exact (zmod_two_zero_or_one _).resolve_left (h k)

/-- **A pair of forms fails at a row only at its ones functional.** -/
theorem exists_pair_of_ne_onesF {N : ℕ} (v : Fin N → Fin N → ZMod 2)
    (hv : LinearIndependent (ZMod 2) v) (φ0 φ1 : Module.Dual (ZMod 2) (Fin N → ZMod 2))
    (h01 : φ0 ≠ φ1) (h0 : φ0 ≠ onesF v hv) (h1 : φ1 ≠ onesF v hv) :
    ∃ k k', k ≠ k' ∧ φ0 (v k) = 0 ∧ φ1 (v k') = 0 := by
  obtain ⟨k0, hk0⟩ : ∃ k, φ0 (v k) = 0 := by
    by_contra hc
    push Not at hc
    exact h0 (eq_onesF_of_ne_zero v hv φ0 hc)
  obtain ⟨k1, hk1⟩ : ∃ k, φ1 (v k) = 0 := by
    by_contra hc
    push Not at hc
    exact h1 (eq_onesF_of_ne_zero v hv φ1 hc)
  by_contra hno
  push Not at hno
  have e : k0 = k1 := by
    by_contra hne
    exact hno k0 k1 hne hk0 hk1
  subst e
  apply h01
  refine dual_eq_of_row v hv _ _ fun k => ?_
  by_cases hk : k = k0
  · subst hk
    rw [hk0, hk1]
  · have a0 : φ0 (v k) ≠ 0 := fun h => hno k k0 hk h hk1
    have a1 : φ1 (v k) ≠ 0 := hno k0 k (Ne.symm hk) hk0
    rw [(zmod_two_zero_or_one _).resolve_left a0, (zmod_two_zero_or_one _).resolve_left a1]

/-- The form `φ` vanishes on the codimension-two flat `F_ab` of the row `v`. -/
def FlatForm {N : ℕ} (v : Fin N → Fin N → ZMod 2) (a b : Fin N)
    (φ : Module.Dual (ZMod 2) (Fin N → ZMod 2)) : Prop :=
  ∀ c, c ≠ a → c ≠ b → φ (v c) = 0

theorem flatForm_add {N : ℕ} {v : Fin N → Fin N → ZMod 2} {a b : Fin N}
    {φ ψ : Module.Dual (ZMod 2) (Fin N → ZMod 2)} (hφ : FlatForm v a b φ)
    (hψ : FlatForm v a b ψ) : FlatForm v a b (φ + ψ) := fun c ha hb => by
  rw [LinearMap.add_apply, hφ c ha hb, hψ c ha hb, add_zero]

/-- A form vanishing on the spanning vectors vanishes on the flat. -/
theorem flatForm_mem {N : ℕ} {v : Fin N → Fin N → ZMod 2} {a b : Fin N}
    {φ : Module.Dual (ZMod 2) (Fin N → ZMod 2)} (hφ : FlatForm v a b φ) {x : Fin N → ZMod 2}
    (hx : x ∈ Submodule.span (ZMod 2) (v '' {c | c ≠ a ∧ c ≠ b})) : φ x = 0 := by
  have hle : Submodule.span (ZMod 2) (v '' {c | c ≠ a ∧ c ≠ b}) ≤ LinearMap.ker φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨c, ⟨hca, hcb⟩, rfl⟩
    exact hφ c hca hcb
  exact hle hx

/-- Two distinct nonzero forms vanishing on `F_ab (A i0)`, and every row has two distinct
vectors, one in each kernel. -/
def AdmissibleAt {N m : ℕ} (A : Fin m → Fin N → Fin N → ZMod 2) (i0 : Fin m) (a b : Fin N) :
    Prop :=
  ∃ φ0 φ1 : Module.Dual (ZMod 2) (Fin N → ZMod 2), φ0 ≠ 0 ∧ φ1 ≠ 0 ∧ φ0 ≠ φ1 ∧
    FlatForm (A i0) a b φ0 ∧ FlatForm (A i0) a b φ1 ∧
    ∀ i, ∃ k k', k ≠ k' ∧ φ0 (A i k) = 0 ∧ φ1 (A i k') = 0

theorem onesF_ne_zero {N : ℕ} (v : Fin N → Fin N → ZMod 2) (hv : LinearIndependent (ZMod 2) v)
    (k : Fin N) : onesF v hv ≠ 0 := fun h => by
  have h1 := onesF_row v hv k
  rw [h, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- **The admissibility lemma.** If the ones functionals of the rows that vanish on `F_ab (A i0)`
are all equal, the flat is admissible. -/
theorem admissibleAt_of_unique {N m : ℕ} (A : Fin m → Fin N → Fin N → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (i0 : Fin m) (a b : Fin N) (hab : a ≠ b)
    (H : ∀ i i', FlatForm (A i0) a b (onesF (A i) (hA i)) →
      FlatForm (A i0) a b (onesF (A i') (hA i')) → onesF (A i) (hA i) = onesF (A i') (hA i')) :
    AdmissibleAt A i0 a b := by
  set α := (rowBasis (A i0) (hA i0)).coord a with hα
  set β := (rowBasis (A i0) (hA i0)).coord b with hβ
  have hαa : α (A i0 a) = 1 := by rw [hα, coord_row]; simp
  have hαb : α (A i0 b) = 0 := by rw [hα, coord_row]; simp [Ne.symm hab]
  have hβa : β (A i0 a) = 0 := by rw [hβ, coord_row]; simp [hab]
  have hβb : β (A i0 b) = 1 := by rw [hβ, coord_row]; simp
  have fα : FlatForm (A i0) a b α := fun c hca _ => by rw [hα, coord_row]; simp [hca]
  have fβ : FlatForm (A i0) a b β := fun c _ hcb => by rw [hβ, coord_row]; simp [hcb]
  have α0 : α ≠ 0 := fun h => by rw [h, LinearMap.zero_apply] at hαa; exact zero_ne_one hαa
  have β0 : β ≠ 0 := fun h => by rw [h, LinearMap.zero_apply] at hβb; exact zero_ne_one hβb
  have αβ : α ≠ β := fun h => by rw [h, hβa] at hαa; exact zero_ne_one hαa
  have rows : ∀ φ0 φ1 : Module.Dual (ZMod 2) (Fin N → ZMod 2), φ0 ≠ φ1 →
      (∀ i, φ0 ≠ onesF (A i) (hA i)) → (∀ i, φ1 ≠ onesF (A i) (hA i)) →
      ∀ i, ∃ k k', k ≠ k' ∧ φ0 (A i k) = 0 ∧ φ1 (A i k') = 0 :=
    fun φ0 φ1 h01 h0 h1 i => exists_pair_of_ne_onesF (A i) (hA i) φ0 φ1 h01 (h0 i) (h1 i)
  by_cases hex : ∃ r, FlatForm (A i0) a b (onesF (A r) (hA r))
  · obtain ⟨r, hr⟩ := hex
    set l := onesF (A r) (hA r) with hl
    have l0 : l ≠ 0 := onesF_ne_zero (A r) (hA r) a
    obtain ⟨μ, hμf, hμ0, hμl⟩ : ∃ μ, FlatForm (A i0) a b μ ∧ μ ≠ 0 ∧ μ ≠ l := by
      by_cases hαl : α = l
      · exact ⟨β, fβ, β0, fun h => αβ (hαl.trans h.symm)⟩
      · exact ⟨α, fα, α0, hαl⟩
    have hsum0 : μ + l ≠ 0 := fun h => by
      apply hμl
      have h' : -l = μ := neg_eq_of_add_eq_zero_left h
      rw [← h']
      ext x
      simp [ZMod.neg_eq_self_mod_two]
    have hne : μ ≠ μ + l := fun h => l0 (add_left_cancel (h.symm.trans (add_zero μ).symm))
    refine ⟨μ, μ + l, hμ0, hsum0, hne, hμf, flatForm_add hμf hr, rows _ _ hne ?_ ?_⟩
    · intro i h
      have fi : FlatForm (A i0) a b (onesF (A i) (hA i)) := by rw [← h]; exact hμf
      exact hμl (h.trans (H i r fi hr))
    · intro i h
      have fi : FlatForm (A i0) a b (onesF (A i) (hA i)) := by
        rw [← h]; exact flatForm_add hμf hr
      apply hμ0
      have e : μ + l = 0 + l := by rw [zero_add]; exact h.trans (H i r fi hr)
      exact add_right_cancel e
  · push Not at hex
    refine ⟨α, β, α0, β0, αβ, fα, fβ, rows α β αβ ?_ ?_⟩
    · intro i h
      exact hex i (by rw [← h]; exact fα)
    · intro i h
      exact hex i (by rw [← h]; exact fβ)

/-- A flat of a row is not in the kernel of the ones functional of that row. -/
theorem not_flatForm_self {N : ℕ} (v : Fin N → Fin N → ZMod 2) (hv : LinearIndependent (ZMod 2) v)
    {a b d : Fin N} (hda : d ≠ a) (hdb : d ≠ b) : ¬ FlatForm v a b (onesF v hv) := fun h => by
  have h1 := onesF_row v hv d
  rw [h d hda hdb] at h1
  exact zero_ne_one h1

/-- An occupied flat is not in the kernel of the ones functional of the occupant's row. -/
theorem not_flatForm_of_mem {N : ℕ} {v w : Fin N → Fin N → ZMod 2}
    (hw : LinearIndependent (ZMod 2) w) {a b k : Fin N}
    (hk : w k ∈ Submodule.span (ZMod 2) (v '' {c | c ≠ a ∧ c ≠ b})) :
    ¬ FlatForm v a b (onesF w hw) := fun h => by
  have h1 := onesF_row w hw k
  rw [flatForm_mem h hk] at h1
  exact zero_ne_one h1

/-- A nonzero form vanishing on two flats `F_ab`, `F_ad` (`b ≠ d`) is the coordinate form `a`. -/
theorem eq_coord_of_two_flat {N : ℕ} (v : Fin N → Fin N → ZMod 2)
    (hv : LinearIndependent (ZMod 2) v) {a b d : Fin N} (hbd : b ≠ d)
    {φ : Module.Dual (ZMod 2) (Fin N → ZMod 2)} (hb : FlatForm v a b φ) (hd : FlatForm v a d φ)
    (h0 : φ ≠ 0) : φ = (rowBasis v hv).coord a := by
  have off : ∀ c, c ≠ a → φ (v c) = 0 := fun c hca => by
    by_cases hcb : c = b
    · subst hcb
      exact hd c hca hbd
    · exact hb c hca hcb
  have ha : φ (v a) = 1 := by
    refine (zmod_two_zero_or_one _).resolve_left fun h => h0 ?_
    refine dual_eq_of_row v hv _ _ fun c => ?_
    by_cases hca : c = a
    · subst hca
      rw [h, LinearMap.zero_apply]
    · rw [off c hca, LinearMap.zero_apply]
  refine dual_eq_of_row v hv _ _ fun c => ?_
  rw [coord_row]
  by_cases hca : c = a
  · subst hca
    simp [ha]
  · simp [hca, off c hca]

/-- Four distinct rows of `Fin 4`: a row other than `i`, `j` is `p` or `q`. -/
theorem fin4_other (i j p q r : Fin 4) (hji : j ≠ i) (hpq : p ≠ q) (hpi : p ≠ i) (hpj : p ≠ j)
    (hqi : q ≠ i) (hqj : q ≠ j) (hri : r ≠ i) (hrj : r ≠ j) : r = p ∨ r = q := by
  have := i.isLt
  have := j.isLt
  have := p.isLt
  have := q.isLt
  have := r.isLt
  simp only [ne_eq, Fin.ext_iff] at *
  omega

/-- The witnesses of a failing flat: two rows with distinct ones functionals vanishing on it. -/
theorem exists_two_of_not_admissible {N m : ℕ} (A : Fin m → Fin N → Fin N → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (i0 : Fin m) (a b : Fin N) (hab : a ≠ b)
    (h : ¬ AdmissibleAt A i0 a b) :
    ∃ p q, FlatForm (A i0) a b (onesF (A p) (hA p)) ∧ FlatForm (A i0) a b (onesF (A q) (hA q)) ∧
      onesF (A p) (hA p) ≠ onesF (A q) (hA q) := by
  by_contra hc
  push Not at hc
  exact h (admissibleAt_of_unique A hA i0 a b hab hc)

/-- **The two-flat lemma.** A vector of row `j` with zero coordinates `a, b, d` in the coordinates
of row `i` makes `F_ab (A i)` or `F_ad (A i)` admissible. -/
theorem admissible_of_three_zero {N : ℕ} (A : Fin 4 → Fin N → Fin N → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (i j : Fin 4) (hji : j ≠ i) (k a b d : Fin N)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (ha : rowCoord (A i) (hA i) (A j k) a = 0)
    (hb : rowCoord (A i) (hA i) (A j k) b = 0) (hd : rowCoord (A i) (hA i) (A j k) d = 0) :
    AdmissibleAt A i a b ∨ AdmissibleAt A i a d := by
  have memb := mem_span_of_two_zero (A i) (hA i) (A j k) a b ha hb
  have memd := mem_span_of_two_zero (A i) (hA i) (A j k) a d ha hd
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨p, q, fp, fq, hpq⟩ := exists_two_of_not_admissible A hA i a b hab h1
  obtain ⟨p', q', fp', fq', hpq'⟩ := exists_two_of_not_admissible A hA i a d had h2
  have rowi : ∀ r, FlatForm (A i) a b (onesF (A r) (hA r)) → r ≠ i := fun r hr hri => by
    subst hri
    exact not_flatForm_self (A r) (hA r) (Ne.symm had) (Ne.symm hbd) hr
  have rowi' : ∀ r, FlatForm (A i) a d (onesF (A r) (hA r)) → r ≠ i := fun r hr hri => by
    subst hri
    exact not_flatForm_self (A r) (hA r) (Ne.symm hab) hbd hr
  have rowj : ∀ r, FlatForm (A i) a b (onesF (A r) (hA r)) → r ≠ j := fun r hr hrj => by
    subst hrj
    exact not_flatForm_of_mem (hA r) memb hr
  have rowj' : ∀ r, FlatForm (A i) a d (onesF (A r) (hA r)) → r ≠ j := fun r hr hrj => by
    subst hrj
    exact not_flatForm_of_mem (hA r) memd hr
  have hpq0 : p ≠ q := fun h => hpq (by rw [h])
  have hpq0' : p' ≠ q' := fun h => hpq' (by rw [h])
  have both : FlatForm (A i) a d (onesF (A p) (hA p)) ∧
      FlatForm (A i) a d (onesF (A q) (hA q)) := by
    rcases fin4_other i j p q p' hji hpq0 (rowi p fp) (rowj p fp) (rowi q fq) (rowj q fq)
        (rowi' p' fp') (rowj' p' fp') with e1 | e1 <;>
      rcases fin4_other i j p q q' hji hpq0 (rowi p fp) (rowj p fp) (rowi q fq) (rowj q fq)
        (rowi' q' fq') (rowj' q' fq') with e2 | e2
    · exact absurd (e1.trans e2.symm) hpq0'
    · subst e1; subst e2; exact ⟨fp', fq'⟩
    · subst e1; subst e2; exact ⟨fq', fp'⟩
    · exact absurd (e1.trans e2.symm) hpq0'
  apply hpq
  rw [eq_coord_of_two_flat (A i) (hA i) hbd fp both.1 (onesF_ne_zero (A p) (hA p) a),
    eq_coord_of_two_flat (A i) (hA i) hbd fq both.2 (onesF_ne_zero (A q) (hA q) a)]

/-- A vector of `𝔽₂⁵` with coordinate sum `0` and no three zero coordinates has exactly one zero
coordinate. -/
theorem one_zero_of_even (y : Fin 5 → ZMod 2) (hs : ∑ t, y t = 0)
    (h3 : ¬ ∃ t1 t2 t3, t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧ y t1 = 0 ∧ y t2 = 0 ∧ y t3 = 0) :
    ∃ t, y t = 0 ∧ ∀ t', t' ≠ t → y t' = 1 := by
  have hZ : #{t | y t = 0} ≤ 2 := by
    by_contra hc
    push Not at hc
    obtain ⟨t1, h1, t2, h2, t3, h3', h12, h13, h23⟩ := Finset.two_lt_card.1 hc
    exact h3 ⟨t1, t2, t3, h12, h13, h23, (mem_filter.1 h1).2, (mem_filter.1 h2).2,
      (mem_filter.1 h3').2⟩
  have hy : ∀ t, y t = if ¬ y t = 0 then 1 else 0 := fun t => by
    rcases zmod_two_zero_or_one (y t) with h | h <;> simp [h]
  have hsum' : ∑ t, y t = ((#{t | ¬ y t = 0} : ℕ) : ZMod 2) := by
    rw [Finset.sum_congr rfl fun t _ => hy t, Finset.sum_boole]
  have hsum : ((#{t | ¬ y t = 0} : ℕ) : ZMod 2) = 0 := hsum'.symm.trans hs
  have hc : #{t | y t = 0} + #{t | ¬ y t = 0} = 5 := by
    rw [Finset.card_filter_add_card_filter_not]
    simp
  obtain ⟨r, hr⟩ := (ZMod.natCast_eq_zero_iff_even).1 hsum
  have h1 : #{t | y t = 0} = 1 := by omega
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h1
  refine ⟨t, ?_, fun t' ht' => ?_⟩
  · have : t ∈ ({t | y t = 0} : Finset (Fin 5)) := by rw [ht]; exact mem_singleton_self t
    exact (mem_filter.1 this).2
  · refine (zmod_two_zero_or_one _).resolve_left fun h0 => ht' ?_
    have : t' ∈ ({t | y t = 0} : Finset (Fin 5)) := mem_filter.2 ⟨mem_univ _, h0⟩
    rw [ht] at this
    exact mem_singleton.1 this

/-- An occupied flat with an admissible pair. -/
def AdmissibleOccupied {N m : ℕ} (A : Fin m → Fin N → Fin N → ZMod 2) : Prop :=
  ∃ i0 j, j ≠ i0 ∧ ∃ k a b, a ≠ b ∧
    A j k ∈ Submodule.span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b}) ∧ AdmissibleAt A i0 a b

/-- Three zero coordinates of an occupant give an admissible occupied flat. -/
theorem admissibleOccupied_of_three_zero {N : ℕ} (A : Fin 4 → Fin N → Fin N → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (i j : Fin 4) (hji : j ≠ i) (k a b d : Fin N)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (ha : rowCoord (A i) (hA i) (A j k) a = 0)
    (hb : rowCoord (A i) (hA i) (A j k) b = 0) (hd : rowCoord (A i) (hA i) (A j k) d = 0) :
    AdmissibleOccupied A := by
  rcases admissible_of_three_zero A hA i j hji k a b d hab had hbd ha hb hd with h | h
  · exact ⟨i, j, hji, k, a, b, hab, mem_span_of_two_zero _ _ _ a b ha hb, h⟩
  · exact ⟨i, j, hji, k, a, d, had, mem_span_of_two_zero _ _ _ a d ha hd, h⟩

end RotaBinary
