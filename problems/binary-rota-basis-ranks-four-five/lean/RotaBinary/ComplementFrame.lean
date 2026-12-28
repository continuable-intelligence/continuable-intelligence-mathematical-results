import RotaBinary.XColumnCoupling

/-!
# The complement frame: no X-columns at any flat in even dimension

Over `𝔽₂` in even dimension `N` the matrix `J - I` is an involution, `(J - I)² = (N - 2) J + I = I`.
Its columns form the complement basis `w t = J - e_t` (`complementBasis`), and the involution
exchanges `w` with the standard basis `e`: a form vanishing on the flat `F_ab` of one of the two
bases takes on the vector `k` of the other the value `w k a * φ (v a) + w k b * φ (v b)`
(`flatForm_complementBasis_apply`, `flatForm_single_of_complementBasis_apply`), which vanishes
at one index only when exactly one of `φ (v a)`, `φ (v b)` vanishes.

* `linearIndependent_complementBasis`: `w` is a basis when `N` is even;
  `single_eq_sum_complementBasis` is the identity `(J - I)² = I`.
* `not_xColumnsAt_of_collision`: if every nonzero flat form vanishing at `A i0 a` or at `A i0 b`
  sends the zeros of two distinct rows to one vector, there are no X-columns at `F_ab (A i0)`.
* `complementFrame`: rows `0` and `1` the standard basis, the other rows the complement basis.
* **`complementFrame_not_xColumnsAt`**: no X-columns at any flat of any row when `N` is even and
  there are at least four rows.
* **`not_xLocusStatementAt`**: the locus of the restricted coupling law fails at every odd
  `n ≥ 5`; `not_xLocusStatement`.
* `FlatCouplingStatementAt` (a coupling at an occupied flat), `r2'_of_flatCoupling` (it gives
  `R2' n`), `complementFrame_no_coupling` and **`not_flatCouplingStatementAt`**: it fails at
  every odd `n ≥ 5`.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The complement basis: `w t = J - e_t`, the vector whose only zero is at `t`. -/
def complementBasis {N : ℕ} (t : Fin N) : Fin N → ZMod 2 := fun s => if s = t then 0 else 1

theorem complementBasis_apply {N : ℕ} (t s : Fin N) :
    complementBasis t s = if s = t then 0 else 1 :=
  rfl

theorem eq_of_complementBasis_eq_zero {N : ℕ} {k s : Fin N} (h : complementBasis k s = 0) :
    s = k := by
  by_contra hs
  rw [complementBasis_apply, if_neg hs] at h
  exact one_ne_zero h

/-- A combination of the complement basis read at one coordinate. -/
theorem sum_smul_complementBasis_apply {N : ℕ} (g : Fin N → ZMod 2) (s : Fin N) :
    (∑ t, g t • complementBasis t) s = (∑ t, g t) - g s := by
  rw [Finset.sum_apply]
  have h : ∀ t, (g t • complementBasis t) s = g t - if s = t then g t else 0 := fun t => by
    by_cases hst : s = t
    · simp [complementBasis, hst]
    · simp [complementBasis, hst]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem sum_complementBasis {N : ℕ} (hN : Even N) (t : Fin N) :
    ∑ s, complementBasis t s = 1 := by
  have h : ∀ s, complementBasis t s = 1 - if s = t then 1 else 0 := fun s => by
    by_cases hs : s = t
    · simp [complementBasis, hs]
    · simp [complementBasis, hs]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    hN.natCast_zmod_two]
  rfl

/-- **The complement basis is a basis in even dimension.** -/
theorem linearIndependent_complementBasis {N : ℕ} (hN : Even N) :
    LinearIndependent (ZMod 2) (complementBasis (N := N)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hs : ∀ s, g s = ∑ t, g t := fun s => by
    have h := sum_smul_complementBasis_apply g s
    rw [hg, Pi.zero_apply] at h
    exact (sub_eq_zero.1 h.symm).symm
  have h0 : ∑ t, g t = 0 := by
    have h1 : ∑ t, g t = ∑ _t : Fin N, ∑ u, g u := Finset.sum_congr rfl fun t _ => hs t
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hN.natCast_zmod_two, zero_mul]
  rw [hs i, h0]

/-- `(J - I)² = I`: the standard vector `e_k` is the sum of the complement vectors `w c`,
`c ≠ k`. -/
theorem single_eq_sum_complementBasis {N : ℕ} (hN : Even N) (k : Fin N) :
    (Pi.single k 1 : Fin N → ZMod 2) = ∑ c, complementBasis k c • complementBasis c := by
  funext s
  rw [sum_smul_complementBasis_apply, sum_complementBasis hN]
  by_cases hs : s = k
  · subst hs
    simp [complementBasis]
  · simp [complementBasis, hs]

/-- A form vanishing on `F_ab` of the standard basis, read on the complement basis. -/
theorem flatForm_complementBasis_apply {N : ℕ} {a b : Fin N} (hab : a ≠ b)
    {φ : Module.Dual (ZMod 2) (Fin N → ZMod 2)}
    (hφ : FlatForm (fun t : Fin N => Pi.single t 1) a b φ) (k : Fin N) :
    φ (complementBasis k) = complementBasis k a * φ (Pi.single a 1) +
      complementBasis k b * φ (Pi.single b 1) :=
  flatForm_single_apply hab (fun c hca hcb => hφ c hca hcb) (complementBasis k)

/-- A form vanishing on `F_ab` of the complement basis, read on the standard basis. -/
theorem flatForm_single_of_complementBasis_apply {N : ℕ} (hN : Even N) {a b : Fin N}
    (hab : a ≠ b) {φ : Module.Dual (ZMod 2) (Fin N → ZMod 2)}
    (hφ : FlatForm complementBasis a b φ) (k : Fin N) :
    φ (Pi.single k 1) = complementBasis k a * φ (complementBasis a) +
      complementBasis k b * φ (complementBasis b) := by
  rw [single_eq_sum_complementBasis hN k, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact Fintype.sum_eq_add a b hab fun c hc => by rw [hφ c hc.1 hc.2, mul_zero]

/-- With exactly one of `α`, `β` zero, `k ↦ w k a * α + w k b * β` vanishes at one index. -/
theorem eq_of_pattern_zero {N : ℕ} {a b k1 k2 : Fin N} {α β : ZMod 2} (h0 : α = 0 ∨ β = 0)
    (h1 : α ≠ 0 ∨ β ≠ 0) (hz1 : complementBasis k1 a * α + complementBasis k1 b * β = 0)
    (hz2 : complementBasis k2 a * α + complementBasis k2 b * β = 0) : k1 = k2 := by
  rcases h0 with hα | hβ
  · have hβ : β = 1 := (zmod_two_zero_or_one β).resolve_left fun h =>
      h1.elim (fun h' => h' hα) (fun h' => h' h)
    rw [hα, hβ, mul_zero, zero_add, mul_one] at hz1 hz2
    exact (eq_of_complementBasis_eq_zero hz1).symm.trans (eq_of_complementBasis_eq_zero hz2)
  · have hα : α = 1 := (zmod_two_zero_or_one α).resolve_left fun h =>
      h1.elim (fun h' => h' h) (fun h' => h' hβ)
    rw [hα, hβ, mul_zero, add_zero, mul_one] at hz1 hz2
    exact (eq_of_complementBasis_eq_zero hz1).symm.trans (eq_of_complementBasis_eq_zero hz2)

/-- A nonzero flat form of an independent row does not vanish at both `v a` and `v b`. -/
theorem flatForm_pair_ne_zero {N : ℕ} {v : Fin N → Fin N → ZMod 2}
    (hv : LinearIndependent (ZMod 2) v) {a b : Fin N} {φ : Module.Dual (ZMod 2) (Fin N → ZMod 2)}
    (hφ : FlatForm v a b φ) (h0 : φ ≠ 0) : φ (v a) ≠ 0 ∨ φ (v b) ≠ 0 := by
  by_contra h
  obtain ⟨ha, hb⟩ := not_or.1 h
  refine h0 (dual_eq_of_row v hv φ 0 fun k => ?_)
  rw [LinearMap.zero_apply]
  by_cases hka : k = a
  · rw [hka]
    exact not_not.1 ha
  · by_cases hkb : k = b
    · rw [hkb]
      exact not_not.1 hb
    · exact hφ k hka hkb

/-- **Collision law.** If every nonzero flat form of `F_ab (A i0)` vanishing at `A i0 a` or at
`A i0 b` sends the zeros of two distinct rows to one vector, there are no X-columns there. -/
theorem not_xColumnsAt_of_collision {N m : ℕ} {A : Fin m → Fin N → Fin N → ZMod 2} {i0 : Fin m}
    {a b : Fin N} (hA0 : LinearIndependent (ZMod 2) (A i0))
    (hcol : ∀ φ : Module.Dual (ZMod 2) (Fin N → ZMod 2), φ ≠ 0 → FlatForm (A i0) a b φ →
      (φ (A i0 a) = 0 ∨ φ (A i0 b) = 0) →
      ∃ j1 j2, j1 ≠ j2 ∧ ∀ k1 k2, φ (A j1 k1) = 0 → φ (A j2 k2) = 0 → A j1 k1 = A j2 k2) :
    ¬ XColumnsAt A i0 a b := by
  rintro ⟨φ0, φ1, h0, h1, h01, f0, f1, κ0, κ1, hκ, hli0, hli1⟩
  have key : ∀ (φ : Module.Dual (ZMod 2) (Fin N → ZMod 2)) (κ : Fin m → Fin N), φ ≠ 0 →
      FlatForm (A i0) a b φ → (∀ i, φ (A i (κ i)) = 0) →
      (LinearIndependent (ZMod 2) fun i => A i (κ i)) →
      φ (A i0 a) = 1 ∧ φ (A i0 b) = 1 := by
    intro φ κ hφ fφ hz hli
    rcases zmod_two_zero_or_one (φ (A i0 a)) with ha | ha
    · obtain ⟨j1, j2, hj, hc⟩ := hcol φ hφ fφ (Or.inl ha)
      exact (hj (hli.injective (hc _ _ (hz j1) (hz j2)))).elim
    · rcases zmod_two_zero_or_one (φ (A i0 b)) with hb | hb
      · obtain ⟨j1, j2, hj, hc⟩ := hcol φ hφ fφ (Or.inr hb)
        exact (hj (hli.injective (hc _ _ (hz j1) (hz j2)))).elim
      · exact ⟨ha, hb⟩
  obtain ⟨a0, b0⟩ := key φ0 κ0 h0 f0 (fun i => (hκ i).2.1) hli0
  obtain ⟨a1, b1⟩ := key φ1 κ1 h1 f1 (fun i => (hκ i).2.2) hli1
  refine h01 (dual_eq_of_row (A i0) hA0 φ0 φ1 fun k => ?_)
  by_cases hka : k = a
  · rw [hka, a0, a1]
  · by_cases hkb : k = b
    · rw [hkb, b0, b1]
    · rw [f0 k hka hkb, f1 k hka hkb]

/-- Rows `0` and `1` the standard basis, every other row the complement basis. -/
def complementFrame {m N : ℕ} : Fin m → Fin N → Fin N → ZMod 2 := fun i =>
  if (i : ℕ) < 2 then fun t => Pi.single t 1 else complementBasis

theorem complementFrame_of_lt {m N : ℕ} {i : Fin m} (h : (i : ℕ) < 2) :
    (complementFrame i : Fin N → Fin N → ZMod 2) = fun t => Pi.single t 1 := by
  simp [complementFrame, h]

theorem complementFrame_of_le {m N : ℕ} {i : Fin m} (h : 2 ≤ (i : ℕ)) :
    (complementFrame i : Fin N → Fin N → ZMod 2) = complementBasis := by
  simp [complementFrame, Nat.not_lt.2 h]

theorem complementFrame_indep {m N : ℕ} (hN : Even N) (i : Fin m) :
    LinearIndependent (ZMod 2) (complementFrame i : Fin N → Fin N → ZMod 2) := by
  by_cases h : (i : ℕ) < 2
  · rw [complementFrame_of_lt h]
    exact Pi.linearIndependent_single_one (Fin N) (ZMod 2)
  · rw [complementFrame_of_le (Nat.not_lt.1 h)]
    exact linearIndependent_complementBasis hN

/-- **The complement frame has no X-columns at any flat of any row.** -/
theorem complementFrame_not_xColumnsAt {m N : ℕ} (hN : Even N) (hm : 4 ≤ m) (i0 : Fin m)
    {a b : Fin N} (hab : a ≠ b) : ¬ XColumnsAt complementFrame i0 a b := by
  refine not_xColumnsAt_of_collision (complementFrame_indep hN i0) fun φ h0 hφ hz => ?_
  have hne := flatForm_pair_ne_zero (complementFrame_indep hN i0) hφ h0
  by_cases hi : (i0 : ℕ) < 2
  · have e1 : (complementFrame (⟨2, by omega⟩ : Fin m) : Fin N → Fin N → ZMod 2) =
        complementBasis := complementFrame_of_le le_rfl
    have e2 : (complementFrame (⟨3, by omega⟩ : Fin m) : Fin N → Fin N → ZMod 2) =
        complementBasis := complementFrame_of_le (by norm_num)
    have hφ' : FlatForm (fun t : Fin N => Pi.single t 1) a b φ := by
      rwa [complementFrame_of_lt hi] at hφ
    simp only [complementFrame_of_lt hi] at hne hz
    refine ⟨⟨2, by omega⟩, ⟨3, by omega⟩, fun h => absurd (congrArg Fin.val h) (by norm_num),
      fun k1 k2 hz1 hz2 => ?_⟩
    rw [e1] at hz1 ⊢
    rw [e2] at hz2 ⊢
    rw [flatForm_complementBasis_apply hab hφ'] at hz1 hz2
    rw [eq_of_pattern_zero hz hne hz1 hz2]
  · have e1 : (complementFrame (⟨0, by omega⟩ : Fin m) : Fin N → Fin N → ZMod 2) =
        fun t => Pi.single t 1 := complementFrame_of_lt (by norm_num)
    have e2 : (complementFrame (⟨1, by omega⟩ : Fin m) : Fin N → Fin N → ZMod 2) =
        fun t => Pi.single t 1 := complementFrame_of_lt (by norm_num)
    have hφ' : FlatForm complementBasis a b φ := by
      rwa [complementFrame_of_le (Nat.not_lt.1 hi)] at hφ
    simp only [complementFrame_of_le (Nat.not_lt.1 hi)] at hne hz
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => absurd (congrArg Fin.val h) (by norm_num),
      fun k1 k2 hz1 hz2 => ?_⟩
    rw [e1] at hz1 ⊢
    rw [e2] at hz2 ⊢
    rw [flatForm_single_of_complementBasis_apply hN hab hφ'] at hz1 hz2
    rw [eq_of_pattern_zero hz hne hz1 hz2]

/-- **The locus of the restricted coupling law fails at every odd `n ≥ 5`.** -/
theorem not_xLocusStatementAt {n : ℕ} (hn : 4 ≤ n) (hN : Even (n + 1)) :
    ¬ XLocusStatementAt n := fun h => by
  obtain ⟨i0, -, -, a, b, -, hab, -, hx⟩ := h complementFrame (complementFrame_indep hN)
  exact complementFrame_not_xColumnsAt hN hn i0 hab hx

theorem not_xLocusStatement : ¬ XLocusStatement := fun h =>
  not_xLocusStatementAt (n := 5) (by norm_num) ⟨3, rfl⟩ (h 5 (by norm_num))

/-- The complement frame has no coupling at any flat of any row. -/
theorem complementFrame_no_coupling {m N : ℕ} (hN : Even N) (hm : 4 ≤ m) (i0 : Fin m)
    {a b : Fin N} (hab : a ≠ b) :
    ¬ ∃ g : Matrix (Fin N) (Fin N) (ZMod 2), g.det ≠ 0 ∧
      (∃ c0 c1, c0 ≠ c1 ∧ ∀ t, t ≠ a → t ≠ b →
        (g *ᵥ complementFrame i0 t) c0 = 0 ∧ (g *ᵥ complementFrame i0 t) c1 = 0) ∧
      ∃ σ : Fin m → Equiv.Perm (Fin N), (∀ i c, (g *ᵥ complementFrame i (σ i c)) c = 0) ∧
        ∀ c, LinearIndependent (ZMod 2) fun i => complementFrame i (σ i c) := by
  rintro ⟨g, hg, ⟨c0, c1, hc, hflat⟩, σ, hz, hli⟩
  exact complementFrame_not_xColumnsAt hN hm i0 hab
    (xColumnsAt_of_coupling g hg hc hflat σ hz hli)

/-- A coupling at an occupied flat, at one `n`. -/
def FlatCouplingStatementAt (n : ℕ) : Prop :=
  ∀ A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2,
    (∀ i, LinearIndependent (ZMod 2) (A i)) →
    ∃ (i0 j : Fin n) (k a b : Fin (n + 1)), j ≠ i0 ∧ a ≠ b ∧
      A j k ∈ Submodule.span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b}) ∧
      ∃ g : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2), g.det ≠ 0 ∧
        (∃ c0 c1, c0 ≠ c1 ∧ ∀ t, t ≠ a → t ≠ b → (g *ᵥ A i0 t) c0 = 0 ∧ (g *ᵥ A i0 t) c1 = 0) ∧
        ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), (∀ i c, (g *ᵥ A i (σ i c)) c = 0) ∧
          ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c)

/-- A coupling at an occupied flat gives `R2' n`. -/
theorem r2'_of_flatCoupling {n : ℕ} (h : FlatCouplingStatementAt n) : R2' n := by
  intro A hA
  obtain ⟨-, -, -, -, -, -, -, -, g, hg, -, σ, hzero, hcol⟩ := h A hA
  exact ⟨σ, (linearIndependent_columnNormal_iff_coord A σ).2 ⟨hcol, g, hg, hzero⟩⟩

/-- **A coupling at an occupied flat fails at every odd `n ≥ 5`.** -/
theorem not_flatCouplingStatementAt {n : ℕ} (hn : 4 ≤ n) (hN : Even (n + 1)) :
    ¬ FlatCouplingStatementAt n := fun h => by
  obtain ⟨i0, -, -, a, b, -, hab, -, hc⟩ := h complementFrame (complementFrame_indep hN)
  exact complementFrame_no_coupling hN hn i0 hab hc

end RotaBinary
