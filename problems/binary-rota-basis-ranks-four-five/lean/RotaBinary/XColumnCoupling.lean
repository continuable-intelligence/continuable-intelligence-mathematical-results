import RotaBinary.RepeatedBasisFrame

/-!
# X-columns at a flat and the coupling law at the flats that carry them

`XColumnsAt A i0 a b`: two distinct nonzero forms vanish on the flat `F_ab (A i0)`, and each has a
linearly independent transversal of its zero sets in the rows (an X-column), the two transversals
taking distinct indices in every row. It is Rado's condition on every set of rows where
`AdmissibleAt` asks Hall's condition on single rows.

* `admissibleAt_of_xColumnsAt`: X-columns give an admissible pair.
* `xColumnsAt_of_coupling`: the two columns of a coupling at `F_ab (A i0)` (the columns whose rows
  of `g` vanish on the flat) are X-columns; `XColumnsAt` is the projection of the conclusion of the
  coupling law to those two columns.
* `XCouplingStatementAt n`: the coupling law at the occupied flats with X-columns, weaker than
  `CouplingStatementAt n` (`xCouplingStatementAt_of_couplingStatementAt`); `XLocusStatementAt n`:
  every frame has an occupied flat with X-columns.
* **`r2'_of_xCoupling`**: the two give `R2' n`; `vectorStatementAt_five_of_xCoupling` at `n = 4`;
  **`statement_of_xCoupling`**: for every `n ≥ 4` they give `Statement`.
* `card_le_card_of_transversal` (column multiplicity for a transversal) and
  **`repeatedBasisFrame_not_xColumnsAt`**: the repeated basis frame has no X-columns at
  `F_ab (A i0)`, the flat where the coupling law fails; it lies outside the hypothesis of the
  restricted law.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

universe u

/-- Two distinct nonzero forms vanish on `F_ab (A i0)`, each has a linearly independent
transversal of its zero sets in the rows, and the two transversals differ in every row. -/
def XColumnsAt {N m : ℕ} (A : Fin m → Fin N → Fin N → ZMod 2) (i0 : Fin m) (a b : Fin N) :
    Prop :=
  ∃ φ0 φ1 : Module.Dual (ZMod 2) (Fin N → ZMod 2), φ0 ≠ 0 ∧ φ1 ≠ 0 ∧ φ0 ≠ φ1 ∧
    FlatForm (A i0) a b φ0 ∧ FlatForm (A i0) a b φ1 ∧
    ∃ κ0 κ1 : Fin m → Fin N,
      (∀ i, κ0 i ≠ κ1 i ∧ φ0 (A i (κ0 i)) = 0 ∧ φ1 (A i (κ1 i)) = 0) ∧
        LinearIndependent (ZMod 2) (fun i => A i (κ0 i)) ∧
          LinearIndependent (ZMod 2) (fun i => A i (κ1 i))

/-- X-columns give an admissible pair. -/
theorem admissibleAt_of_xColumnsAt {N m : ℕ} {A : Fin m → Fin N → Fin N → ZMod 2} {i0 : Fin m}
    {a b : Fin N} (h : XColumnsAt A i0 a b) : AdmissibleAt A i0 a b := by
  obtain ⟨φ0, φ1, h0, h1, h01, f0, f1, κ0, κ1, hκ, -, -⟩ := h
  exact ⟨φ0, φ1, h0, h1, h01, f0, f1, fun i => ⟨κ0 i, κ1 i, (hκ i).1, (hκ i).2.1, (hκ i).2.2⟩⟩

/-- The form `x ↦ (g x) c`, the row `c` of `g`. -/
def rowForm {N : ℕ} (g : Matrix (Fin N) (Fin N) (ZMod 2)) (c : Fin N) :
    Module.Dual (ZMod 2) (Fin N → ZMod 2) :=
  (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin N => ZMod 2) c).comp (Matrix.mulVecLin g)

theorem rowForm_apply {N : ℕ} (g : Matrix (Fin N) (Fin N) (ZMod 2)) (c : Fin N)
    (x : Fin N → ZMod 2) : rowForm g c x = (g *ᵥ x) c :=
  rfl

/-- **The two columns of a coupling are X-columns.** -/
theorem xColumnsAt_of_coupling {N m : ℕ} {A : Fin m → Fin N → Fin N → ZMod 2} {i0 : Fin m}
    {a b : Fin N} (g : Matrix (Fin N) (Fin N) (ZMod 2)) (hg : g.det ≠ 0) {c0 c1 : Fin N}
    (hc : c0 ≠ c1)
    (hflat : ∀ t, t ≠ a → t ≠ b → (g *ᵥ A i0 t) c0 = 0 ∧ (g *ᵥ A i0 t) c1 = 0)
    (σ : Fin m → Equiv.Perm (Fin N)) (hz : ∀ i c, (g *ᵥ A i (σ i c)) c = 0)
    (hli : ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c)) : XColumnsAt A i0 a b := by
  have hcol : ∀ c t, rowForm g c (Pi.single t 1) = g c t := fun c t => by
    rw [rowForm_apply]
    simp
  have hne : ∀ c, rowForm g c ≠ 0 := fun c h =>
    hg (det_eq_zero_of_row_eq_zero c fun t => by rw [← hcol, h, LinearMap.zero_apply])
  have hdist : rowForm g c0 ≠ rowForm g c1 := fun h =>
    hg (det_zero_of_row_eq hc (funext fun t => by rw [← hcol c0 t, ← hcol c1 t, h]))
  exact ⟨rowForm g c0, rowForm g c1, hne c0, hne c1, hdist, fun t ha hb => (hflat t ha hb).1,
    fun t ha hb => (hflat t ha hb).2, fun i => σ i c0, fun i => σ i c1,
    fun i => ⟨(σ i).injective.ne hc, hz i c0, hz i c1⟩, hli c0, hli c1⟩

/-- The coupling law at the occupied flats with X-columns, at one `n`. -/
def XCouplingStatementAt (n : ℕ) : Prop :=
  ∀ A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2,
    (∀ i, LinearIndependent (ZMod 2) (A i)) →
    ∀ (i0 j : Fin n) (k a b : Fin (n + 1)), j ≠ i0 → a ≠ b →
      A j k ∈ Submodule.span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b}) → XColumnsAt A i0 a b →
      ∃ g : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2), g.det ≠ 0 ∧
        (∃ c0 c1, c0 ≠ c1 ∧ ∀ t, t ≠ a → t ≠ b → (g *ᵥ A i0 t) c0 = 0 ∧ (g *ᵥ A i0 t) c1 = 0) ∧
        ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), (∀ i c, (g *ᵥ A i (σ i c)) c = 0) ∧
          ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c)

/-- The coupling law at the occupied flats with X-columns, for every `n ≥ 4`. -/
def XCouplingStatement : Prop :=
  ∀ n, 4 ≤ n → XCouplingStatementAt n

/-- Every frame of `n` bases of `𝔽₂ⁿ⁺¹` has an occupied flat with X-columns. -/
def XLocusStatementAt (n : ℕ) : Prop :=
  ∀ A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2,
    (∀ i, LinearIndependent (ZMod 2) (A i)) →
    ∃ (i0 j : Fin n) (k a b : Fin (n + 1)), j ≠ i0 ∧ a ≠ b ∧
      A j k ∈ Submodule.span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b}) ∧ XColumnsAt A i0 a b

/-- Every frame has an occupied flat with X-columns, for every `n ≥ 4`. -/
def XLocusStatement : Prop :=
  ∀ n, 4 ≤ n → XLocusStatementAt n

/-- The coupling law gives the coupling law at the flats with X-columns. -/
theorem xCouplingStatementAt_of_couplingStatementAt {n : ℕ} (h : CouplingStatementAt n) :
    XCouplingStatementAt n := fun A hA i0 j k a b hj hab hmem hx =>
  h A hA i0 j k a b hj hab hmem (admissibleAt_of_xColumnsAt hx)

/-- **The coupling law at the flats with X-columns and their locus give `R2' n`.** -/
theorem r2'_of_xCoupling {n : ℕ} (hC : XCouplingStatementAt n) (hL : XLocusStatementAt n) :
    R2' n := by
  intro A hA
  obtain ⟨i0, j, k, a, b, hj, hab, hmem, hx⟩ := hL A hA
  obtain ⟨g, hg, -, σ, hzero, hcol⟩ := hC A hA i0 j k a b hj hab hmem hx
  exact ⟨σ, (linearIndependent_columnNormal_iff_coord A σ).2 ⟨hcol, g, hg, hzero⟩⟩

/-- At `n = 4` the two give Rota's basis conjecture for `𝔽₂⁵`. -/
theorem vectorStatementAt_five_of_xCoupling (hC : XCouplingStatementAt 4)
    (hL : XLocusStatementAt 4) : VectorStatementAt 5 :=
  vectorStatementAt_of_r2' (r2'_of_xCoupling hC hL)

/-- The two give Rota's basis conjecture for `𝔽₂ⁿ` in every dimension. -/
theorem vectorStatement_of_xCoupling (hC : XCouplingStatement) (hL : XLocusStatement) :
    VectorStatement := by
  refine vectorStatement_iff_five_le.2 fun N hN => ?_
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  exact vectorStatementAt_of_r2' (r2'_of_xCoupling (hC n (by omega)) (hL n (by omega)))

/-- **The two give Rota's basis conjecture for every binary matroid.** -/
theorem statement_of_xCoupling (hC : XCouplingStatement) (hL : XLocusStatement) :
    Statement.{u} :=
  main_bridge.{u}.2 (vectorStatement_of_xCoupling hC hL)

/-- **Column multiplicity for a transversal.** In an independent transversal, the rows of `S`
equal to one family take pairwise distinct indices; if these lie in `Z`, then `#S ≤ #Z`. -/
theorem card_le_card_of_transversal {K : Type*} [Field K] {m N : ℕ}
    (A : Fin m → Fin N → Fin N → K) (κ : Fin m → Fin N)
    (hli : LinearIndependent K fun i => A i (κ i)) (v : Fin N → Fin N → K)
    (S : Finset (Fin m)) (hS : ∀ i ∈ S, A i = v) (Z : Finset (Fin N))
    (hZ : ∀ i ∈ S, κ i ∈ Z) : S.card ≤ Z.card :=
  Finset.card_le_card_of_injOn κ (fun i hi => hZ i hi) fun i hi i' hi' h =>
    hli.injective (show A i (κ i) = A i' (κ i') by
      rw [hS i hi, hS i' hi']
      exact congrArg v h)

/-- A form vanishing on the coordinate vectors off `{a, b}` is read at `a` and `b`. -/
theorem flatForm_single_apply {N : ℕ} {a b : Fin N} (hab : a ≠ b)
    {φ : Module.Dual (ZMod 2) (Fin N → ZMod 2)}
    (hφ : ∀ c, c ≠ a → c ≠ b → φ (Pi.single c 1) = 0) (x : Fin N → ZMod 2) :
    φ x = x a * φ (Pi.single a 1) + x b * φ (Pi.single b 1) := by
  have hs : ∀ t : Fin N, (fun j : Fin N => if t = j then (1 : ZMod 2) else 0) =
      Pi.single t 1 := fun t => by
    funext j
    by_cases h : j = t
    · subst h
      simp
    · simp [h, Ne.symm h]
  rw [LinearMap.pi_apply_eq_sum_univ φ x]
  simp only [hs, smul_eq_mul]
  exact Fintype.sum_eq_add a b hab fun t ht => by rw [hφ t ht.1 ht.2, mul_zero]

/-- A flat form of `F_ab (A i0)` in the repeated basis frame is read at `a` and `b`. -/
theorem repeatedBasisFrame_flatForm_apply {m N : ℕ} (i0 : Fin m) (o : Fin N) {a b : Fin N}
    (hab : a ≠ b) {φ : Module.Dual (ZMod 2) (Fin N → ZMod 2)}
    (hφ : FlatForm (repeatedBasisFrame i0 o a b i0) a b φ) (x : Fin N → ZMod 2) :
    φ x = x a * φ (Pi.single a 1) + x b * φ (Pi.single b 1) :=
  flatForm_single_apply hab (fun c hca hcb => by
    have h := hφ c hca hcb
    rwa [repeatedBasisFrame_self] at h) x

/-- A nonzero flat form of `F_ab (A i0)` in the repeated basis frame with an independent
transversal of its zero sets takes the value `1` at `e_a` and at `e_b`. -/
theorem repeatedBasisFrame_flatForm_of_transversal {m N : ℕ} (i0 : Fin m) (o : Fin N)
    {a b : Fin N} (hab : a ≠ b) (hm : 4 ≤ m) {φ : Module.Dual (ZMod 2) (Fin N → ZMod 2)}
    (h0 : φ ≠ 0) (hφ : FlatForm (repeatedBasisFrame i0 o a b i0) a b φ) (κ : Fin m → Fin N)
    (hz : ∀ i, φ (repeatedBasisFrame i0 o a b i (κ i)) = 0)
    (hli : LinearIndependent (ZMod 2) fun i => repeatedBasisFrame i0 o a b i (κ i)) :
    φ (Pi.single a 1) = 1 ∧ φ (Pi.single b 1) = 1 := by
  have happ := repeatedBasisFrame_flatForm_apply i0 o hab hφ
  have hmult : ∀ w, (∀ i, i ≠ i0 → κ i = o ∨ κ i = w) → False := by
    intro w hw
    have h1 := card_le_card_of_transversal (repeatedBasisFrame i0 o a b) κ hli
      (pairTransvectionBasis o a b) (Finset.univ.erase i0)
      (fun i hi => repeatedBasisFrame_of_ne o a b (Finset.ne_of_mem_erase hi)) {o, w}
      (fun i hi => by rcases hw i (Finset.ne_of_mem_erase hi) with h | h <;> simp [h])
    have h2 : ({o, w} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hz' : ∀ i, i ≠ i0 → pairTransvectionBasis o a b (κ i) a * φ (Pi.single a 1) +
      pairTransvectionBasis o a b (κ i) b * φ (Pi.single b 1) = 0 := fun i hi => by
    have h := hz i
    rwa [repeatedBasisFrame_of_ne o a b hi, happ] at h
  rcases zmod_two_zero_or_one (φ (Pi.single a 1)) with ha | ha <;>
    rcases zmod_two_zero_or_one (φ (Pi.single b 1)) with hb | hb
  · refine absurd (LinearMap.ext fun x => ?_) h0
    rw [happ x, ha, hb, LinearMap.zero_apply]
    simp
  · refine (hmult a fun i hi => pairTransvectionBasis_right_eq_zero (b := b) ?_).elim
    have h := hz' i hi
    rwa [ha, hb, mul_zero, zero_add, mul_one] at h
  · refine (hmult b fun i hi => pairTransvectionBasis_left_eq_zero (a := a) ?_).elim
    have h := hz' i hi
    rwa [ha, hb, mul_zero, add_zero, mul_one] at h
  · exact ⟨ha, hb⟩

/-- **The repeated basis frame has no X-columns at `F_ab (A i0)`** when it has at least four
rows: two distinct nonzero flat forms include the coordinate form at `a` or at `b`, whose
kernel holds two vectors of the repeated basis. -/
theorem repeatedBasisFrame_not_xColumnsAt {m N : ℕ} (i0 : Fin m) (o : Fin N) {a b : Fin N}
    (hab : a ≠ b) (hm : 4 ≤ m) : ¬ XColumnsAt (repeatedBasisFrame i0 o a b) i0 a b := by
  rintro ⟨φ0, φ1, h0, h1, h01, f0, f1, κ0, κ1, hκ, hli0, hli1⟩
  obtain ⟨ha0, hb0⟩ := repeatedBasisFrame_flatForm_of_transversal i0 o hab hm h0 f0 κ0
    (fun i => (hκ i).2.1) hli0
  obtain ⟨ha1, hb1⟩ := repeatedBasisFrame_flatForm_of_transversal i0 o hab hm h1 f1 κ1
    (fun i => (hκ i).2.2) hli1
  refine h01 (LinearMap.ext fun x => ?_)
  rw [repeatedBasisFrame_flatForm_apply i0 o hab f0 x,
    repeatedBasisFrame_flatForm_apply i0 o hab f1 x, ha0, hb0, ha1, hb1]

end RotaBinary
