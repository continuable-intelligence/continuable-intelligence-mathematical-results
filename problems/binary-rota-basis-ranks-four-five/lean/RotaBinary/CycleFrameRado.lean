import RotaBinary.ColumnLaw

/-!
# The avoidance form and the failure of the Rado form at a fixed map

* `restrict_indep_iff_not_mem_span`: a column `(e d, x)` with `x j c = 0` is good iff the
  restrictions of the `x j` off `{c, d}` are independent iff the `x j` are independent and `e d` is
  outside their span.
* The frame `cycleFrame` (pivot coordinates): row `0` the standard basis, rows `1 = 2` the 5-cycle
  `w(k, k + 1)`, row `3` the graph with edges `{0,1}, {1,3}, {3,0}, {4,1}, {2,4}`.
* **`cycleFrame_local_not_sufficient`**: every row of `cycleFrame` is a basis, every row has a zero
  transversal, every column has an independent transversal of its admissible vectors (Rado's
  condition per column), and yet no placement with `g = 1` has zeros on the diagonal and independent
  columns. The local (Hall and Rado) conditions at a fixed map are not sufficient.

## decide sites

All on the one fixed frame `cycleFrame` and fixed tables (constant size): the coefficient form of
the independence of its four rows and of five witness columns, the zero coordinates of the witness
tables, the zero sets used in `cycleFrame_no_pivot_placement`, and two equalities of fixed vectors.
-/

set_option autoImplicit false

namespace RotaBinary

open Finset

/-- **Avoidance form of the column law.** -/
theorem restrict_indep_iff_not_mem_span {K : Type*} [Field K] {n m : ℕ} (c d : Fin n) (hcd : c ≠ d)
    (x : Fin m → Fin n → K) (hx : ∀ j, x j c = 0) :
    LinearIndependent K (fun j (t : {t : Fin n // t ≠ c ∧ t ≠ d}) => x j t) ↔
      LinearIndependent K x ∧ (Pi.single d 1 : Fin n → K) ∉ Submodule.span K (Set.range x) := by
  rw [← cons_single_indep_iff_restrict c d hcd x hx, linearIndependent_finCons]

/-- Row `3` of the frame: the ends of its edges. -/
def cycleFrameEdgeFst : Fin 5 → Fin 5 := ![0, 1, 3, 4, 2]

def cycleFrameEdgeSnd : Fin 5 → Fin 5 := ![1, 3, 0, 1, 4]

/-- The frame `RF` in pivot coordinates. -/
def cycleFrame (i : Fin 4) (k : Fin 5) : Fin 5 → ZMod 2 :=
  if i = 0 then Pi.single k 1
  else if i = 3 then twoZeroVec (cycleFrameEdgeFst k) (cycleFrameEdgeSnd k)
  else twoZeroVec k (k + 1)

theorem cycleFrame_coef : ∀ (i : Fin 4) (a0 a1 a2 a3 a4 : ZMod 2),
    (∀ m : Fin 5, a0 * cycleFrame i 0 m + a1 * cycleFrame i 1 m + a2 * cycleFrame i 2 m +
      a3 * cycleFrame i 3 m + a4 * cycleFrame i 4 m = 0) →
      a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 := by
  decide

/-- Every row of `RF` is a basis. -/
theorem cycleFrame_rows_indep (i : Fin 4) : LinearIndependent (ZMod 2) (cycleFrame i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have hm : ∀ m : Fin 5, g 0 * cycleFrame i 0 m + g 1 * cycleFrame i 1 m + g 2 * cycleFrame i 2 m +
      g 3 * cycleFrame i 3 m + g 4 * cycleFrame i 4 m = 0 := by
    intro m
    have h := congrFun hg m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five,
      Pi.zero_apply] at h
    exact h
  obtain ⟨h0, h1, h2, h3, h4⟩ := cycleFrame_coef i (g 0) (g 1) (g 2) (g 3) (g 4) hm
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- Zero transversals of the rows (table) and their inverses. -/
def cycleFrame_tau : Fin 4 → Fin 5 → Fin 5 :=
  ![![1, 2, 3, 4, 0], ![0, 1, 2, 3, 4], ![0, 1, 2, 3, 4], ![0, 1, 4, 2, 3]]

def cycleFrame_tauInv : Fin 4 → Fin 5 → Fin 5 :=
  ![![4, 0, 1, 2, 3], ![0, 1, 2, 3, 4], ![0, 1, 2, 3, 4], ![0, 1, 3, 4, 2]]

theorem cycleFrame_tauInv_tau :
    ∀ (i : Fin 4) (x : Fin 5), cycleFrame_tauInv i (cycleFrame_tau i x) = x := by
  decide

theorem cycleFrame_tau_tauInv :
    ∀ (i : Fin 4) (x : Fin 5), cycleFrame_tau i (cycleFrame_tauInv i x) = x := by
  decide

theorem cycleFrame_tau_zero :
    ∀ (i : Fin 4) (c : Fin 5), cycleFrame i (cycleFrame_tau i c) c = 0 := by
  decide

/-- The independent admissible transversal of column `c` (table). -/
def cycleFrame_wit (c : Fin 5) : Fin 4 → Fin 5 := ![c + 1, c + 4, c, ![2, 1, 4, 1, 3] c]

theorem cycleFrame_wit_zero :
    ∀ (c : Fin 5) (i : Fin 4), cycleFrame i (cycleFrame_wit c i) c = 0 := by
  decide

theorem cycleFrame_wit_coef : ∀ (c : Fin 5) (a0 a1 a2 a3 : ZMod 2),
    (∀ m : Fin 5, a0 * cycleFrame 0 (cycleFrame_wit c 0) m +
      a1 * cycleFrame 1 (cycleFrame_wit c 1) m +
      a2 * cycleFrame 2 (cycleFrame_wit c 2) m + a3 * cycleFrame 3 (cycleFrame_wit c 3) m = 0) →
      a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  decide

theorem cycleFrame_wit_indep (c : Fin 5) :
    LinearIndependent (ZMod 2) fun i => cycleFrame i (cycleFrame_wit c i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hm : ∀ m : Fin 5, g 0 * cycleFrame 0 (cycleFrame_wit c 0) m +
      g 1 * cycleFrame 1 (cycleFrame_wit c 1) m + g 2 * cycleFrame 2 (cycleFrame_wit c 2) m +
      g 3 * cycleFrame 3 (cycleFrame_wit c 3) m = 0 := by
    intro m
    have h := congrFun hg m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four,
      Pi.zero_apply] at h
    exact h
  obtain ⟨h0, h1, h2, h3⟩ := cycleFrame_wit_coef c (g 0) (g 1) (g 2) (g 3) hm
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Zero sets used by the obstruction (decide sites on fixed vectors). -/
theorem cycleFrame_three_zero_zeros : ∀ c : Fin 5, cycleFrame 3 0 c = 0 → c = 0 ∨ c = 1 := by decide

theorem cycleFrame_one_zeros_at_zero :
    ∀ k : Fin 5, cycleFrame 1 k 0 = 0 → k = 0 ∨ k = 4 := by decide

theorem cycleFrame_one_zeros_at_one : ∀ k : Fin 5, cycleFrame 1 k 1 = 0 → k = 0 ∨ k = 1 := by decide

theorem cycleFrame_two_eq_one (k : Fin 5) : cycleFrame 2 k = cycleFrame 1 k := by
  simp [cycleFrame]

theorem cycleFrame_one_zero_eq_three_zero : cycleFrame 1 0 = cycleFrame 3 0 := by
  funext m
  revert m
  decide

/-- **No placement with `g = 1` on `RF`.** -/
theorem cycleFrame_no_pivot_placement :
    ¬ ∃ σ : Fin 4 → Equiv.Perm (Fin 5), (∀ i c, cycleFrame i (σ i c) c = 0) ∧
      ∀ c, LinearIndependent (ZMod 2) fun i => cycleFrame i (σ i c) := by
  rintro ⟨σ, hz, hli⟩
  set c := (σ 3).symm 0 with hc
  have h3 : σ 3 c = 0 := by rw [hc, Equiv.apply_symm_apply]
  have hinj := (hli c).injective
  have h13 : cycleFrame 1 (σ 1 c) ≠ cycleFrame 3 (σ 3 c) := fun h => absurd (hinj h) (by decide)
  have h23 : cycleFrame 2 (σ 2 c) ≠ cycleFrame 3 (σ 3 c) := fun h => absurd (hinj h) (by decide)
  have h12 : cycleFrame 1 (σ 1 c) ≠ cycleFrame 2 (σ 2 c) := fun h => absurd (hinj h) (by decide)
  rw [h3, ← cycleFrame_one_zero_eq_three_zero] at h13 h23
  rw [cycleFrame_two_eq_one] at h23 h12
  have hz3 := hz 3 c
  rw [h3] at hz3
  have hz1 := hz 1 c
  have hz2 := hz 2 c
  rw [cycleFrame_two_eq_one] at hz2
  rcases cycleFrame_three_zero_zeros c hz3 with h0 | h1
  · rw [h0] at hz1 hz2 h13 h23 h12
    rcases cycleFrame_one_zeros_at_zero _ hz1 with k1 | k1
    · exact h13 (by rw [k1])
    rcases cycleFrame_one_zeros_at_zero _ hz2 with k2 | k2
    · exact h23 (by rw [k2])
    exact h12 (by rw [k1, k2])
  · rw [h1] at hz1 hz2 h13 h23 h12
    rcases cycleFrame_one_zeros_at_one _ hz1 with k1 | k1
    · exact h13 (by rw [k1])
    rcases cycleFrame_one_zeros_at_one _ hz2 with k2 | k2
    · exact h23 (by rw [k2])
    exact h12 (by rw [k1, k2])

/-- **The Rado form fails at a fixed map.** -/
theorem cycleFrame_local_not_sufficient :
    (∀ i, LinearIndependent (ZMod 2) (cycleFrame i)) ∧
    (∀ i, ∃ τ : Equiv.Perm (Fin 5), ∀ c, cycleFrame i (τ c) c = 0) ∧
    (∀ c, ∃ k : Fin 4 → Fin 5, (∀ i, cycleFrame i (k i) c = 0) ∧
      LinearIndependent (ZMod 2) fun i => cycleFrame i (k i)) ∧
    ¬ ∃ σ : Fin 4 → Equiv.Perm (Fin 5), (∀ i c, cycleFrame i (σ i c) c = 0) ∧
      ∀ c, LinearIndependent (ZMod 2) fun i => cycleFrame i (σ i c) :=
  ⟨cycleFrame_rows_indep,
    fun i => ⟨⟨cycleFrame_tau i, cycleFrame_tauInv i, cycleFrame_tauInv_tau i,
      cycleFrame_tau_tauInv i⟩, cycleFrame_tau_zero i⟩,
    fun c => ⟨cycleFrame_wit c, cycleFrame_wit_zero c, cycleFrame_wit_indep c⟩,
    cycleFrame_no_pivot_placement⟩

end RotaBinary
