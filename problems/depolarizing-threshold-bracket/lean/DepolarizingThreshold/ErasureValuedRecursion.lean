import DepolarizingThreshold.ErasureRecursion
import DepolarizingThreshold.ErasureLadder
import DepolarizingThreshold.MaxLawFrontier

/-! The recursion of the decomposable class with erasure-site tables in every slot.

A generator of the recursion carries, in each of its three slots (the coefficients of `S1`, `T2`,
`S3`), a table of a second site with values in a real vector space `V`; for the half-erasure site
`V = Fin 33 → ℝ`, the thirty-three coordinates of `flagBasis`. The generators are decomposable at
the node (`NE (E₁ + E₂ - E₃)`), their weighted sums are the three tables of the Schwarz form, and
one more use of `D_p` writes each slot as qubit tables of both cones times the slots of the
generators plus atoms (qubit tables of `SideP` times tables of `PE` for `S1 - S3`, `S1`, `S3`;
qubit tables of `SideQ` times tables of `QE` for `T2`): `ValuedRecursionCertificate`. Summed with
the weights it gives one step, `ValuedStep` (`ValuedRecursionCertificate.toValuedStep`).

A linear functional `φ` on the second site with `φ e₁ = φ e₂ = φ e₃ = 1`, nonnegative on `PE`,
`QE` and `NE`, carries a step to a step with scalar generators (`ValuedStep.toSlotStep`), with the
same qubit tables and every identity, provided `φ (E₂ i) ≥ 0` for every generator; a scalar step
does not exist for `η > 2/3` (`false_of_slotStep`). So every valued step at `η > 2/3` has a
generator with `φ (E₂ i) < 0` (`ValuedStep.exists_neg`). On the erasure site `φ = evOne`, the value
of the form at `L = 1`, `x = |0⟩` (`evOne_eq_form`); the coordinate `26` (the label pair `(8, 8)`)
vanishes on `e₁` and `e₃`, so a scalar generator `(a e₁, b e₂, c e₃)` decomposable at the node has
`b ≥ 0` (`nonneg_of_flagNode_scalar`), and scalar steps are excluded
(`false_of_valuedStep_scalar`).

The plateau, the test of `D_p^{⊗m} ⊗ E` for every `m`, gives the test of every `D_p^{⊗m}`
(`schwarzTest_of_tensor_right`), hence `MaxLaw p` and zero capacity on `[p, 1]`.

Tactic marks: `decide`: 1 site (`gammaE_mul_evWeight`, one fixed table of thirty-three rows);
`fin_cases`: none; `omega`: none.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

/-- The test of `K ⊗ N` implies the test of `K` for a trace-preserving `N`: apply it to `L ⊗ 1`
and restrict to the vectors `x ⊗ |c₀⟩`. -/
theorem schwarzTest_of_tensor_right {κ μ α β γ δ : Type*} [Fintype κ] [Fintype μ] [Fintype α]
    [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq γ] [Nonempty γ]
    {K : κ → Matrix β α ℂ} {N : μ → Matrix δ γ ℂ} (hN : IsTracePreserving N)
    (h : SchwarzTest (tensor K N)) : SchwarzTest K := by
  classical
  intro L
  obtain ⟨c₀⟩ := ‹Nonempty γ›
  have hA : adjointMap (tensor K N)
      (L ⊗ₖ (1 : Matrix δ δ ℂ) * (L ⊗ₖ 1)ᴴ + (L ⊗ₖ 1)ᴴ * (L ⊗ₖ 1)) =
      adjointMap K (L * Lᴴ + Lᴴ * L) ⊗ₖ 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, ← add_kronecker, adjointMap_tensor_kronecker, adjointMap_one hN]
  have hB : adjointMap (tensor K N) (L ⊗ₖ (1 : Matrix δ δ ℂ)) = adjointMap K L ⊗ₖ 1 := by
    rw [adjointMap_tensor_kronecker, adjointMap_one hN]
  have hC : adjointMap K L ⊗ₖ (1 : Matrix γ γ ℂ) * (adjointMap K L ⊗ₖ 1)ᴴ =
      (adjointMap K L * (adjointMap K L)ᴴ) ⊗ₖ 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  have H := h (L ⊗ₖ (1 : Matrix δ δ ℂ))
  rw [hA, hB, hC] at H
  have H2 := H.submatrix (fun x : α => (x, c₀))
  convert H2 using 1
  ext x x'
  simp [kroneckerMap_apply]

namespace HalfErasure

noncomputable section

/-! ### The cones of a qubit table -/

theorem SideQ.add {s t : Fin 5 → ℝ} (hs : SideQ s) (ht : SideQ t) : SideQ (s + t) := by
  obtain ⟨b, hb, rfl⟩ := hs
  obtain ⟨c, hc, rfl⟩ := ht
  exact ⟨b + c, hb.add hc, (map_add siteGamma b c).symm⟩

theorem SideQ.smul {t : Fin 5 → ℝ} (ht : SideQ t) {r : ℝ} (hr : 0 ≤ r) : SideQ (r • t) := by
  obtain ⟨b, hb, rfl⟩ := ht
  exact ⟨r • b, hb.smul hr, (map_smul siteGamma r b).symm⟩

theorem sideQ_zero : SideQ 0 :=
  ⟨0, sideP_zero, (map_zero siteGamma).symm⟩

theorem sideP_finsetSum {ι : Type*} (s : Finset ι) (t : ι → Fin 5 → ℝ)
    (ht : ∀ i ∈ s, SideP (t i)) : SideP (∑ i ∈ s, t i) :=
  Finset.sum_induction _ SideP (fun _ _ => SideP.add) sideP_zero ht

theorem sideQ_finsetSum {ι : Type*} (s : Finset ι) (t : ι → Fin 5 → ℝ)
    (ht : ∀ i ∈ s, SideQ (t i)) : SideQ (∑ i ∈ s, t i) :=
  Finset.sum_induction _ SideQ (fun _ _ => SideQ.add) sideQ_zero ht

/-! ### One step with scalar generators -/

/-- One step of the recursion summed with the weights: scalar generators `(a_i, b_i, c_i)` with
`b_i ≥ 0` and `a_i + b_i - c_i ≥ 0`, qubit tables `R_i` in both cones, atom tables `μ`, `μ'` in
`SideP` and `ν` in `SideQ`, and the identities of the coefficients of `S1`, `T2`, `S3`. -/
structure SlotStep (η : ℝ) where
  /-- The number of generators. -/
  K : ℕ
  /-- The coefficients of `S1`. -/
  a : Fin K → ℝ
  /-- The coefficients of `T2`. -/
  b : Fin K → ℝ
  /-- The coefficients of `-S3`. -/
  c : Fin K → ℝ
  /-- The qubit tables of the generators. -/
  R : Fin K → Fin 5 → ℝ
  /-- The table of the atoms of the coefficient of `S1`. -/
  μ : Fin 5 → ℝ
  /-- The table of the atoms `S3`. -/
  μ' : Fin 5 → ℝ
  /-- The table of the atoms of the coefficient of `T2`. -/
  ν : Fin 5 → ℝ
  b_nonneg : ∀ i, 0 ≤ b i
  node_nonneg : ∀ i, 0 ≤ a i + b i - c i
  R_mem : ∀ i, SideP (R i) ∧ SideQ (R i)
  μ_mem : SideP μ
  μ'_mem : SideP μ'
  ν_mem : SideQ ν
  slot_one : tableOne η = ∑ i, a i • R i + μ
  slot_two : tableTwo η = ∑ i, b i • R i + ν
  slot_three : (2 : ℝ) • tableThree η = ∑ i, c i • R i + μ - μ'

/-- There is no step with scalar generators for `η > 2/3`, whatever the number of generators. -/
theorem false_of_slotStep {η : ℝ} (hη : 2 / 3 < η) (S : SlotStep η) : False := by
  have m1 : 1 = ∑ i, S.a i * mass (S.R i) + mass S.μ := by
    have h := congrArg mass S.slot_one
    simp only [map_add, map_sum, map_smul, smul_eq_mul, mass_tableOne] at h
    exact h
  have m2 : 1 = ∑ i, S.b i * mass (S.R i) + mass S.ν := by
    have h := congrArg mass S.slot_two
    simp only [map_add, map_sum, map_smul, smul_eq_mul, mass_tableTwo] at h
    exact h
  have m3 : 2 = ∑ i, S.c i * mass (S.R i) + mass S.μ - mass S.μ' := by
    have h := congrArg mass S.slot_three
    simp only [map_sub, map_add, map_sum, map_smul, smul_eq_mul, mass_tableThree, mul_one] at h
    exact h
  have e : ∑ i, (S.a i + S.b i - S.c i) * mass (S.R i) =
      ∑ i, S.a i * mass (S.R i) + ∑ i, S.b i * mass (S.R i) - ∑ i, S.c i * mass (S.R i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have t1 : 0 ≤ ∑ i, (S.a i + S.b i - S.c i) * mass (S.R i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (S.node_nonneg i) (S.R_mem i).1.mass_nonneg
  have t2 := S.ν_mem.mass_nonneg
  have t3 := S.μ'_mem.mass_nonneg
  have hν0 : mass S.ν = 0 := by linarith
  obtain ⟨B, hB, hBν⟩ := S.ν_mem
  have hρ : ∀ i, ∃ C : Fin 5 → ℝ, SideP C ∧ S.R i = siteGamma C := fun i => (S.R_mem i).2
  choose C hC hCR using hρ
  have mB : mass B = 0 := by
    have h := mass_siteGamma B
    rw [← hBν, hν0] at h
    linarith
  have hX : SideP (∑ i, S.b i • C i) :=
    sideP_sum _ _ _ (fun i _ => S.b_nonneg i) fun i _ => hC i
  have hR : SideP (∑ i, S.b i • S.R i) :=
    sideP_sum _ _ _ (fun i _ => S.b_nonneg i) fun i _ => (S.R_mem i).1
  have eR : ∑ i, S.b i • S.R i = siteGamma (∑ i, S.b i • C i) := by
    simp only [map_sum, map_smul, hCR]
  have T : tableTwo η = siteGamma (∑ i, S.b i • C i) + siteGamma B := by
    rw [S.slot_two, eR, hBν]
  have f0 := congrFun T 0
  have f3 := congrFun T 3
  have f4 := congrFun T 4
  simp only [Pi.add_apply, tableTwo_apply_zero, siteGamma_apply_zero] at f0
  simp only [Pi.add_apply, tableTwo_apply_three, siteGamma_apply_three] at f3
  simp only [Pi.add_apply, tableTwo_apply_four, siteGamma_apply_four] at f4
  have r3 := hR.three_nonneg
  rw [eR, siteGamma_apply_three] at r3
  have x3 := hX.three_nonneg
  have y4 := hB.four_nonneg
  have yf := hB.form_nonneg 1 3
  rw [mass_apply] at mB
  linarith

/-! ### Generators with values in a second site -/

section Valued

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- One step of the recursion with generators valued in `V`, summed with the weights: slot tables
`E₁ i`, `E₂ i`, `E₃ i` decomposable at the node, qubit tables `R i` in both cones, atoms `aq ⊗ ae`
(of `S1 - S3`), `bq ⊗ be` (of `S1`), `cq ⊗ ce` (of `S3`) with qubit tables in `SideP` and second
tables in `PE`, atoms `nq ⊗ ne` (of `T2`) with qubit tables in `SideQ` and second tables in `QE`,
and the identities of the three slots at every qubit coordinate `k`. -/
structure ValuedStep (PE QE NE : V → Prop) (e₁ e₂ e₃ : V) (η : ℝ) where
  /-- The number of generators. -/
  K : ℕ
  /-- The slot of `S1`. -/
  E₁ : Fin K → V
  /-- The slot of `T2`. -/
  E₂ : Fin K → V
  /-- The slot of `-S3`. -/
  E₃ : Fin K → V
  /-- The qubit tables of the generators. -/
  R : Fin K → Fin 5 → ℝ
  /-- The number of atoms per generator. -/
  n : ℕ
  /-- The qubit tables of the atoms `S1 - S3`. -/
  aq : Fin K → Fin n → Fin 5 → ℝ
  /-- The second tables of the atoms `S1 - S3`. -/
  ae : Fin K → Fin n → V
  /-- The qubit tables of the atoms `S1`. -/
  bq : Fin K → Fin n → Fin 5 → ℝ
  /-- The second tables of the atoms `S1`. -/
  be : Fin K → Fin n → V
  /-- The qubit tables of the atoms `S3`. -/
  cq : Fin K → Fin n → Fin 5 → ℝ
  /-- The second tables of the atoms `S3`. -/
  ce : Fin K → Fin n → V
  /-- The qubit tables of the atoms `T2`. -/
  nq : Fin K → Fin n → Fin 5 → ℝ
  /-- The second tables of the atoms `T2`. -/
  ne : Fin K → Fin n → V
  node : ∀ i, NE (E₁ i + E₂ i - E₃ i)
  R_mem : ∀ i, SideP (R i) ∧ SideQ (R i)
  a_mem : ∀ j r, SideP (aq j r) ∧ PE (ae j r)
  b_mem : ∀ j r, SideP (bq j r) ∧ PE (be j r)
  c_mem : ∀ j r, SideP (cq j r) ∧ PE (ce j r)
  n_mem : ∀ j r, SideQ (nq j r) ∧ QE (ne j r)
  slot_one : ∀ k, tableOne η k • e₁ =
    ∑ i, R i k • E₁ i + ∑ j, ∑ r, (aq j r k • ae j r + bq j r k • be j r)
  slot_two : ∀ k, tableTwo η k • e₂ = ∑ i, R i k • E₂ i + ∑ j, ∑ r, nq j r k • ne j r
  slot_three : ∀ k, (2 * tableThree η k) • e₃ =
    ∑ i, R i k • E₃ i + ∑ j, ∑ r, (aq j r k • ae j r - cq j r k • ce j r)

/-- A recursion certificate with generators valued in `V`: slot tables decomposable at the node,
weights `κ_j ≥ 0` summing the slots to `(e₁, e₂, 2 e₃)`, qubit tables `ρ_ji` in both cones and the
atoms of `ValuedStep`, with the identities of the three slots of each generator for one more use. -/
structure ValuedRecursionCertificate (PE QE NE : V → Prop) (e₁ e₂ e₃ : V) (η : ℝ) where
  /-- The number of generators. -/
  K : ℕ
  /-- The slot of `S1`. -/
  E₁ : Fin K → V
  /-- The slot of `T2`. -/
  E₂ : Fin K → V
  /-- The slot of `-S3`. -/
  E₃ : Fin K → V
  /-- The weights of the generators. -/
  κ : Fin K → ℝ
  /-- The qubit tables of the generators with one use less. -/
  ρ : Fin K → Fin K → Fin 5 → ℝ
  /-- The number of atoms per generator. -/
  n : ℕ
  /-- The qubit tables of the atoms `S1 - S3`. -/
  aq : Fin K → Fin n → Fin 5 → ℝ
  /-- The second tables of the atoms `S1 - S3`. -/
  ae : Fin K → Fin n → V
  /-- The qubit tables of the atoms `S1`. -/
  bq : Fin K → Fin n → Fin 5 → ℝ
  /-- The second tables of the atoms `S1`. -/
  be : Fin K → Fin n → V
  /-- The qubit tables of the atoms `S3`. -/
  cq : Fin K → Fin n → Fin 5 → ℝ
  /-- The second tables of the atoms `S3`. -/
  ce : Fin K → Fin n → V
  /-- The qubit tables of the atoms `T2`. -/
  nq : Fin K → Fin n → Fin 5 → ℝ
  /-- The second tables of the atoms `T2`. -/
  ne : Fin K → Fin n → V
  node : ∀ i, NE (E₁ i + E₂ i - E₃ i)
  κ_nonneg : ∀ j, 0 ≤ κ j
  sum_one : ∑ j, κ j • E₁ j = e₁
  sum_two : ∑ j, κ j • E₂ j = e₂
  sum_three : ∑ j, κ j • E₃ j = (2 : ℝ) • e₃
  ρ_mem : ∀ j i, SideP (ρ j i) ∧ SideQ (ρ j i)
  a_mem : ∀ j r, SideP (aq j r) ∧ PE (ae j r)
  b_mem : ∀ j r, SideP (bq j r) ∧ PE (be j r)
  c_mem : ∀ j r, SideP (cq j r) ∧ PE (ce j r)
  n_mem : ∀ j r, SideQ (nq j r) ∧ QE (ne j r)
  slot_one : ∀ j k, tableOne η k • E₁ j =
    ∑ i, ρ j i k • E₁ i + ∑ r, (aq j r k • ae j r + bq j r k • be j r)
  slot_two : ∀ j k, tableTwo η k • E₂ j = ∑ i, ρ j i k • E₂ i + ∑ r, nq j r k • ne j r
  slot_three : ∀ j k, tableThree η k • E₃ j =
    ∑ i, ρ j i k • E₃ i + ∑ r, (aq j r k • ae j r - cq j r k • ce j r)

variable {PE QE NE : V → Prop} {e₁ e₂ e₃ : V} {η : ℝ}

/-- The weighted sum of the identities of one slot. -/
theorem weighted_slot {K n : ℕ} (κ : Fin K → ℝ) (E : Fin K → V) (ρ : Fin K → Fin K → Fin 5 → ℝ)
    (A : Fin K → Fin n → V) (t : ℝ) (k : Fin 5)
    (h : ∀ j, t • E j = ∑ i, ρ j i k • E i + ∑ r, A j r) :
    t • ∑ j, κ j • E j = ∑ i, (∑ j, κ j • ρ j i) k • E i + ∑ j, ∑ r, κ j • A j r := by
  have e : ∀ j, κ j • (t • E j) = ∑ i, (κ j * ρ j i k) • E i + ∑ r, κ j • A j r := fun j => by
    rw [h j, smul_add, Finset.smul_sum, Finset.smul_sum]
    simp only [smul_smul]
  rw [Finset.smul_sum]
  simp only [smul_comm t]
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_comm]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]

/-- A valued recursion certificate summed with its weights is a valued step. -/
def ValuedRecursionCertificate.toValuedStep (C : ValuedRecursionCertificate PE QE NE e₁ e₂ e₃ η) :
    ValuedStep PE QE NE e₁ e₂ e₃ η where
  K := C.K
  E₁ := C.E₁
  E₂ := C.E₂
  E₃ := C.E₃
  R i := ∑ j, C.κ j • C.ρ j i
  n := C.n
  aq j r := C.κ j • C.aq j r
  ae := C.ae
  bq j r := C.κ j • C.bq j r
  be := C.be
  cq j r := C.κ j • C.cq j r
  ce := C.ce
  nq j r := C.κ j • C.nq j r
  ne := C.ne
  node := C.node
  R_mem i := ⟨sideP_sum _ _ _ (fun j _ => C.κ_nonneg j) fun j _ => (C.ρ_mem j i).1,
    sideQ_finsetSum _ _ fun j _ => (C.ρ_mem j i).2.smul (C.κ_nonneg j)⟩
  a_mem j r := ⟨(C.a_mem j r).1.smul (C.κ_nonneg j), (C.a_mem j r).2⟩
  b_mem j r := ⟨(C.b_mem j r).1.smul (C.κ_nonneg j), (C.b_mem j r).2⟩
  c_mem j r := ⟨(C.c_mem j r).1.smul (C.κ_nonneg j), (C.c_mem j r).2⟩
  n_mem j r := ⟨(C.n_mem j r).1.smul (C.κ_nonneg j), (C.n_mem j r).2⟩
  slot_one k := by
    have h := weighted_slot C.κ C.E₁ C.ρ
      (fun j r => C.aq j r k • C.ae j r + C.bq j r k • C.be j r) (tableOne η k) k
      (fun j => C.slot_one j k)
    rw [C.sum_one] at h
    rw [h]
    simp only [Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]
  slot_two k := by
    have h := weighted_slot C.κ C.E₂ C.ρ (fun j r => C.nq j r k • C.ne j r) (tableTwo η k) k
      (fun j => C.slot_two j k)
    rw [C.sum_two] at h
    rw [h]
    simp only [Pi.smul_apply, smul_eq_mul, smul_smul]
  slot_three k := by
    have h := weighted_slot C.κ C.E₃ C.ρ
      (fun j r => C.aq j r k • C.ae j r - C.cq j r k • C.ce j r) (tableThree η k) k
      (fun j => C.slot_three j k)
    rw [C.sum_three, smul_smul, mul_comm] at h
    rw [h]
    simp only [Pi.smul_apply, smul_eq_mul, smul_sub, smul_smul]

/-- A linear functional on the second site, equal to `1` on `e₁`, `e₂`, `e₃` and nonnegative on
the three cones, carries a valued step with `φ (E₂ i) ≥ 0` to a step with scalar generators. -/
def ValuedStep.toSlotStep (S : ValuedStep PE QE NE e₁ e₂ e₃ η) (φ : V →ₗ[ℝ] ℝ)
    (h₁ : φ e₁ = 1) (h₂ : φ e₂ = 1) (h₃ : φ e₃ = 1) (hP : ∀ v, PE v → 0 ≤ φ v)
    (hQ : ∀ v, QE v → 0 ≤ φ v) (hN : ∀ v, NE v → 0 ≤ φ v) (hb : ∀ i, 0 ≤ φ (S.E₂ i)) :
    SlotStep η where
  K := S.K
  a i := φ (S.E₁ i)
  b i := φ (S.E₂ i)
  c i := φ (S.E₃ i)
  R := S.R
  μ := ∑ j, ∑ r, (φ (S.ae j r) • S.aq j r + φ (S.be j r) • S.bq j r)
  μ' := ∑ j, ∑ r, (φ (S.be j r) • S.bq j r + φ (S.ce j r) • S.cq j r)
  ν := ∑ j, ∑ r, φ (S.ne j r) • S.nq j r
  b_nonneg := hb
  node_nonneg i := by
    have h := hN _ (S.node i)
    rwa [map_sub, map_add] at h
  R_mem := S.R_mem
  μ_mem := sideP_finsetSum _ _ fun j _ => sideP_finsetSum _ _ fun r _ =>
    ((S.a_mem j r).1.smul (hP _ (S.a_mem j r).2)).add
      ((S.b_mem j r).1.smul (hP _ (S.b_mem j r).2))
  μ'_mem := sideP_finsetSum _ _ fun j _ => sideP_finsetSum _ _ fun r _ =>
    ((S.b_mem j r).1.smul (hP _ (S.b_mem j r).2)).add
      ((S.c_mem j r).1.smul (hP _ (S.c_mem j r).2))
  ν_mem := sideQ_finsetSum _ _ fun j _ => sideQ_finsetSum _ _ fun r _ =>
    (S.n_mem j r).1.smul (hQ _ (S.n_mem j r).2)
  slot_one := by
    funext k
    have h := congrArg φ (S.slot_one k)
    simp only [map_add, map_sum, map_smul, smul_eq_mul, h₁, mul_one] at h
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
  slot_two := by
    funext k
    have h := congrArg φ (S.slot_two k)
    simp only [map_add, map_sum, map_smul, smul_eq_mul, h₂, mul_one] at h
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => mul_comm _ _
  slot_three := by
    funext k
    have h := congrArg φ (S.slot_three k)
    simp only [map_add, map_sub, map_sum, map_smul, smul_eq_mul, h₃, mul_one] at h
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring

/-- A valued step with `φ (E₂ i) ≥ 0` for every generator does not exist for `η > 2/3`. -/
theorem ValuedStep.false_of_nonneg (hη : 2 / 3 < η) (S : ValuedStep PE QE NE e₁ e₂ e₃ η)
    (φ : V →ₗ[ℝ] ℝ) (h₁ : φ e₁ = 1) (h₂ : φ e₂ = 1) (h₃ : φ e₃ = 1)
    (hP : ∀ v, PE v → 0 ≤ φ v) (hQ : ∀ v, QE v → 0 ≤ φ v) (hN : ∀ v, NE v → 0 ≤ φ v)
    (hb : ∀ i, 0 ≤ φ (S.E₂ i)) : False :=
  false_of_slotStep hη (S.toSlotStep φ h₁ h₂ h₃ hP hQ hN hb)

/-- Every valued step at `η > 2/3` has a generator whose `T2` slot is negative under `φ`. -/
theorem ValuedStep.exists_neg (hη : 2 / 3 < η) (S : ValuedStep PE QE NE e₁ e₂ e₃ η)
    (φ : V →ₗ[ℝ] ℝ) (h₁ : φ e₁ = 1) (h₂ : φ e₂ = 1) (h₃ : φ e₃ = 1)
    (hP : ∀ v, PE v → 0 ≤ φ v) (hQ : ∀ v, QE v → 0 ≤ φ v) (hN : ∀ v, NE v → 0 ≤ φ v) :
    ∃ i, φ (S.E₂ i) < 0 := by
  by_contra h
  exact S.false_of_nonneg hη φ h₁ h₂ h₃ hP hQ hN fun i => not_lt.mp fun hi => h ⟨i, hi⟩

end Valued

/-! ### The erasure site -/

/-- The label matrix of a table of the erasure site, block diagonal over the seven types. -/
def flagMatrix (t : Fin 33 → ℝ) : Matrix (Fin 13) (Fin 13) ℝ :=
  fun l l' => if eType l = eType l' then t (flagPairIdx l l') else 0

/-- The table cone of the side `x ⊗ conj L` of the erasure site. -/
def FlagP (t : Fin 33 → ℝ) : Prop :=
  (flagMatrix t).PosSemidef

/-- The exchange of the matrix indices of the side `x ⊗ L` of the erasure site, `b ↦ b (36 Γ)`. -/
def flagGamma : (Fin 33 → ℝ) →ₗ[ℝ] Fin 33 → ℝ where
  toFun b := fun h => ∑ i, b i * (gammaE i h : ℝ)
  map_add' s t := by
    funext h
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r t := by
    funext h
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- The table cone of the side `x ⊗ L` of the erasure site. -/
def FlagQ (t : Fin 33 → ℝ) : Prop :=
  ∃ b, FlagP b ∧ t = flagGamma b

/-- The decomposable tables of the erasure site. -/
def FlagNode (t : Fin 33 → ℝ) : Prop :=
  ∃ X Y, FlagP X ∧ FlagQ Y ∧ t = X + Y

/-- The table of `S1` of the half-erasure channel (value `1` at `L = 1`). -/
def eOne : Fin 33 → ℝ := fun h => (fOne h : ℝ) / 8

/-- The table of `T2` of the half-erasure channel. -/
def eTwo : Fin 33 → ℝ := fun h => (fTwo h : ℝ) / 72

/-- The table of `S3` of the half-erasure channel. -/
def eThree : Fin 33 → ℝ := fun h => (fThree h : ℝ) / 4

/-- The weights of the value at `L = 1`, `x = |0⟩`. -/
def evWeight : Fin 33 → ℤ :=
  ![1, 2, 1, 0, 2, 4, 2, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0]

/-- The label vector of the value at `L = 1`, `x = |0⟩`: the labels `0`, `1`, `2` give `1`, `2`,
`1`. -/
def evVec : Fin 13 → ℝ := ![1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The value of a table of the erasure site at `L = 1`, `x = |0⟩`. -/
def evOne : (Fin 33 → ℝ) →ₗ[ℝ] ℝ where
  toFun t := ∑ h, (evWeight h : ℝ) * t h
  map_add' s t := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r t := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring

theorem evOne_apply (t : Fin 33 → ℝ) : evOne t = ∑ h, (evWeight h : ℝ) * t h := rfl

/-- The value at `L = 1` is the label form of `evVec`. -/
theorem evOne_eq_form (t : Fin 33 → ℝ) : evOne t = evVec ⬝ᵥ (flagMatrix t *ᵥ evVec) := by
  simp [evOne_apply, evWeight, evVec, flagMatrix, dotProduct, mulVec, Fin.sum_univ_succ, eType,
    flagPairIdx]
  ring

/-- `36 Γ` maps the weights of the value at `L = 1` to `36` times themselves (one fixed table). -/
theorem gammaE_mul_evWeight :
    ∀ i : Fin 33, ∑ h, gammaE i h * evWeight h = 36 * evWeight i := by
  decide +kernel

theorem evOne_flagGamma (b : Fin 33 → ℝ) : evOne (flagGamma b) = 36 * evOne b := by
  have key : ∀ i, ∑ h, (gammaE i h : ℝ) * (evWeight h : ℝ) = 36 * (evWeight i : ℝ) := fun i => by
    exact_mod_cast gammaE_mul_evWeight i
  simp only [evOne_apply, flagGamma, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ h, (evWeight h : ℝ) * (b i * (gammaE i h : ℝ))
      = b i * ∑ h, (gammaE i h : ℝ) * (evWeight h : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun h _ => by ring
    _ = 36 * ((evWeight i : ℝ) * b i) := by rw [key]; ring

theorem evOne_nonneg_of_flagP {t : Fin 33 → ℝ} (h : FlagP t) : 0 ≤ evOne t := by
  rw [evOne_eq_form]
  have h' := h.dotProduct_mulVec_nonneg evVec
  rwa [star_trivial] at h'

theorem evOne_nonneg_of_flagQ {t : Fin 33 → ℝ} (h : FlagQ t) : 0 ≤ evOne t := by
  obtain ⟨b, hb, rfl⟩ := h
  rw [evOne_flagGamma]
  have := evOne_nonneg_of_flagP hb
  positivity

theorem evOne_nonneg_of_flagNode {t : Fin 33 → ℝ} (h : FlagNode t) : 0 ≤ evOne t := by
  obtain ⟨X, Y, hX, hY, rfl⟩ := h
  rw [map_add]
  exact add_nonneg (evOne_nonneg_of_flagP hX) (evOne_nonneg_of_flagQ hY)

theorem evOne_eOne : evOne eOne = 1 := by
  simp [evOne_apply, eOne, evWeight, fOne, Fin.sum_univ_succ]
  norm_num

theorem evOne_eTwo : evOne eTwo = 1 := by
  simp [evOne_apply, eTwo, evWeight, fTwo, Fin.sum_univ_succ]
  norm_num

theorem evOne_eThree : evOne eThree = 1 := by
  simp [evOne_apply, eThree, evWeight, fThree, Fin.sum_univ_succ]
  norm_num

/-- The coordinate `26` (the label pair `(8, 8)`) is nonnegative on decomposable tables. -/
theorem coord_nonneg_of_flagNode {t : Fin 33 → ℝ} (h : FlagNode t) : 0 ≤ t 26 := by
  obtain ⟨X, Y, hX, ⟨b, hb, rfl⟩, rfl⟩ := h
  have h1 : 0 ≤ flagMatrix X 8 8 := hX.diag_nonneg
  have h2 : 0 ≤ flagMatrix b 10 10 := hb.diag_nonneg
  have h3 : 0 ≤ flagMatrix b 11 11 := hb.diag_nonneg
  have e : flagGamma b 26 = 9 * b 30 + 18 * b 31 := by
    simp [flagGamma, Fin.sum_univ_succ, gammaE]
    ring
  simp [flagMatrix, flagPairIdx] at h1 h2 h3
  rw [Pi.add_apply, e]
  linarith

/-- A scalar generator `(a e₁, b e₂, c e₃)` decomposable at the node has `b ≥ 0` and
`a + b - c ≥ 0`. -/
theorem nonneg_of_flagNode_scalar {a b c : ℝ} (h : FlagNode (a • eOne + b • eTwo - c • eThree)) :
    0 ≤ b ∧ 0 ≤ a + b - c := by
  constructor
  · have h1 := coord_nonneg_of_flagNode h
    simp [eOne, eTwo, eThree, fOne, fTwo, fThree] at h1
    linarith
  · have h1 := evOne_nonneg_of_flagNode h
    rwa [map_sub, map_add, map_smul, map_smul, map_smul, evOne_eOne, evOne_eTwo, evOne_eThree,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one, mul_one] at h1

/-- Every valued step of the erasure site at `η > 2/3` has a generator whose `T2` slot is
negative at `L = 1`. -/
theorem exists_evOne_neg {η : ℝ} (hη : 2 / 3 < η)
    (S : ValuedStep FlagP FlagQ FlagNode eOne eTwo eThree η) : ∃ i, evOne (S.E₂ i) < 0 :=
  S.exists_neg hη evOne evOne_eOne evOne_eTwo evOne_eThree (fun _ => evOne_nonneg_of_flagP)
    (fun _ => evOne_nonneg_of_flagQ) fun _ => evOne_nonneg_of_flagNode

/-- The same at `η = 1 - 4p/3` for every `p < 1/4`. -/
theorem exists_evOne_neg_of_lt {p : ℝ} (hp : p < 1 / 4)
    (S : ValuedStep FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * p / 3)) :
    ∃ i, evOne (S.E₂ i) < 0 :=
  exists_evOne_neg (by linarith) S

/-- Every valued recursion certificate of the erasure site at `p < 1/4` has a generator whose
`T2` slot is negative at `L = 1`. -/
theorem exists_evOne_neg_of_certificate {p : ℝ} (hp : p < 1 / 4)
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * p / 3)) :
    ∃ i, evOne (C.E₂ i) < 0 :=
  exists_evOne_neg_of_lt hp C.toValuedStep

/-- A valued step of the erasure site whose generators are scalar multiples of `e₁`, `e₂`, `e₃`
does not exist for `η > 2/3`. -/
theorem false_of_valuedStep_scalar {η : ℝ} (hη : 2 / 3 < η)
    (S : ValuedStep FlagP FlagQ FlagNode eOne eTwo eThree η)
    (hs : ∀ i, ∃ a b c : ℝ, S.E₁ i = a • eOne ∧ S.E₂ i = b • eTwo ∧ S.E₃ i = c • eThree) :
    False := by
  obtain ⟨i, hi⟩ := exists_evOne_neg hη S
  obtain ⟨a, b, c, h1, h2, h3⟩ := hs i
  have hn := S.node i
  rw [h1, h2, h3] at hn
  have hb := (nonneg_of_flagNode_scalar hn).1
  rw [h2, map_smul, evOne_eTwo, smul_eq_mul, mul_one] at hi
  linarith

/-! ### The plateau -/

/-- The plateau at `p`: the test of `D_p^{⊗m} ⊗ E` for every number of uses. -/
def Plateau (p : ℝ) : Prop :=
  ∀ m : ℕ, SchwarzTest (tensor (krausPow (depolarizing p) m) halfErasure)

/-- The plateau gives the test of every power of `D_p`. -/
theorem schwarzTest_krausPow_of_plateau {p : ℝ} (h : Plateau p) (m : ℕ) :
    SchwarzTest (krausPow (depolarizing p) m) :=
  schwarzTest_of_tensor_right isTracePreserving_halfErasure (h m)

/-- The plateau at `p ∈ [0, 1]` gives the max law at `p`. -/
theorem maxLaw_of_plateau {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : Plateau p) : MaxLaw p :=
  (maxLaw_iff h0 h1).mpr (schwarzTest_krausPow_of_plateau h)

/-- The plateau at `p ≥ 0` gives zero capacity at every `p' ∈ [p, 1]`. -/
theorem zeroCapacity_of_plateau {p p' : ℝ} (h0 : 0 ≤ p) (hpp' : p ≤ p') (hp' : p' ≤ 1)
    (h : Plateau p) : ZeroCapacity p' := by
  by_cases hq : p' ≤ 3 / 4
  · exact zeroCapacity_of_schwarzTest (by linarith) hp'
      (schwarzTest_all_mono h0 hpp' hq (schwarzTest_krausPow_of_plateau h))
  · exact zeroCapacity_of_quarter_le p' (by linarith) hp'

/-- The plateau at one `p ∈ [0, 1/4)` refutes `Statement`. -/
theorem not_statement_of_plateau {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1 / 4) (h : Plateau p) :
    ¬ Statement :=
  not_statement_of_maxLaw h0 h1 (maxLaw_of_plateau h0 (by linarith) h)

end

end HalfErasure

end DepolarizingThreshold
