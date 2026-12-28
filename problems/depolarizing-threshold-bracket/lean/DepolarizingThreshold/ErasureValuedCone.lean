import DepolarizingThreshold.ErasureValuedRecursion
import DepolarizingThreshold.DecomposableQuarter

/-! A valued recursion certificate of the half-erasure node gives the decomposable class at every
number of uses.

For a valued recursion certificate `C` at `η` the value at `L = 1` of the generator `j` on `m`
uses is `x_j^m(f) = (∏ᵢ tableOne η (f i)) evOne (E₁ j) + (∏ᵢ tableTwo η (f i)) evOne (E₂ j)
- (∏ᵢ tableThree η (f i)) evOne (E₃ j)` (`generatorValue`). The three slot identities of `C` at
the first qubit coordinate, read at `L = 1`, give the step
`x_j^{m+1}(c :: g) = Σᵢ ρ_ji(c) x_i^m(g) + Σ_r (atoms)` (`generatorValue_succ`), with the atoms
`aq(c) (Π₁ - Π₃)(g)`, `bq(c) Π₁(g)`, `cq(c) Π₃(g)`, `nq(c) Π₂(g)` weighted by the values at
`L = 1` of their second tables, nonnegative on the three erasure cones.

The label cone `LabelCone m` (coefficient functions `P + Γ^{⊗m} Q` with positive label matrices)
is a convex cone (`LabelCone.add`, `LabelCone.smul`, `LabelCone.sum`). A qubit table on the first
site multiplies the label matrix by its site matrix as a Kronecker factor (`labelMatrix_siteMul`);
a table in `SideP ∩ SideQ` keeps the cone (`LabelCone.siteMul`, through the swap law
`swapImage_siteMul`). For `η ∈ [-1/3, 1]`: `tableThree η = u uᵀ` with `u = (η, (1 - η)/2, 0)`,
`tableOne η - tableThree η = ((1 - η)(1 + 3η)/3) v vᵀ + ((1 - η)/18) w wᵀ` with
`v = (1, -1/2, 0)`, `w = (0, 0, 1)` (`sideP_tableThree`, `sideP_tableOne_sub_tableThree`), and
`tableTwo η` is the swap of `tableOne η / 9` (`sum_gammaNine_tableOne`). So every atom lies in the
cone, and by induction on `m` from the node every `x_j^m` does (`labelCone_generatorValue`). The
weighted sum is `∏ tableOne + ∏ tableTwo - 2 ∏ tableThree` (`decomposableWith_tables`); scaled by
`9` it is `DecomposableAt p m` for every `m` (`ValuedRecursionCertificate.decomposableAt`).

Consequences: one `m` with `¬ DecomposableAt p m` excludes every valued recursion certificate at
`p` (`isEmpty_valuedRecursionCertificate_of_not_decomposableAt`); none exists for
`0 ≤ p ≤ 23567/100000` (`isEmpty_valuedRecursionCertificate_of_le_bracket`).

Tactic marks: `fin_cases` on fixed site tables (nine label entries, five swap entries, five
entries of each of three site vectors, nine entries of each of two site matrices); no `decide`.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker

namespace DepolarizingThreshold

namespace HalfErasure

noncomputable section

/-! ### One qubit site in front of a coefficient function -/

/-- The site matrix of a qubit table is its label matrix on one site. -/
theorem siteMatrix_apply_label (t : Fin 5 → ℝ) (a a' : Fin 3) :
    siteMatrix t a a' = ∑ c, if pairOne c = a ∧ pairTwo c = a' then t c else 0 := by
  fin_cases a <;> fin_cases a' <;> simp [siteMatrix, pairOne, pairTwo, Fin.sum_univ_five]

/-- A qubit table on the first site times a coefficient function on the others: its label matrix
is the Kronecker product of the site matrix and the label matrix, read at the first label and the
remaining labels. -/
theorem labelMatrix_siteMul {m : ℕ} (t : Fin 5 → ℝ) (X : (Fin m → Fin 5) → ℝ) :
    labelMatrix (fun f : Fin (m + 1) → Fin 5 => t (f 0) * X (Fin.tail f)) =
      (siteMatrix t ⊗ₖ labelMatrix X).submatrix (fun ι => (ι 0, Fin.tail ι))
        (fun ι => (ι 0, Fin.tail ι)) := by
  ext ι ι'
  obtain ⟨a, κ, rfl⟩ : ∃ a κ, ι = Fin.cons a κ :=
    ⟨ι 0, Fin.tail ι, (Fin.cons_self_tail ι).symm⟩
  obtain ⟨a', κ', rfl⟩ : ∃ a κ, ι' = Fin.cons a κ :=
    ⟨ι' 0, Fin.tail ι', (Fin.cons_self_tail ι').symm⟩
  simp only [submatrix_apply, kroneckerMap_apply, Fin.cons_zero, Fin.tail_cons,
    siteMatrix_apply_label]
  simp only [labelMatrix, of_apply]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← (Fin.consEquiv (n := m) fun _ => Fin 5).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, pairOne_cons, pairTwo_cons, Fin.cons_inj, Fin.cons_zero]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun g _ => ?_
  have hg : Fin.tail ((Fin.consEquiv (n := m) fun _ => Fin 5) (c, g)) = g :=
    Fin.tail_cons (α := fun _ => Fin 5) c g
  rw [hg]
  by_cases h1 : pairOne c = a <;> by_cases h2 : pairTwo c = a' <;>
    by_cases h3 : (fun i => pairOne (g i)) = κ <;> by_cases h4 : (fun i => pairTwo (g i)) = κ' <;>
    simp [h1, h2, h3, h4]

/-- A table of `SideP` on the first site keeps positive label matrices. -/
theorem posSemidef_labelMatrix_siteMul {m : ℕ} {t : Fin 5 → ℝ} (ht : SideP t)
    {X : (Fin m → Fin 5) → ℝ} (hX : (labelMatrix X).PosSemidef) :
    (labelMatrix (fun f : Fin (m + 1) → Fin 5 => t (f 0) * X (Fin.tail f))).PosSemidef := by
  rw [labelMatrix_siteMul]
  exact (Matrix.PosSemidef.kronecker (show (siteMatrix t).PosSemidef from ht) hX).submatrix _

/-- The exchange matrix of the qubit site is the swap matrix of the decomposable class. -/
theorem gammaD_eq_gammaNine : gammaD = gammaNine := rfl

/-- The swap image of a qubit table on the first site times a coefficient function on the
others. -/
theorem swapImage_siteMul {m : ℕ} (σ : Fin 5 → ℝ) (Q : (Fin m → Fin 5) → ℝ)
    (f : Fin (m + 1) → Fin 5) :
    swapImage (fun g : Fin (m + 1) → Fin 5 => σ (g 0) * Q (Fin.tail g)) f =
      siteGamma σ (f 0) * swapImage Q (Fin.tail f) := by
  obtain ⟨c, h, rfl⟩ : ∃ c h, f = Fin.cons c h := ⟨f 0, Fin.tail f, (Fin.cons_self_tail f).symm⟩
  rw [swapImage_cons]
  simp only [Fin.cons_zero, Fin.tail_cons, siteGamma_apply, gammaD_eq_gammaNine]
  unfold swapImage
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

/-- The product over the sites splits at the first site. -/
theorem prod_succ_tail {m : ℕ} (t : Fin 5 → ℝ) (f : Fin (m + 1) → Fin 5) :
    ∏ i, t (f i) = t (f 0) * ∏ i, t (Fin.tail f i) :=
  Fin.prod_univ_succ _

theorem labelMatrix_zero_fun (m : ℕ) : labelMatrix (fun _ : Fin m → Fin 5 => (0 : ℝ)) = 0 := by
  ext ι ι'
  simp [labelMatrix]

/-- A nonnegative constant on zero sites has a positive label matrix. -/
theorem posSemidef_labelMatrix_const_zero {c : ℝ} (hc : 0 ≤ c) :
    (labelMatrix (fun _ : Fin 0 → Fin 5 => c)).PosSemidef := by
  have h := posSemidef_labelMatrix_of_squares (m := 0) (K := Unit) (fun _ => c) (fun _ _ => 1)
    fun _ => hc
  simpa using h

/-- The product of a table of `SideP` over the sites has a positive label matrix. -/
theorem posSemidef_labelMatrix_prod {t : Fin 5 → ℝ} (ht : SideP t) (m : ℕ) :
    (labelMatrix (fun f : Fin m → Fin 5 => ∏ i, t (f i))).PosSemidef := by
  induction m with
  | zero =>
    have h := posSemidef_labelMatrix_const_zero (c := 1) zero_le_one
    simpa only [Fin.prod_univ_zero] using h
  | succ m ih =>
    rw [show (fun f : Fin (m + 1) → Fin 5 => ∏ i, t (f i)) =
        fun f => t (f 0) * ∏ i, t (Fin.tail f i) from funext fun f => prod_succ_tail t f]
    exact posSemidef_labelMatrix_siteMul (X := fun g => ∏ i, t (g i)) ht ih

/-- The difference of the products of two tables over the sites has a positive label matrix when
the two tables and their difference lie in `SideP`. -/
theorem posSemidef_labelMatrix_prod_sub {s t : Fin 5 → ℝ} (hs : SideP s) (ht : SideP t)
    (hst : SideP (s - t)) (m : ℕ) :
    (labelMatrix (fun f : Fin m → Fin 5 => ∏ i, s (f i) - ∏ i, t (f i))).PosSemidef := by
  induction m with
  | zero =>
    have h := posSemidef_labelMatrix_const_zero (c := 0) le_rfl
    simpa only [Fin.prod_univ_zero, sub_self] using h
  | succ m ih =>
    rw [show (fun f : Fin (m + 1) → Fin 5 => ∏ i, s (f i) - ∏ i, t (f i)) =
        fun f => (s - t) (f 0) * ∏ i, s (Fin.tail f i) +
          t (f 0) * (∏ i, s (Fin.tail f i) - ∏ i, t (Fin.tail f i)) from
      funext fun f => by rw [prod_succ_tail s f, prod_succ_tail t f, Pi.sub_apply]; ring]
    rw [labelMatrix_add]
    exact (posSemidef_labelMatrix_siteMul (X := fun g => ∏ i, s (g i)) hst
      (posSemidef_labelMatrix_prod hs m)).add
      (posSemidef_labelMatrix_siteMul (X := fun g => ∏ i, s (g i) - ∏ i, t (g i)) ht ih)

/-! ### The label cone -/

/-- The label cone on `m` uses: coefficient functions `P + Γ^{⊗m} Q` with positive label
matrices. -/
def LabelCone (m : ℕ) (x : (Fin m → Fin 5) → ℝ) : Prop :=
  ∃ P Q : (Fin m → Fin 5) → ℝ, (labelMatrix P).PosSemidef ∧ (labelMatrix Q).PosSemidef ∧
    ∀ f, x f = P f + swapImage Q f

theorem LabelCone.congr {m : ℕ} {x y : (Fin m → Fin 5) → ℝ} (hx : LabelCone m x)
    (e : ∀ f, x f = y f) : LabelCone m y := by
  obtain ⟨P, Q, hP, hQ, hx⟩ := hx
  exact ⟨P, Q, hP, hQ, fun f => (e f).symm.trans (hx f)⟩

theorem LabelCone.zero (m : ℕ) : LabelCone m (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, fun f => ?_⟩
  · rw [labelMatrix_zero_fun]
    exact PosSemidef.zero
  · rw [labelMatrix_zero_fun]
    exact PosSemidef.zero
  · simp [swapImage]

theorem LabelCone.of_pos {m : ℕ} {x : (Fin m → Fin 5) → ℝ} (h : (labelMatrix x).PosSemidef) :
    LabelCone m x := by
  refine ⟨x, fun _ => 0, h, ?_, fun f => ?_⟩
  · rw [labelMatrix_zero_fun]
    exact PosSemidef.zero
  · simp [swapImage]

theorem LabelCone.of_swap {m : ℕ} {Q : (Fin m → Fin 5) → ℝ} (h : (labelMatrix Q).PosSemidef) :
    LabelCone m (swapImage Q) := by
  refine ⟨fun _ => 0, Q, ?_, h, fun f => (zero_add _).symm⟩
  rw [labelMatrix_zero_fun]
  exact PosSemidef.zero

theorem LabelCone.add {m : ℕ} {x y : (Fin m → Fin 5) → ℝ} (hx : LabelCone m x)
    (hy : LabelCone m y) : LabelCone m (fun f => x f + y f) := by
  obtain ⟨P, Q, hP, hQ, hx⟩ := hx
  obtain ⟨P', Q', hP', hQ', hy⟩ := hy
  refine ⟨fun f => P f + P' f, fun f => Q f + Q' f, ?_, ?_, fun f => ?_⟩
  · rw [labelMatrix_add]
    exact hP.add hP'
  · rw [labelMatrix_add]
    exact hQ.add hQ'
  · have e : swapImage (fun g => Q g + Q' g) f = swapImage Q f + swapImage Q' f := by
      simp only [swapImage, add_mul, Finset.sum_add_distrib]
    beta_reduce
    rw [e, hx f, hy f]
    ring

theorem LabelCone.smul {m : ℕ} {x : (Fin m → Fin 5) → ℝ} (hx : LabelCone m x) {r : ℝ}
    (hr : 0 ≤ r) : LabelCone m (fun f => r * x f) := by
  obtain ⟨P, Q, hP, hQ, hx⟩ := hx
  refine ⟨fun f => r * P f, fun f => r * Q f, ?_, ?_, fun f => ?_⟩
  · rw [labelMatrix_mul]
    exact hP.smul hr
  · rw [labelMatrix_mul]
    exact hQ.smul hr
  · beta_reduce
    rw [swapImage_mul, hx f]
    ring

theorem LabelCone.sum {m : ℕ} {ι : Type*} (s : Finset ι) {x : ι → (Fin m → Fin 5) → ℝ}
    (h : ∀ i ∈ s, LabelCone m (x i)) : LabelCone m (fun f => ∑ i ∈ s, x i f) := by
  have H := Finset.sum_induction x (LabelCone m) (fun a b ha hb => ha.add hb)
    (LabelCone.zero m) h
  exact H.congr fun f => Finset.sum_apply f s x

/-- A table of `SideP ∩ SideQ` on the first site keeps the label cone. -/
theorem LabelCone.siteMul {m : ℕ} {ρ : Fin 5 → ℝ} (hP : SideP ρ) (hQ : SideQ ρ)
    {x : (Fin m → Fin 5) → ℝ} (hx : LabelCone m x) :
    LabelCone (m + 1) (fun f => ρ (f 0) * x (Fin.tail f)) := by
  obtain ⟨σ, hσ, rfl⟩ := hQ
  obtain ⟨P, Q, hP', hQ', hx⟩ := hx
  refine ⟨fun f => siteGamma σ (f 0) * P (Fin.tail f), fun f => σ (f 0) * Q (Fin.tail f),
    posSemidef_labelMatrix_siteMul hP hP', posSemidef_labelMatrix_siteMul hσ hQ', fun f => ?_⟩
  beta_reduce
  rw [swapImage_siteMul σ Q f, hx (Fin.tail f)]
  ring

/-! ### The site tables -/

theorem sideP_tableThree (η : ℝ) : SideP (tableThree η) := by
  have e : siteMatrix (tableThree η) =
      vecMulVec ![η, (1 - η) / 2, 0] (star ![η, (1 - η) / 2, 0]) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [siteMatrix, tableThree, vecMulVec, dThreeZZ, dThreeZO, dThreeOO] <;> ring
  unfold SideP
  rw [e]
  exact posSemidef_vecMulVec_self_star _

theorem sideP_tableOne_sub_tableThree {η : ℝ} (h0 : -1 / 3 ≤ η) (h1 : η ≤ 1) :
    SideP (tableOne η - tableThree η) := by
  have e : siteMatrix (tableOne η - tableThree η) =
      ((1 - η) * (1 + 3 * η) / 3) • vecMulVec ![1, -1 / 2, 0] (star ![1, -1 / 2, 0]) +
        ((1 - η) / 18) • vecMulVec ![0, 0, 1] (star ![0, 0, 1]) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [siteMatrix, tableOne, tableThree, vecMulVec, dOneZero, dOneOne, dThreeZZ, dThreeZO,
        dThreeOO] <;> ring
  unfold SideP
  rw [e]
  exact ((posSemidef_vecMulVec_self_star _).smul
    (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num))).add
    ((posSemidef_vecMulVec_self_star _).smul (by linarith))

theorem sideP_tableOne {η : ℝ} (h0 : -1 / 3 ≤ η) (h1 : η ≤ 1) : SideP (tableOne η) := by
  have h := (sideP_tableOne_sub_tableThree h0 h1).add (sideP_tableThree η)
  rwa [sub_add_cancel] at h

/-- `tableTwo η` is the swap of `tableOne η / 9` (fixed table of five entries). -/
theorem sum_gammaNine_tableOne (η : ℝ) (k : Fin 5) :
    ∑ c, ((1 / 9 : ℝ) • tableOne η) c * (gammaNine c k : ℝ) = tableTwo η k := by
  fin_cases k <;>
    simp [tableOne, tableTwo, gammaNine, dOneZero, dOneOne, dTwoZero, dTwoOne,
      Fin.sum_univ_five] <;> ring

/-- An atom of `T2` with a qubit table of `SideQ` on the first site lies in the label cone. -/
theorem labelCone_tableTwo_atom {η : ℝ} (h0 : -1 / 3 ≤ η) (h1 : η ≤ 1) {m : ℕ} {q : Fin 5 → ℝ}
    (hq : SideQ q) : LabelCone (m + 1) (fun f => q (f 0) * ∏ i, tableTwo η (Fin.tail f i)) := by
  obtain ⟨b, hb, rfl⟩ := hq
  have hb' : SideP ((1 / 9 : ℝ) • tableOne η) := (sideP_tableOne h0 h1).smul (by norm_num)
  refine (LabelCone.of_swap (posSemidef_labelMatrix_siteMul hb
    (posSemidef_labelMatrix_prod hb' m))).congr fun f => ?_
  rw [swapImage_siteMul b (fun g => ∏ i, ((1 / 9 : ℝ) • tableOne η) (g i)) f, swapImage_prod]
  simp only [sum_gammaNine_tableOne]

theorem nine_mul_tableOne (η : ℝ) : (fun g => 9 * tableOne η g) = siteVecOne η := by
  funext g
  fin_cases g <;> simp [tableOne, siteVecOne, dOneZero, dOneOne] <;> ring

theorem nine_mul_tableTwo (η : ℝ) : (fun g => 9 * tableTwo η g) = siteVecTwo η := by
  funext g
  fin_cases g <;> simp [tableTwo, siteVecTwo, dTwoZero, dTwoOne] <;> ring

theorem nine_mul_tableThree (η : ℝ) : (fun g => 9 * tableThree η g) = siteVecThree η := by
  funext g
  fin_cases g <;> simp [tableThree, siteVecThree, dThreeZZ, dThreeZO, dThreeOO] <;> ring

/-! ### The generators of a certificate on `m` uses -/

variable {η : ℝ}

/-- The value at `L = 1` of the generator `j` of a valued recursion certificate on `m` uses. -/
def ValuedRecursionCertificate.generatorValue
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree η) (m : ℕ)
    (j : Fin C.K) (f : Fin m → Fin 5) : ℝ :=
  (∏ i, tableOne η (f i)) * evOne (C.E₁ j) + (∏ i, tableTwo η (f i)) * evOne (C.E₂ j) -
    (∏ i, tableThree η (f i)) * evOne (C.E₃ j)

/-- The step of the generators: the slot identities at the first qubit coordinate. -/
theorem ValuedRecursionCertificate.generatorValue_succ
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree η) (m : ℕ)
    (j : Fin C.K) (f : Fin (m + 1) → Fin 5) :
    C.generatorValue (m + 1) j f =
      ∑ i, C.ρ j i (f 0) * C.generatorValue m i (Fin.tail f) +
        ∑ r, (evOne (C.ae j r) * (C.aq j r (f 0) *
            (∏ i, tableOne η (Fin.tail f i) - ∏ i, tableThree η (Fin.tail f i))) +
          evOne (C.be j r) * (C.bq j r (f 0) * ∏ i, tableOne η (Fin.tail f i)) +
          evOne (C.ce j r) * (C.cq j r (f 0) * ∏ i, tableThree η (Fin.tail f i)) +
          evOne (C.ne j r) * (C.nq j r (f 0) * ∏ i, tableTwo η (Fin.tail f i))) := by
  have h1 := congrArg evOne (C.slot_one j (f 0))
  have h2 := congrArg evOne (C.slot_two j (f 0))
  have h3 := congrArg evOne (C.slot_three j (f 0))
  simp only [map_add, map_sub, map_sum, map_smul, smul_eq_mul] at h1 h2 h3
  simp only [ValuedRecursionCertificate.generatorValue]
  rw [prod_succ_tail (tableOne η) f, prod_succ_tail (tableTwo η) f,
    prod_succ_tail (tableThree η) f]
  set A := ∏ i, tableOne η (Fin.tail f i)
  set B := ∏ i, tableTwo η (Fin.tail f i)
  set D := ∏ i, tableThree η (Fin.tail f i)
  have hI : ∑ i, C.ρ j i (f 0) * (A * evOne (C.E₁ i) + B * evOne (C.E₂ i) - D * evOne (C.E₃ i)) =
      A * ∑ i, C.ρ j i (f 0) * evOne (C.E₁ i) + B * ∑ i, C.ρ j i (f 0) * evOne (C.E₂ i) -
        D * ∑ i, C.ρ j i (f 0) * evOne (C.E₃ i) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hR : ∑ r, (evOne (C.ae j r) * (C.aq j r (f 0) * (A - D)) +
        evOne (C.be j r) * (C.bq j r (f 0) * A) + evOne (C.ce j r) * (C.cq j r (f 0) * D) +
        evOne (C.ne j r) * (C.nq j r (f 0) * B)) =
      A * ∑ r, (C.aq j r (f 0) * evOne (C.ae j r) + C.bq j r (f 0) * evOne (C.be j r)) +
        B * ∑ r, C.nq j r (f 0) * evOne (C.ne j r) -
        D * ∑ r, (C.aq j r (f 0) * evOne (C.ae j r) - C.cq j r (f 0) * evOne (C.ce j r)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hI, hR]
  linear_combination A * h1 + B * h2 - D * h3

/-- Every generator of a valued recursion certificate at `η ∈ [-1/3, 1]` lies in the label cone
on every number of uses, by induction from the node. -/
theorem ValuedRecursionCertificate.labelCone_generatorValue
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree η)
    (h0 : -1 / 3 ≤ η) (h1 : η ≤ 1) (m : ℕ) (j : Fin C.K) :
    LabelCone m (C.generatorValue m j) := by
  induction m generalizing j with
  | zero =>
    have hv : 0 ≤ evOne (C.E₁ j + C.E₂ j - C.E₃ j) := evOne_nonneg_of_flagNode (C.node j)
    refine (LabelCone.of_pos (posSemidef_labelMatrix_const_zero hv)).congr fun f => ?_
    simp only [ValuedRecursionCertificate.generatorValue, Fin.prod_univ_zero, one_mul, map_add,
      map_sub]
  | succ m ih =>
    have hA := posSemidef_labelMatrix_prod (sideP_tableOne h0 h1) m
    have hC := posSemidef_labelMatrix_prod (sideP_tableThree η) m
    have hD := posSemidef_labelMatrix_prod_sub (sideP_tableOne h0 h1) (sideP_tableThree η)
      (sideP_tableOne_sub_tableThree h0 h1) m
    refine LabelCone.congr ?_ fun f => (C.generatorValue_succ m j f).symm
    refine LabelCone.add (LabelCone.sum _ fun i _ =>
      LabelCone.siteMul (C.ρ_mem j i).1 (C.ρ_mem j i).2 (ih i)) (LabelCone.sum _ fun r _ => ?_)
    refine LabelCone.add (LabelCone.add (LabelCone.add ?_ ?_) ?_) ?_
    · exact (LabelCone.of_pos (posSemidef_labelMatrix_siteMul (C.a_mem j r).1 hD)).smul
        (evOne_nonneg_of_flagP (C.a_mem j r).2)
    · exact (LabelCone.of_pos (posSemidef_labelMatrix_siteMul (C.b_mem j r).1 hA)).smul
        (evOne_nonneg_of_flagP (C.b_mem j r).2)
    · exact (LabelCone.of_pos (posSemidef_labelMatrix_siteMul (C.c_mem j r).1 hC)).smul
        (evOne_nonneg_of_flagP (C.c_mem j r).2)
    · exact (labelCone_tableTwo_atom h0 h1 (C.n_mem j r).1).smul
        (evOne_nonneg_of_flagQ (C.n_mem j r).2)

/-- A valued recursion certificate at `η ∈ [-1/3, 1]` gives the decomposable class of the site
tables on every number of uses. -/
theorem ValuedRecursionCertificate.decomposableWith_tables
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree η)
    (h0 : -1 / 3 ≤ η) (h1 : η ≤ 1) (m : ℕ) :
    DecomposableWith (tableOne η) (tableTwo η) (tableThree η) m := by
  obtain ⟨P, Q, hP, hQ, hW⟩ := LabelCone.sum Finset.univ fun j _ =>
    (C.labelCone_generatorValue h0 h1 m j).smul (C.κ_nonneg j)
  refine ⟨P, Q, hP, hQ, fun f => ?_⟩
  rw [← hW f]
  have e1 := congrArg evOne C.sum_one
  have e2 := congrArg evOne C.sum_two
  have e3 := congrArg evOne C.sum_three
  simp only [map_sum, map_smul, smul_eq_mul, evOne_eOne, evOne_eTwo, evOne_eThree, mul_one]
    at e1 e2 e3
  simp only [ValuedRecursionCertificate.generatorValue]
  have hS : ∑ j, C.κ j * ((∏ i, tableOne η (f i)) * evOne (C.E₁ j) +
        (∏ i, tableTwo η (f i)) * evOne (C.E₂ j) - (∏ i, tableThree η (f i)) * evOne (C.E₃ j)) =
      (∏ i, tableOne η (f i)) * ∑ j, C.κ j * evOne (C.E₁ j) +
        (∏ i, tableTwo η (f i)) * ∑ j, C.κ j * evOne (C.E₂ j) -
        (∏ i, tableThree η (f i)) * ∑ j, C.κ j * evOne (C.E₃ j) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hS, e1, e2, e3]
  ring

/-- A valued recursion certificate at `η = 1 - 4p/3`, `p ∈ [0, 1]`, gives `DecomposableAt p m` for
every `m`. -/
theorem ValuedRecursionCertificate.decomposableAt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (C : ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * p / 3))
    (m : ℕ) : DecomposableAt p m := by
  have h := decomposableWith_smul (s := 9) (by norm_num)
    (C.decomposableWith_tables (by linarith) (by linarith) m)
  rw [nine_mul_tableOne, nine_mul_tableTwo, nine_mul_tableThree] at h
  exact h

/-- One number of uses outside the decomposable class at `p ∈ [0, 1]` excludes every valued
recursion certificate at `p`. -/
theorem isEmpty_valuedRecursionCertificate_of_not_decomposableAt {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {m : ℕ} (h : ¬ DecomposableAt p m) :
    IsEmpty (ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * p / 3)) :=
  ⟨fun C => h (C.decomposableAt hp0 hp1 m)⟩

/-- There is no valued recursion certificate of the half-erasure node at any
`p ∈ [0, 23567/100000]`. -/
theorem isEmpty_valuedRecursionCertificate_of_le_bracket {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 23567 / 100000) :
    IsEmpty (ValuedRecursionCertificate FlagP FlagQ FlagNode eOne eTwo eThree (1 - 4 * p / 3)) :=
  isEmpty_valuedRecursionCertificate_of_not_decomposableAt hp0 (by linarith)
    (not_decomposableAt_of_le_bracket hp (le_refl 6))

end

end HalfErasure

end DepolarizingThreshold
