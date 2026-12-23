import Mathlib
import HadwigerAndPlane.CutForms

set_option autoImplicit false

/-!
# The prescribed self-frame Gram matrix `E`

The objects of Section 2 of the preprint (OpenAI, "A counterexample to Hadwiger's conjecture",
23 September 2026) are read as literature and credited. Definitions and proofs are ours, from
mathlib alone; the Lean code of the claim is not used.

* `frobL`, `bilL` (the pairing `⟨A, M⟩` and the form `vᵀ A v'` as linear maps in `A`),
  `frob_single`, `bil_single`, `frob_pointMoment` (`⟨A, v vᵀ⟩ = vᵀ A v`).
* `mono1` (the selector monomial `{ρ}`, available because `j_* ≥ 1`, Section 2), `etaGram` (the
  ordered tester matrices of `η`) with `frob_etaGram` (`⟨etaGram, M⟩ = η(M)`), `eSharp` with
  `eSharp_eval` (eq:E-sharp, Section 2) and `eSharp_eval_self` (Section 2),
  `eGram = etaGram + eSharp` with `eGram_moments` (eq:E-moments, Section 2) and `eGram_zBlock`
  (Section 2).
-/

namespace HadwigerAndPlane

open Matrix

section CutGram

variable {α : Type*} [Fintype α]

/-- The pairing `A ↦ ⟨A, M⟩` as a linear map. -/
def frobL (M : Matrix α α (ZMod 2)) : Matrix α α (ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun A := frob A M
  map_add' A B := by simp only [frob, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r A := by
    simp only [frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, RingHom.id_apply]

/-- The form `A ↦ vᵀ A v'` as a linear map. -/
def bilL (v v' : α → ZMod 2) : Matrix α α (ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun A := ∑ a, ∑ c, v a * A a c * v' c
  map_add' A B := by simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r A := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem frobL_apply (M A : Matrix α α (ZMod 2)) : frobL M A = frob A M := rfl

theorem bilL_apply (v v' : α → ZMod 2) (A : Matrix α α (ZMod 2)) :
    bilL v v' A = ∑ a, ∑ c, v a * A a c * v' c := rfl

theorem frob_single [DecidableEq α] (a₀ c₀ : α) (r : ZMod 2) (M : Matrix α α (ZMod 2)) :
    frob (single a₀ c₀ r) M = r * M a₀ c₀ := by
  unfold frob
  rw [Finset.sum_eq_single a₀ (fun a _ ha => Finset.sum_eq_zero fun c _ => by
      rw [single_apply_of_row_ne (Ne.symm ha), zero_mul]) (by simp),
    Finset.sum_eq_single c₀ (fun c _ hc => by
      rw [single_apply_of_col_ne a₀ a₀ (Ne.symm hc), zero_mul]) (by simp),
    single_apply_same]

theorem bil_single [DecidableEq α] (v v' : α → ZMod 2) (a₀ c₀ : α) (r : ZMod 2) :
    bilL v v' (single a₀ c₀ r) = v a₀ * r * v' c₀ := by
  rw [bilL_apply, Finset.sum_eq_single a₀ (fun a _ ha => Finset.sum_eq_zero fun c _ => by
      rw [single_apply_of_row_ne (Ne.symm ha), mul_zero, zero_mul]) (by simp),
    Finset.sum_eq_single c₀ (fun c _ hc => by
      rw [single_apply_of_col_ne a₀ a₀ (Ne.symm hc), mul_zero, zero_mul]) (by simp),
    single_apply_same]

/-- `⟨A, v vᵀ⟩ = vᵀ A v`. -/
theorem frob_vecMulVec (A : Matrix α α (ZMod 2)) (v : α → ZMod 2) :
    frob A (vecMulVec v v) = bilL v v A := by
  rw [bilL_apply, frob]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by
    rw [vecMulVec_apply]
    ring

theorem frob_add_right (A M M' : Matrix α α (ZMod 2)) : frob A (M + M') = frob A M + frob A M' := by
  simp only [frob, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem frob_smul_right (A M : Matrix α α (ZMod 2)) (r : ZMod 2) :
    frob A (r • M) = r * frob A M := by
  simp only [frob, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem frob_zero_right (A : Matrix α α (ZMod 2)) : frob A 0 = 0 := by
  simp [frob]

variable {g n b j r₀ : ℕ}

/-- The selector monomial `{ρ}` (degree `1 ≤ j_*`, Section 2). -/
def mono1 (hj : 1 ≤ j) (ρ : Fin b) : SelMono b j := ⟨{ρ}, by simpa using hj⟩

theorem selEval_mono1 (hj : 1 ≤ j) (s : Fin b → ZMod 2) (ρ : Fin b) :
    selEval s (mono1 hj ρ) = s ρ := by
  simp [selEval, mono1]

/-- The base coordinate `#_i` (block `Sum.inr 1`). -/
abbrev sharpC (g : ℕ) {n : ℕ} (i : Fin n) : BaseCoord g n := (Sum.inr 1, i)

/-- The ordered tester matrices of `η` (Section 2). -/
def etaGram [NeZero g] (j : ℕ) (pr : Fin r₀ → Fin n × Fin n) :
    Matrix (Coord g n b j) (Coord g n b j) (ZMod 2) :=
  (∑ d : ZMod g, ∑ t : ZMod g, ∑ ρ, single (sel0, some (Sum.inl (d, t), (pr ρ).1))
      (sel0, some (Sum.inl (d, t), (pr ρ).2)) 1) +
    ∑ ρ, single (sel0, some (Sum.inr 0, (pr ρ).1)) (sel0, some (Sum.inr 0, (pr ρ).2)) 1

/-- `⟨etaGram, M⟩ = η(M)` for every matrix `M`. -/
theorem frob_etaGram [NeZero g] (pr : Fin r₀ → Fin n × Fin n)
    (M : Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)) :
    frob (etaGram j pr) M = eta g j pr M := by
  rw [← frobL_apply, etaGram]
  simp only [map_add, map_sum, frobL_apply, frob_single, one_mul, eta, etaO, etaDT, etaS,
    LinearMap.add_apply, LinearMap.sum_apply, tester_apply]

/-- `E^#` (eq:E-sharp, Section 2), for `n × n` matrices `M_ρ` given as data. -/
def eSharp [NeZero g] (hj : 1 ≤ j) (Ms : Fin b → Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Coord g n b j) (Coord g n b j) (ZMod 2) :=
  ∑ ρ, ∑ i, ∑ i', (single (mono1 hj ρ, some (sharpC g i)) (sel0, some (sharpC g i')) (Ms ρ i i') +
    single (sel0, some (sharpC g i)) (mono1 hj ρ, some (sharpC g i')) (Ms ρ i i'))

/-- eq:E-sharp (Section 2): `v(s,z)ᵀ E^# v(s',z') = ∑_ρ (s_ρ + s'_ρ) z_#ᵀ M_ρ z'_#`. -/
theorem eSharp_eval [NeZero g] (hj : 1 ≤ j) (Ms : Fin b → Matrix (Fin n) (Fin n) (ZMod 2))
    (s s' : Fin b → ZMod 2) (z z' : BaseCoord g n → ZMod 2) :
    bilL (pointVec s z) (pointVec s' z') (eSharp (g := g) hj Ms) =
      ∑ ρ, (s ρ + s' ρ) * ∑ i, ∑ i', z (sharpC g i) * Ms ρ i i' * z' (sharpC g i') := by
  rw [eSharp]
  simp only [map_sum, map_add, bil_single, pointVec, selEval_mono1, selEval_sel0, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun i' _ => by ring

/-- `E^#` vanishes when the two point inputs coincide (Section 2). -/
theorem eSharp_eval_self [NeZero g] (hj : 1 ≤ j) (Ms : Fin b → Matrix (Fin n) (Fin n) (ZMod 2))
    (s : Fin b → ZMod 2) (z : BaseCoord g n → ZMod 2) :
    bilL (pointVec s z) (pointVec s z) (eSharp (g := g) hj Ms) = 0 := by
  rw [eSharp_eval]
  exact Finset.sum_eq_zero fun ρ _ => by rw [CharTwo.add_self_eq_zero, zero_mul]

/-- The prescribed self-frame Gram matrix `E` (Section 2). -/
def eGram [NeZero g] (hj : 1 ≤ j) (pr : Fin r₀ → Fin n × Fin n)
    (Ms : Fin b → Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Coord g n b j) (Coord g n b j) (ZMod 2) :=
  etaGram j pr + eSharp hj Ms

/-- eq:E-moments (Section 2): `⟨E, w⟩ = η(w)` for every `w ∈ W`. -/
theorem eGram_moments [NeZero g] (hj : 1 ≤ j) (pr : Fin r₀ → Fin n × Fin n)
    (Ms : Fin b → Matrix (Fin n) (Fin n) (ZMod 2))
    {w : Matrix (Coord g n b j) (Coord g n b j) (ZMod 2)} (hw : w ∈ momentSpace g n b j) :
    frob (eGram hj pr Ms) w = eta g j pr w := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, z, rfl⟩ := hx
    rw [eGram, ← frobL_apply, map_add, frobL_apply, frobL_apply, frob_etaGram, pointMoment,
      frob_vecMulVec, eSharp_eval_self, add_zero]
  | zero => rw [frob_zero_right, map_zero]
  | add x y _ _ hx hy => rw [frob_add_right, hx, hy, map_add]
  | smul r x _ hx => rw [frob_smul_right, hx, map_smul, smul_eq_mul]

/-- The `Z`-block does not occur in `E` (Section 2); `Z` is the block `Sum.inr 2`. -/
theorem eGram_zBlock [NeZero g] (hj : 1 ≤ j) (pr : Fin r₀ → Fin n × Fin n)
    (Ms : Fin b → Matrix (Fin n) (Fin n) (ZMod 2)) (u : SelMono b j) (i : Fin n)
    (c : Coord g n b j) :
    eGram hj pr Ms (u, some (Sum.inr 2, i)) c = 0 ∧
      eGram hj pr Ms c (u, some (Sum.inr 2, i)) = 0 := by
  constructor <;>
  simp [eGram, etaGram, eSharp, Matrix.sum_apply, Matrix.add_apply, Matrix.single, sharpC]

end CutGram

end HadwigerAndPlane
