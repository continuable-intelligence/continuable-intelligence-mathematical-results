import DepolarizingThreshold.WeightOne

/-! The block law for the Schwarz test of tensor powers.

An operator on `m` qubits is supported on a site set `S` (`SupportedOn`) when it lies in the
span of the string operators that act as the identity off `S`. For a trace-preserving Kraus
family `K` on one qubit, two operators with disjoint supports commute and the Heisenberg map of
`K^{⊗m}` is multiplicative on their product (`adjointMap_krausPow_mul_of_disjoint`). Hence the
Schwarz form of `K^{⊗m}` splits over pairwise disjoint blocks (`schwarzForm_blocks`), for every
`m`: a sum over disjoint blocks violates the test only if one block already does
(`schwarzForm_blocks_posSemidef`). The weight-one law is the instance `S_i = {i}`
(`schwarzForm_weightOne_of_blocks`). -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder MatrixOrder

namespace DepolarizingThreshold

section BlockLaw

variable {m : ℕ}

/-- String operators that act as the identity off the site set `S`. -/
def blockGen (S : Finset (Fin m)) : Set (Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :=
  {B | ∃ X : Fin m → Matrix (Fin 2) (Fin 2) ℂ, (∀ l ∉ S, X l = 1) ∧ B = tensorStr X}

/-- `A` is supported on the site set `S`: a linear combination of strings that are the identity
off `S`. -/
def SupportedOn (S : Finset (Fin m)) (A : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) : Prop :=
  A ∈ Submodule.span ℂ (blockGen S)

theorem SupportedOn.conjTranspose {S : Finset (Fin m)}
    {A : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ} (hA : SupportedOn S A) : SupportedOn S Aᴴ := by
  unfold SupportedOn at hA ⊢
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X, hX, rfl⟩ := hx
    refine Submodule.subset_span ⟨fun l => (X l)ᴴ, fun l hl => ?_, tensorStr_conjTranspose X⟩
    change (X l)ᴴ = 1
    rw [hX l hl, conjTranspose_one]
  | zero => rw [conjTranspose_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [conjTranspose_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [conjTranspose_smul]; exact Submodule.smul_mem _ _ hx

theorem siteOp_supportedOn (i : Fin m) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    SupportedOn {i} (siteOp i X) :=
  Submodule.subset_span ⟨Pi.mulSingle i X, fun l hl => by
    rw [Finset.mem_singleton] at hl
    simp [hl], rfl⟩

theorem tensorStr_mul_comm_of_disjoint {S T : Finset (Fin m)} (h : Disjoint S T)
    {X Y : Fin m → Matrix (Fin 2) (Fin 2) ℂ} (hX : ∀ l ∉ S, X l = 1) (hY : ∀ l ∉ T, Y l = 1) :
    tensorStr X * tensorStr Y = tensorStr Y * tensorStr X := by
  rw [tensorStr_mul, tensorStr_mul]
  congr 1
  funext l
  by_cases hl : l ∈ S
  · rw [hY l (Finset.disjoint_left.mp h hl), Matrix.mul_one, Matrix.one_mul]
  · rw [hX l hl, Matrix.mul_one, Matrix.one_mul]

/-- Operators with disjoint supports commute. -/
theorem mul_comm_of_disjoint {S T : Finset (Fin m)} (h : Disjoint S T)
    {A B : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ} (hA : SupportedOn S A)
    (hB : SupportedOn T B) : A * B = B * A := by
  unfold SupportedOn at hA hB
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X, hX, rfl⟩ := hx
    induction hB using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨Y, hY, rfl⟩ := hy
      exact tensorStr_mul_comm_of_disjoint h hX hY
    | zero => rw [Matrix.mul_zero, Matrix.zero_mul]
    | add y z _ _ hy hz => rw [Matrix.mul_add, Matrix.add_mul, hy, hz]
    | smul c y _ hy => rw [Matrix.mul_smul, Matrix.smul_mul, hy]
  | zero => rw [Matrix.mul_zero, Matrix.zero_mul]
  | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
  | smul c x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]

variable {κ : Type*} [Fintype κ] {K : κ → Matrix (Fin 2) (Fin 2) ℂ}

theorem adjointMap_zero {α β : Type*} [Fintype β] (N : κ → Matrix β α ℂ) :
    adjointMap N 0 = 0 := by
  simp [adjointMap]

theorem adjointMap_tensorStr_mul_of_disjoint (hK : IsTracePreserving K) {S T : Finset (Fin m)}
    (h : Disjoint S T) {X Y : Fin m → Matrix (Fin 2) (Fin 2) ℂ} (hX : ∀ l ∉ S, X l = 1)
    (hY : ∀ l ∉ T, Y l = 1) :
    adjointMap (krausPow K m) (tensorStr X * tensorStr Y) =
      adjointMap (krausPow K m) (tensorStr X) * adjointMap (krausPow K m) (tensorStr Y) := by
  rw [tensorStr_mul, adjointMap_krausPow_tensorStr, adjointMap_krausPow_tensorStr,
    adjointMap_krausPow_tensorStr, tensorStr_mul]
  congr 1
  funext l
  by_cases hl : l ∈ S
  · rw [hY l (Finset.disjoint_left.mp h hl), Matrix.mul_one, adjointMap_one hK, Matrix.mul_one]
  · rw [hX l hl, Matrix.one_mul, adjointMap_one hK, Matrix.one_mul]

/-- The Heisenberg map of `K^{⊗m}` is multiplicative on operators with disjoint supports. -/
theorem adjointMap_krausPow_mul_of_disjoint (hK : IsTracePreserving K) {S T : Finset (Fin m)}
    (h : Disjoint S T) {A B : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ} (hA : SupportedOn S A)
    (hB : SupportedOn T B) :
    adjointMap (krausPow K m) (A * B) =
      adjointMap (krausPow K m) A * adjointMap (krausPow K m) B := by
  unfold SupportedOn at hA hB
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X, hX, rfl⟩ := hx
    induction hB using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨Y, hY, rfl⟩ := hy
      exact adjointMap_tensorStr_mul_of_disjoint hK h hX hY
    | zero => rw [Matrix.mul_zero, adjointMap_zero, Matrix.mul_zero]
    | add y z _ _ hy hz =>
      rw [Matrix.mul_add, adjointMap_add, adjointMap_add, Matrix.mul_add, hy, hz]
    | smul c y _ hy =>
      rw [Matrix.mul_smul, adjointMap_smul, adjointMap_smul, Matrix.mul_smul, hy]
  | zero => rw [Matrix.zero_mul, adjointMap_zero, Matrix.zero_mul]
  | add x y _ _ hx hy =>
    rw [Matrix.add_mul, adjointMap_add, adjointMap_add, Matrix.add_mul, hx, hy]
  | smul c x _ hx =>
    rw [Matrix.smul_mul, adjointMap_smul, adjointMap_smul, Matrix.smul_mul, hx]

/-- The block law: over pairwise disjoint blocks the Schwarz form of `K^{⊗m}` splits, for every
`m`; the cross terms of two blocks cancel. -/
theorem schwarzForm_blocks (hK : IsTracePreserving K) {ι : Type*} [Fintype ι]
    (S : ι → Finset (Fin m)) (hS : Pairwise fun i j => Disjoint (S i) (S j))
    (A : ι → Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (hA : ∀ i, SupportedOn (S i) (A i)) :
    schwarzForm (krausPow K m) (∑ i, A i) = ∑ i, schwarzForm (krausPow K m) (A i) := by
  classical
  have hterm : ∀ i j : ι,
      adjointMap (krausPow K m) (A i * (A j)ᴴ) + adjointMap (krausPow K m) ((A j)ᴴ * A i) -
        (2 : ℂ) • (adjointMap (krausPow K m) (A i) * (adjointMap (krausPow K m) (A j))ᴴ) =
      if i = j then schwarzForm (krausPow K m) (A i) else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      simp only [schwarzForm, adjointMap_add]
    · have hc := mul_comm_of_disjoint (hS hij) (hA i) (hA j).conjTranspose
      have hm := adjointMap_krausPow_mul_of_disjoint hK (hS hij) (hA i) (hA j).conjTranspose
      rw [← hc, hm, adjointMap_conjTranspose, two_smul]
      abel
  unfold schwarzForm
  rw [adjointMap_sum, conjTranspose_sum, conjTranspose_sum, Finset.sum_mul_sum,
    Finset.sum_mul_sum, Finset.sum_mul_sum, adjointMap_add, adjointMap_sum, adjointMap_sum]
  simp only [adjointMap_sum]
  rw [Finset.sum_comm (f := fun i j =>
    adjointMap (krausPow K m) ((A i)ᴴ * A j))]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, hterm,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

/-- Disjoint blocks that pass the test give a sum that passes it, for every `m`. -/
theorem schwarzForm_blocks_posSemidef (hK : IsTracePreserving K) {ι : Type*} [Fintype ι]
    (S : ι → Finset (Fin m)) (hS : Pairwise fun i j => Disjoint (S i) (S j))
    (A : ι → Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (hA : ∀ i, SupportedOn (S i) (A i))
    (hP : ∀ i, (schwarzForm (krausPow K m) (A i)).PosSemidef) :
    (schwarzForm (krausPow K m) (∑ i, A i)).PosSemidef := by
  rw [schwarzForm_blocks hK S hS A hA]
  exact posSemidef_sum _ fun i _ => hP i

/-- The weight-one law is the instance `S_i = {i}` of the block law. -/
theorem schwarzForm_weightOne_of_blocks (hK : IsTracePreserving K)
    (X : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    schwarzForm (krausPow K m) (∑ i, siteOp i (X i)) =
      ∑ i, schwarzForm (krausPow K m) (siteOp i (X i)) :=
  schwarzForm_blocks hK (fun i => {i}) (fun _ _ hij => Finset.disjoint_singleton.mpr hij)
    (fun i => siteOp i (X i)) fun i => siteOp_supportedOn i (X i)

end BlockLaw

/-- Satisfiability witness of `hK`, `hS`, `hA`: `D_{1/4}` is
trace preserving, and on two qubits the singleton blocks are disjoint and carry `siteOp`. -/
theorem schwarzForm_blocks_witness :
    IsTracePreserving (depolarizing (1 / 4)) ∧
      (Pairwise fun i j : Fin 2 => Disjoint ({i} : Finset (Fin 2)) {j}) ∧
      ∀ i : Fin 2, SupportedOn {i} (siteOp i (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
  ⟨depolarizing_isTracePreserving (by norm_num) (by norm_num),
    fun _ _ hij => Finset.disjoint_singleton.mpr hij, fun i => siteOp_supportedOn i 1⟩

end DepolarizingThreshold
