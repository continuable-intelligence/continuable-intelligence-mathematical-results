import CayleyPGroupTimesTwo.RungWord

set_option autoImplicit false

/-!
# Case words read through intended vertices

`hasHamiltonianCycle_of_rung_word` (file `RungWord.lean`) asks for the prefix products of the
word itself. Here a word `s` is given together with an intended vertex sequence `v` of
`G = P × ℤ₂` (`v 0 = v (2n) = 1`) such that every label moves the coset `A v k` to `A v (k + 1)`,
`A = N × 1`; the prefix products then lie in `A v k`, and when `N` is commutative the conjugate of
`x ∈ N` by the first coordinate of a prefix product equals its conjugate by `(v k).1`
(`hasHamiltonianCycle_of_rung_vertices`). Uniform in `p`, `P`, `N` and the words; no
`decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- **Case word through intended vertices.** Let `p` be an odd prime, `P` a finite `p`-group,
`N ◁ P` commutative with `|P| = n |N|`, `n ≥ 2`, `x ∈ N` with `(x, ζ) ∈ S`, `s 0, …, s (2n - 1)`
labels in `S ∪ S⁻¹` and `v 0, …, v (2n)` vertices of `P × ℤ₂` with `v 0 = v (2n) = 1`, pairwise
distinct modulo `A = N × 1` for indices below `2n`, such that `v k * s k * (v (k + 1))⁻¹ ∈ A`. If
the conjugates `(v i).1 x (v i).1⁻¹` over the crossing steps `s i = (x, ζ)^(±1)` generate a subgroup
containing `N`, then `mulCayley S` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_rung_vertices {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2)) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (N : Subgroup P) (hNn : N.Normal)
    (hNc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (hxN : x ∈ N)
    {n : ℕ} (hn : 2 ≤ n) (hcardN : Nat.card P = n * Nat.card N) (s v : ℕ → P × C2)
    (hs : ∀ j, j < 2 * n → s j ∈ S ∨ (s j)⁻¹ ∈ S) (hv0 : v 0 = 1) (hvm : v (2 * n) = 1)
    (hstep : ∀ k, k < 2 * n →
      (v k * s k * (v (k + 1))⁻¹).1 ∈ N ∧ (v k * s k * (v (k + 1))⁻¹).2 = 1)
    (hvdist : ∀ i j, i < 2 * n → j < 2 * n →
      (v i * (v j)⁻¹).1 ∈ N → (v i * (v j)⁻¹).2 = 1 → i = j)
    (hgen : N ≤ Subgroup.closure
      {g | ∃ i, i < 2 * n ∧
        (s i = ((x, zeta) : P × C2) ∨ s i = ((x, zeta) : P × C2)⁻¹) ∧
          g = (v i).1 * x * ((v i).1)⁻¹}) :
    HasHamiltonianCycle (mulCayley S) := by
  set A : Subgroup (P × C2) := N.prod ⊥ with hAdef
  have hmemA : ∀ g : P × C2, g ∈ A ↔ g.1 ∈ N ∧ g.2 = 1 := by
    intro g
    rw [hAdef, Subgroup.mem_prod, Subgroup.mem_bot]
  have hAn : A.Normal := by
    constructor
    intro g hg h
    rw [hmemA] at hg ⊢
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_mul, Prod.fst_inv]
      exact hNn.conj_mem _ hg.1 _
    · simp only [Prod.snd_mul, Prod.snd_inv, hg.2, mul_one, mul_inv_cancel]
  -- prefix products lie in the intended cosets
  have hpre : ∀ k, k ≤ 2 * n → walkProd s k * (v k)⁻¹ ∈ A := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [walkProd_zero, hv0, inv_one, mul_one]
      exact A.one_mem
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : v k * s k * (v (k + 1))⁻¹ ∈ A := (hmemA _).2 (hstep k (by omega))
      have e : walkProd s (k + 1) * (v (k + 1))⁻¹ =
          (walkProd s k * (v k)⁻¹) * (v k * s k * (v (k + 1))⁻¹) := by
        rw [walkProd_succ]
        group
      rw [e]
      exact A.mul_mem h1 h2
  refine hasHamiltonianCycle_of_rung_word hp2 hP S x hx N hNn hxN hn hcardN s hs ?_ ?_ ?_ ?_
  · intro i j hi hj h1 h2
    refine hvdist i j hi hj ?_ ?_
    all_goals
      have hA : walkProd s i * (walkProd s j)⁻¹ ∈ A := (hmemA _).2 ⟨h1, h2⟩
      have hi' := hpre i hi.le
      have hj' := hpre j hj.le
      have e : v i * (v j)⁻¹ = (walkProd s i * (v i)⁻¹)⁻¹ * (walkProd s i * (walkProd s j)⁻¹) *
          (walkProd s j * (v j)⁻¹) := by group
      have hmem : v i * (v j)⁻¹ ∈ A := by
        rw [e]
        exact A.mul_mem (A.mul_mem (A.inv_mem hi') hA) hj'
    · exact ((hmemA _).1 hmem).1
    · exact ((hmemA _).1 hmem).2
  · have h := hpre (2 * n) le_rfl
    rw [hvm, inv_one, mul_one] at h
    exact ((hmemA _).1 h).1
  · have h := hpre (2 * n) le_rfl
    rw [hvm, inv_one, mul_one] at h
    exact ((hmemA _).1 h).2
  · refine hgen.trans (Subgroup.closure_mono ?_)
    rintro g ⟨i, hi, hr, rfl⟩
    right
    refine ⟨i, hi, hr, ?_⟩
    -- the prefix product is `α * v i` with `α ∈ A`
    have hα := (hmemA _).1 (hpre i hi.le)
    set α : P := (walkProd s i * (v i)⁻¹).1 with hαdef
    have hw : (walkProd s i).1 = α * (v i).1 := by
      simp only [hαdef, Prod.fst_mul, Prod.fst_inv, inv_mul_cancel_right]
    have hc : (v i).1 * x * ((v i).1)⁻¹ ∈ N := hNn.conj_mem _ hxN _
    rw [hw, mul_inv_rev]
    have e : α * (v i).1 * x * (((v i).1)⁻¹ * α⁻¹) =
        α * ((v i).1 * x * ((v i).1)⁻¹) * α⁻¹ := by group
    rw [e, hNc _ hα.1 _ hc, mul_inv_cancel_right]

/-! ### The U-turn cycle: index bookkeeping -/

/-- The path index of the `k`-th vertex of the U-turn coset cycle
(`hasHamiltonianCycle_of_uturn`). -/
def uturnIdx (n i k : ℕ) : ℕ :=
  if k ≤ i then k
  else if k ≤ n - 3 then k + 2
  else if k ≤ 2 * n - 5 - i then 2 * n - 3 - k
  else if k ≤ 2 * n - 4 - i then i + 2
  else if k ≤ 2 * n - 3 - i then i + 1
  else if k ≤ 2 * n - 1 then 2 * n - 1 - k
  else 0

/-- The layer (`0` upper, `1` lower) of the `k`-th vertex of the U-turn coset cycle. -/
def uturnLay (n i k : ℕ) : ℕ :=
  if n - 2 ≤ k ∧ k ≤ 2 * n - 5 - i then 1
  else if 2 * n - 2 - i ≤ k ∧ k ≤ 2 * n - 1 then 1 else 0

/-- The step index recovered from a vertex (path index `j`, layer `l`) of the U-turn cycle. -/
def uturnCode (n i j l : ℕ) : ℕ :=
  if l = 1 then (if j ≤ i + 1 then 2 * n - 1 - j else 2 * n - 3 - j)
  else (if j ≤ i then j else if j = i + 1 then 2 * n - 3 - i
    else if j = i + 2 then 2 * n - 4 - i else j - 2)

/-- The `k`-th label of the U-turn cycle for the path word `t` and the crossing label `a`. -/
def uturnLabel {M : Type} [Inv M] (t : ℕ → M) (a : M) (n i k : ℕ) : M :=
  if k < i then t k
  else if k = i then t (i + 1)
  else if k ≤ n - 4 then t (k + 2)
  else if k = n - 3 then a
  else if k ≤ 2 * n - 6 - i then (t (2 * n - 4 - k))⁻¹
  else if k = 2 * n - 5 - i then a
  else if k = 2 * n - 4 - i then (t (i + 1))⁻¹
  else if k = 2 * n - 3 - i then a
  else if k ≤ 2 * n - 2 then (t (2 * n - 2 - k))⁻¹
  else a

theorem uturn_c1 {M : Type} [Inv M] (t : ℕ → M) (a : M) {n i k : ℕ} (hi : i + 4 ≤ n)
    (hk1 : k < i) :
    uturnIdx n i k = k ∧ uturnLay n i k = 0 ∧ uturnIdx n i (k + 1) = k + 1 ∧
      uturnLay n i (k + 1) = 0 ∧ uturnLabel t a n i k = t k := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega
  · simp only [uturnLabel]
    split_ifs
    all_goals first | omega | rfl

theorem uturn_c2 {M : Type} [Inv M] (t : ℕ → M) (a : M) {n i k : ℕ} (hi : i + 4 ≤ n)
    (hk1 : k = i) :
    uturnIdx n i k = i ∧ uturnLay n i k = 0 ∧ uturnIdx n i (k + 1) = i + 3 ∧
      uturnLay n i (k + 1) = 0 ∧ uturnLabel t a n i k = t (i + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega
  · simp only [uturnLabel]
    split_ifs
    all_goals first | omega | rfl

theorem uturn_c3 {M : Type} [Inv M] (t : ℕ → M) (a : M) {n i k : ℕ} (hi : i + 4 ≤ n)
    (hk1 : i < k) (hk2 : k ≤ n - 4) :
    uturnIdx n i k = k + 2 ∧ uturnLay n i k = 0 ∧ uturnIdx n i (k + 1) = k + 2 + 1 ∧
      uturnLay n i (k + 1) = 0 ∧ uturnLabel t a n i k = t (k + 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega
  · simp only [uturnLabel]
    split_ifs
    all_goals first | omega | rfl

theorem uturn_c4 {M : Type} [Inv M] (t : ℕ → M) (a : M) {n i k : ℕ} (hi : i + 4 ≤ n)
    (hk1 : k = n - 3) :
    uturnIdx n i k = n - 1 ∧ uturnLay n i k = 0 ∧ uturnIdx n i (k + 1) = n - 1 ∧
      uturnLay n i (k + 1) = 1 ∧ uturnLabel t a n i k = a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega
  · simp only [uturnLabel]
    split_ifs
    all_goals first | omega | rfl

theorem uturn_c5 {M : Type} [Inv M] (t : ℕ → M) (a : M) {n i k : ℕ} (hi : i + 4 ≤ n)
    (hk1 : n - 2 ≤ k) (hk2 : k ≤ 2 * n - 6 - i) :
    uturnIdx n i k = 2 * n - 4 - k + 1 ∧ uturnLay n i k = 1 ∧ uturnIdx n i (k + 1) = 2 * n - 4 - k ∧
      uturnLay n i (k + 1) = 1 ∧ uturnLabel t a n i k = (t (2 * n - 4 - k))⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega
  · simp only [uturnLabel]
    split_ifs
    all_goals first | omega | rfl

theorem uturn_c6 {M : Type} [Inv M] (t : ℕ → M) (a : M) {n i k : ℕ} (hi : i + 4 ≤ n)
    (hk1 : k = 2 * n - 5 - i) :
    uturnIdx n i k = i + 2 ∧ uturnLay n i k = 1 ∧ uturnIdx n i (k + 1) = i + 2 ∧
      uturnLay n i (k + 1) = 0 ∧ uturnLabel t a n i k = a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega
  · simp only [uturnLabel]
    split_ifs
    all_goals first | omega | rfl

theorem uturn_c7 {M : Type} [Inv M] (t : ℕ → M) (a : M) {n i k : ℕ} (hi : i + 4 ≤ n)
    (hk1 : k = 2 * n - 4 - i) :
    uturnIdx n i k = i + 1 + 1 ∧ uturnLay n i k = 0 ∧ uturnIdx n i (k + 1) = i + 1 ∧
      uturnLay n i (k + 1) = 0 ∧ uturnLabel t a n i k = (t (i + 1))⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega
  · simp only [uturnLabel]
    split_ifs
    all_goals first | omega | rfl

theorem uturn_c8 {M : Type} [Inv M] (t : ℕ → M) (a : M) {n i k : ℕ} (hi : i + 4 ≤ n)
    (hk1 : k = 2 * n - 3 - i) :
    uturnIdx n i k = i + 1 ∧ uturnLay n i k = 0 ∧ uturnIdx n i (k + 1) = i + 1 ∧
      uturnLay n i (k + 1) = 1 ∧ uturnLabel t a n i k = a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega
  · simp only [uturnLabel]
    split_ifs
    all_goals first | omega | rfl

theorem uturn_c9 {M : Type} [Inv M] (t : ℕ → M) (a : M) {n i k : ℕ} (hi : i + 4 ≤ n)
    (hk1 : 2 * n - 2 - i ≤ k) (hk2 : k ≤ 2 * n - 2) :
    uturnIdx n i k = 2 * n - 2 - k + 1 ∧ uturnLay n i k = 1 ∧ uturnIdx n i (k + 1) = 2 * n - 2 - k ∧
      uturnLay n i (k + 1) = 1 ∧ uturnLabel t a n i k = (t (2 * n - 2 - k))⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega
  · simp only [uturnLabel]
    split_ifs
    all_goals first | omega | rfl

theorem uturn_c10 {M : Type} [Inv M] (t : ℕ → M) (a : M) {n i k : ℕ} (hi : i + 4 ≤ n)
    (hk1 : k = 2 * n - 1) :
    uturnIdx n i k = 0 ∧ uturnLay n i k = 1 ∧ uturnIdx n i (k + 1) = 0 ∧
      uturnLay n i (k + 1) = 0 ∧ uturnLabel t a n i k = a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega
  · simp only [uturnLabel]
    split_ifs
    all_goals first | omega | rfl

theorem uturnCode_idx {n i k : ℕ} (hi : i + 4 ≤ n) (hk : k < 2 * n) :
    uturnCode n i (uturnIdx n i k) (uturnLay n i k) = k := by
  by_cases h1 : k < i
  · obtain ⟨j1, l1, -, -, -⟩ := uturn_c1 (fun _ => (0 : ℚ)) 0 (k := k) hi h1
    rw [j1, l1, uturnCode]
    rw [if_neg (by omega)]
    split_ifs <;> omega
  by_cases h2 : k = i
  · obtain ⟨j1, l1, -, -, -⟩ := uturn_c2 (fun _ => (0 : ℚ)) 0 (k := k) hi h2
    rw [j1, l1, uturnCode]
    rw [if_neg (by omega)]
    split_ifs <;> omega
  by_cases h3 : k ≤ n - 4
  · obtain ⟨j1, l1, -, -, -⟩ := uturn_c3 (fun _ => (0 : ℚ)) 0 (k := k) hi (by omega) h3
    rw [j1, l1, uturnCode]
    rw [if_neg (by omega)]
    split_ifs <;> omega
  by_cases h4 : k = n - 3
  · obtain ⟨j1, l1, -, -, -⟩ := uturn_c4 (fun _ => (0 : ℚ)) 0 (k := k) hi h4
    rw [j1, l1, uturnCode]
    rw [if_neg (by omega)]
    split_ifs <;> omega
  by_cases h5 : k ≤ 2 * n - 6 - i
  · obtain ⟨j1, l1, -, -, -⟩ := uturn_c5 (fun _ => (0 : ℚ)) 0 (k := k) hi (by omega) h5
    rw [j1, l1, uturnCode]
    rw [if_pos rfl]
    split_ifs <;> omega
  by_cases h6 : k = 2 * n - 5 - i
  · obtain ⟨j1, l1, -, -, -⟩ := uturn_c6 (fun _ => (0 : ℚ)) 0 (k := k) hi h6
    rw [j1, l1, uturnCode]
    rw [if_pos rfl]
    split_ifs <;> omega
  by_cases h7 : k = 2 * n - 4 - i
  · obtain ⟨j1, l1, -, -, -⟩ := uturn_c7 (fun _ => (0 : ℚ)) 0 (k := k) hi h7
    rw [j1, l1, uturnCode]
    rw [if_neg (by omega)]
    split_ifs <;> omega
  by_cases h8 : k = 2 * n - 3 - i
  · obtain ⟨j1, l1, -, -, -⟩ := uturn_c8 (fun _ => (0 : ℚ)) 0 (k := k) hi h8
    rw [j1, l1, uturnCode]
    rw [if_neg (by omega)]
    split_ifs <;> omega
  by_cases h9 : k ≤ 2 * n - 2
  · obtain ⟨j1, l1, -, -, -⟩ := uturn_c9 (fun _ => (0 : ℚ)) 0 (k := k) hi (by omega) h9
    rw [j1, l1, uturnCode]
    rw [if_pos rfl]
    split_ifs <;> omega
  · obtain ⟨j1, l1, -, -, -⟩ := uturn_c10 (fun _ => (0 : ℚ)) 0 (k := k) hi (by omega)
    rw [j1, l1, uturnCode]
    rw [if_pos rfl]
    split_ifs <;> omega

theorem uturnIdx_lt {n i k : ℕ} (hi : i + 4 ≤ n) (hk : k < 2 * n) : uturnIdx n i k < n := by
  simp only [uturnIdx]
  split_ifs <;> omega

theorem uturnLay_le_one (n i k : ℕ) : uturnLay n i k = 0 ∨ uturnLay n i k = 1 := by
  simp only [uturnLay]
  split_ifs <;> omega

theorem uturnIdx_zero {n i : ℕ} (hi : i + 4 ≤ n) : uturnIdx n i 0 = 0 ∧ uturnLay n i 0 = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega

theorem uturnIdx_end {n i : ℕ} (hi : i + 4 ≤ n) :
    uturnIdx n i (2 * n) = 0 ∧ uturnLay n i (2 * n) = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [uturnIdx]
    split_ifs <;> omega
  · simp only [uturnLay]
    split_ifs <;> omega

/-- Every label of the U-turn cycle is a label of the path or the crossing label, or an inverse. -/
theorem uturnLabel_mem {M : Type} [Group M] (S : Set M) (t : ℕ → M) {a : M} (ha : a ∈ S)
    {n i k : ℕ} (hi : i + 4 ≤ n) (ht : ∀ j, j + 1 < n → t j ∈ S ∨ (t j)⁻¹ ∈ S) :
    uturnLabel t a n i k ∈ S ∨ (uturnLabel t a n i k)⁻¹ ∈ S := by
  simp only [uturnLabel]
  split_ifs
  all_goals first
    | exact Or.inl ha
    | exact ht _ (by omega)
    | (rw [inv_inv]; exact (ht _ (by omega)).symm)

/-- **Four crossing edges at a U-turn.** Let `p` be an odd prime, `P` a finite `p`-group, `N ◁ P`
commutative with `|P| = n |N|`, `x ∈ N` with `(x, ζ) ∈ S`, and `t 0, …, t (n - 2) ∈ S ∪ S⁻¹` a
word whose prefix products `W j = walkProd t j` have first coordinates in pairwise distinct cosets
of `N` (a Hamiltonian path of `P / N`). Suppose the path makes a U-turn at `i`, `i + 4 ≤ n`:
`t (i + 2) = (t i)⁻¹`, and the commutator of `t (i + 1)` and `t i` has first coordinate in `N`.
The coset cycle of `A = N × 1`

`W 0 → ⋯ → W i ⇒ W (i+3) → ⋯ → W (n-1) | W (n-1) z → ⋯ → W (i+2) z | W (i+2) → W (i+1) |`
`W (i+1) z → ⋯ → W 0 z | W 0`

(`⇒` the chord `t (i + 1)`, `|` a crossing edge `(x, ζ)`, `z = (1, ζ)`) has crossing edges at
`W (n-1)`, `W (i+2)`,
`W (i+1)` and `W 0 = 1`. If `x` and its conjugates by the first coordinates of `W (n-1)`,
`W (i+1)`, `W (i+2)` generate a subgroup containing `N`, then `mulCayley S` has a Hamiltonian
cycle. -/
theorem hasHamiltonianCycle_of_uturn {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2)) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (N : Subgroup P) (hNn : N.Normal)
    (hNc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (hxN : x ∈ N)
    {n : ℕ} (hcardN : Nat.card P = n * Nat.card N) (t : ℕ → P × C2)
    (ht : ∀ j, j + 1 < n → t j ∈ S ∨ (t j)⁻¹ ∈ S)
    (hdist : ∀ i j, i < n → j < n →
      (walkProd t i).1 * ((walkProd t j).1)⁻¹ ∈ N → i = j)
    {i : ℕ} (hi : i + 4 ≤ n) (hturn : t (i + 2) = (t i)⁻¹)
    (hcomm : (t (i + 1) * t i * (t (i + 1))⁻¹ * (t i)⁻¹).1 ∈ N)
    (hgen : N ≤ Subgroup.closure
      {x, (walkProd t (n - 1)).1 * x * ((walkProd t (n - 1)).1)⁻¹,
        (walkProd t (i + 1)).1 * x * ((walkProd t (i + 1)).1)⁻¹,
        (walkProd t (i + 2)).1 * x * ((walkProd t (i + 2)).1)⁻¹}) :
    HasHamiltonianCycle (mulCayley S) := by
  set a : P × C2 := ((x, zeta) : P × C2) with hadef
  set z : P × C2 := ((1 : P), zeta) with hzdef
  set W : ℕ → P × C2 := walkProd t with hWdef
  have hz : ∀ g : P × C2, z * g = g * z := fun g => Prod.ext (by simp [hzdef]) (mul_comm _ _)
  let v : ℕ → P × C2 := fun k => W (uturnIdx n i k) * z ^ (uturnLay n i k)
  let s : ℕ → P × C2 := uturnLabel t a n i
  -- the four kinds of step
  have hflat : ∀ j, W j * t j * (W (j + 1))⁻¹ = 1 := by
    intro j
    rw [hWdef, walkProd_succ, mul_inv_cancel]
  have hback : ∀ j, W (j + 1) * z * (t j)⁻¹ * (W j * z)⁻¹ = 1 := by
    intro j
    rw [hWdef, walkProd_succ]
    have := hz (t j)⁻¹
    calc walkProd t j * t j * z * (t j)⁻¹ * (walkProd t j * z)⁻¹
        = walkProd t j * t j * (z * (t j)⁻¹) * (walkProd t j * z)⁻¹ := by group
      _ = 1 := by rw [this]; group
  have hrungUp : ∀ g : P × C2, (g * a * (g * z)⁻¹).1 ∈ N ∧ (g * a * (g * z)⁻¹).2 = 1 := by
    intro g
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_mul, Prod.fst_inv, hadef, hzdef, mul_one]
      exact hNn.conj_mem _ hxN _
    · simp only [Prod.snd_mul, Prod.snd_inv, hadef, hzdef]
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_inv, toAdd_one]
      abel
  have hrungDown : ∀ g : P × C2, (g * z * a * g⁻¹).1 ∈ N ∧ (g * z * a * g⁻¹).2 = 1 := by
    intro g
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_mul, Prod.fst_inv, hadef, hzdef, mul_one]
      exact hNn.conj_mem _ hxN _
    · simp only [Prod.snd_mul, Prod.snd_inv, hadef, hzdef]
      rw [mul_assoc g.2, zeta_mul_zeta, mul_one, mul_inv_cancel]
  have hchord : (W i * t (i + 1) * (W (i + 3))⁻¹).1 ∈ N ∧
      (W i * t (i + 1) * (W (i + 3))⁻¹).2 = 1 := by
    have e : W i * t (i + 1) * (W (i + 3))⁻¹ =
        W i * (t (i + 1) * t i * (t (i + 1))⁻¹ * (t i)⁻¹) * (W i)⁻¹ := by
      rw [hWdef, walkProd_succ, walkProd_succ, walkProd_succ, hturn]
      group
    rw [e]
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_mul, Prod.fst_inv]
      exact hNn.conj_mem _ hcomm _
    · simp only [Prod.snd_mul, Prod.snd_inv]
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_inv, toAdd_one]
      abel
  have hone : ((1 : P × C2).1 ∈ N ∧ (1 : P × C2).2 = 1) := ⟨N.one_mem, rfl⟩
  have hstep : ∀ k, k < 2 * n →
      (v k * s k * (v (k + 1))⁻¹).1 ∈ N ∧ (v k * s k * (v (k + 1))⁻¹).2 = 1 := by
    intro k hk
    by_cases h1 : k < i
    · obtain ⟨j1, l1, j2, l2, e3⟩ := uturn_c1 t a (k := k) hi h1
      simp only [v, s, j1, l1, j2, l2, e3, pow_zero, mul_one]
      rw [hflat]
      exact hone
    by_cases h2 : k = i
    · obtain ⟨j1, l1, j2, l2, e3⟩ := uturn_c2 t a (k := k) hi h2
      simp only [v, s, j1, l1, j2, l2, e3, pow_zero, mul_one]
      exact hchord
    by_cases h3 : k ≤ n - 4
    · obtain ⟨j1, l1, j2, l2, e3⟩ := uturn_c3 t a (k := k) hi (by omega) h3
      simp only [v, s, j1, l1, j2, l2, e3, pow_zero, mul_one]
      rw [hflat]
      exact hone
    by_cases h4 : k = n - 3
    · obtain ⟨j1, l1, j2, l2, e3⟩ := uturn_c4 t a (k := k) hi h4
      simp only [v, s, j1, l1, j2, l2, e3, pow_zero, pow_one, mul_one]
      exact hrungUp _
    by_cases h5 : k ≤ 2 * n - 6 - i
    · obtain ⟨j1, l1, j2, l2, e3⟩ := uturn_c5 t a (k := k) hi (by omega) h5
      simp only [v, s, j1, l1, j2, l2, e3, pow_one]
      rw [hback]
      exact hone
    by_cases h6 : k = 2 * n - 5 - i
    · obtain ⟨j1, l1, j2, l2, e3⟩ := uturn_c6 t a (k := k) hi h6
      simp only [v, s, j1, l1, j2, l2, e3, pow_zero, pow_one, mul_one]
      exact hrungDown _
    by_cases h7 : k = 2 * n - 4 - i
    · obtain ⟨j1, l1, j2, l2, e3⟩ := uturn_c7 t a (k := k) hi h7
      simp only [v, s, j1, l1, j2, l2, e3, pow_zero, mul_one]
      rw [hWdef, walkProd_succ]
      simp only [mul_inv_cancel_right, mul_inv_cancel]
      exact hone
    by_cases h8 : k = 2 * n - 3 - i
    · obtain ⟨j1, l1, j2, l2, e3⟩ := uturn_c8 t a (k := k) hi h8
      simp only [v, s, j1, l1, j2, l2, e3, pow_zero, pow_one, mul_one]
      exact hrungUp _
    by_cases h9 : k ≤ 2 * n - 2
    · obtain ⟨j1, l1, j2, l2, e3⟩ := uturn_c9 t a (k := k) hi (by omega) h9
      simp only [v, s, j1, l1, j2, l2, e3, pow_one]
      rw [hback]
      exact hone
    · obtain ⟨j1, l1, j2, l2, e3⟩ := uturn_c10 t a (k := k) hi (by omega)
      simp only [v, s, j1, l1, j2, l2, e3, pow_zero, pow_one, mul_one]
      exact hrungDown _
  -- first coordinates and layers of the intended vertices
  have hv1 : ∀ k, (v k).1 = (W (uturnIdx n i k)).1 := by
    intro k
    simp [v, hzdef]
  have hv2 : ∀ k, (v k).2 = (W (uturnIdx n i k)).2 * zeta ^ (uturnLay n i k) := by
    intro k
    simp [v, hzdef]
  have hv0 : v 0 = 1 := by
    obtain ⟨h1, h2⟩ := uturnIdx_zero hi
    simp only [v, h1, h2, pow_zero, mul_one, hWdef, walkProd_zero]
  have hvm : v (2 * n) = 1 := by
    obtain ⟨h1, h2⟩ := uturnIdx_end hi
    simp only [v, h1, h2, pow_zero, mul_one, hWdef, walkProd_zero]
  have hvdist : ∀ k₁ k₂, k₁ < 2 * n → k₂ < 2 * n →
      (v k₁ * (v k₂)⁻¹).1 ∈ N → (v k₁ * (v k₂)⁻¹).2 = 1 → k₁ = k₂ := by
    intro k₁ k₂ h₁ h₂ e1 e2
    rw [Prod.fst_mul, Prod.fst_inv, hv1, hv1] at e1
    have hj := hdist _ _ (uturnIdx_lt hi h₁) (uturnIdx_lt hi h₂) e1
    rw [Prod.snd_mul, Prod.snd_inv, hv2, hv2, hj, mul_inv_eq_one] at e2
    have e3 := mul_left_cancel e2
    have hl : uturnLay n i k₁ = uturnLay n i k₂ := by
      rcases uturnLay_le_one n i k₁ with h | h <;> rcases uturnLay_le_one n i k₂ with h' | h'
      · rw [h, h']
      · rw [h, h', pow_zero, pow_one] at e3
        exact absurd e3.symm zeta_ne_one
      · rw [h, h', pow_zero, pow_one] at e3
        exact absurd e3 zeta_ne_one
      · rw [h, h']
    rw [← uturnCode_idx hi h₁, ← uturnCode_idx hi h₂, hj, hl]
  refine hasHamiltonianCycle_of_rung_vertices hp2 hP S x hx N hNn hNc hxN (by omega) hcardN
    s v (fun k _ => uturnLabel_mem S t hx (k := k) hi ht) hv0 hvm hstep hvdist ?_
  refine hgen.trans (Subgroup.closure_mono ?_)
  have hpos : ∀ k j, k < 2 * n → uturnIdx n i k = j → (s k = a ∨ s k = a⁻¹) →
      (W j).1 * x * ((W j).1)⁻¹ ∈
        {g | ∃ i', i' < 2 * n ∧ (s i' = ((x, zeta) : P × C2) ∨
          s i' = ((x, zeta) : P × C2)⁻¹) ∧ g = (v i').1 * x * ((v i').1)⁻¹} := by
    intro k j hk hj hs
    exact ⟨k, hk, hs, by rw [hv1, hj]⟩
  intro g hg
  rcases hg with rfl | rfl | rfl | rfl
  · obtain ⟨h1, -, -, -, h5⟩ := uturn_c10 t a (k := 2 * n - 1) hi rfl
    have h := hpos (2 * n - 1) 0 (by omega) h1 (Or.inl h5)
    simpa [hWdef] using h
  · obtain ⟨h1, -, -, -, h5⟩ := uturn_c4 t a (k := n - 3) hi rfl
    exact hpos (n - 3) (n - 1) (by omega) h1 (Or.inl h5)
  · obtain ⟨h1, -, -, -, h5⟩ := uturn_c8 t a (k := 2 * n - 3 - i) hi rfl
    exact hpos _ (i + 1) (by omega) h1 (Or.inl h5)
  · obtain ⟨h1, -, -, -, h5⟩ := uturn_c6 t a (k := 2 * n - 5 - i) hi rfl
    exact hpos _ (i + 2) (by omega) h1 (Or.inl h5)

end CayleyPGroupTimesTwo
