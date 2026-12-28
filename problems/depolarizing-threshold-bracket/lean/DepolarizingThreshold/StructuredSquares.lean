import DepolarizingThreshold.DecomposableSymmetric

/-! Structured label squares and their generating functions.

The pair form of two label vectors `v w` on `m` sites is
`Σ_f v (pairOne ∘ f) w (pairTwo ∘ f) ∏_i y (f i)`, and the generating function of a family of
label squares is the weighted sum of the pair forms of its vectors (`squareMoment_generating`).
On product vectors the pair form is the product of the site forms (`pairForm_prod`), on
combinations of product vectors it is bilinear (`pairForm_combo`), it is multiplicative under the
tensor product of label vectors on consecutive sites (`pairForm_tens`) and invariant under a
renaming of the sites (`pairForm_cast`).

The singlet on two sites has pair form `2 (y₀ y₃ - y₁ y₂)`, the site vector `(0, 0, 3)` has site
form `9 y₄`, and the node vectors `(1, t, 0)` and `(1, t', 0)` have site form
`y₀ + t' y₁ + t y₂ + t t' y₃`. A block vector, the tensor product of `j` singlets, a combination
`Σ_a c_a (1, t_a, 0)^{⊗ r}` and `q` copies of `(0, 0, 3)`, has the pair form
`(2 (y₀ y₃ - y₁ y₂))^j (9 y₄)^q Σ_{a a'} c_a c_{a'} (y₀ + t_{a'} y₁ + t_a y₂ + t_a t_{a'} y₃)^r`
(`pairForm_blockVec`). With nodes `t_a = a` and Gram matrices given by exact `L D Lᵀ` tables, a
family of block vectors has the generating function `blockPoly` (`blockFamily_generating`), and the
refutation law of the decomposable class becomes one polynomial identity between two `blockPoly`
polynomials and one sign of three integer values (`not_decomposable_of_blocks`).

Tactic marks: no `decide`.
-/

set_option autoImplicit false

namespace DepolarizingThreshold

open Finset

/-- The pair form of two label vectors. -/
noncomputable def pairForm {m : ℕ} (v w : (Fin m → Fin 3) → ℝ) (y : Fin 5 → ℝ) : ℝ :=
  ∑ f : Fin m → Fin 5, v (fun i => pairOne (f i)) * w (fun i => pairTwo (f i)) * ∏ i, y (f i)

/-- The site form of two site vectors. -/
noncomputable def siteForm (φ ψ : Fin 3 → ℝ) (y : Fin 5 → ℝ) : ℝ :=
  ∑ c : Fin 5, φ (pairOne c) * ψ (pairTwo c) * y c

/-- The generating function of a family of label squares is the weighted sum of pair forms. -/
theorem squareMoment_generating {m : ℕ} {K : Type*} [Fintype K] (d : K → ℝ)
    (v : K → (Fin m → Fin 3) → ℝ) (y : Fin 5 → ℝ) :
    ∑ f, squareMoment d v f * ∏ i, y (f i) = ∑ k, d k * pairForm (v k) (v k) y := by
  simp only [squareMoment, pairForm, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun f _ => ?_
  ring

/-- The pair form of two product vectors is the product of the site forms. -/
theorem pairForm_prod {m : ℕ} (φ ψ : Fin m → Fin 3 → ℝ) (y : Fin 5 → ℝ) :
    pairForm (fun s => ∏ i, φ i (s i)) (fun s => ∏ i, ψ i (s i)) y =
      ∏ i, siteForm (φ i) (ψ i) y := by
  simp only [pairForm, siteForm]
  rw [Fintype.prod_sum (fun i c => φ i (pairOne c) * ψ i (pairTwo c) * y c)]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Finset.prod_mul_distrib]

/-- The pair form is linear in its first vector. -/
theorem pairForm_sum_left {m : ℕ} {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (v : ι → (Fin m → Fin 3) → ℝ) (w : (Fin m → Fin 3) → ℝ) (y : Fin 5 → ℝ) :
    pairForm (fun s => ∑ a, c a * v a s) w y = ∑ a, c a * pairForm (v a) w y := by
  simp only [pairForm, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f _ => ?_
  ring

/-- The pair form is linear in its second vector. -/
theorem pairForm_sum_right {m : ℕ} {κ : Type*} [Fintype κ] (c : κ → ℝ)
    (v : (Fin m → Fin 3) → ℝ) (w : κ → (Fin m → Fin 3) → ℝ) (y : Fin 5 → ℝ) :
    pairForm v (fun s => ∑ b, c b * w b s) y = ∑ b, c b * pairForm v (w b) y := by
  simp only [pairForm, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun f _ => ?_
  ring

/-- The pair form of two combinations of product vectors. -/
theorem pairForm_combo {m : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ι → ℝ)
    (φ : ι → Fin m → Fin 3 → ℝ) (c' : κ → ℝ) (ψ : κ → Fin m → Fin 3 → ℝ) (y : Fin 5 → ℝ) :
    pairForm (fun s => ∑ a, c a * ∏ i, φ a i (s i)) (fun s => ∑ b, c' b * ∏ i, ψ b i (s i)) y =
      ∑ a, ∑ b, c a * c' b * ∏ i, siteForm (φ a i) (ψ b i) y := by
  refine (pairForm_sum_left c (fun a s => ∏ i, φ a i (s i))
    (fun s => ∑ b, c' b * ∏ i, ψ b i (s i)) y).trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pairForm_sum_right c' (fun s => ∏ i, φ a i (s i)) (fun b s => ∏ i, ψ b i (s i)) y,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pairForm_prod]
  ring

/-- The tensor product of label vectors on consecutive blocks of sites. -/
def tens {m n : ℕ} (v : (Fin m → Fin 3) → ℝ) (w : (Fin n → Fin 3) → ℝ) :
    (Fin (m + n) → Fin 3) → ℝ :=
  fun s => v (fun i => s (Fin.castAdd n i)) * w (fun i => s (Fin.natAdd m i))

/-- The pair form is multiplicative under the tensor product. -/
theorem pairForm_tens {m n : ℕ} (v v' : (Fin m → Fin 3) → ℝ) (w w' : (Fin n → Fin 3) → ℝ)
    (y : Fin 5 → ℝ) :
    pairForm (tens v w) (tens v' w') y = pairForm v v' y * pairForm w w' y := by
  simp only [pairForm, tens, Finset.sum_mul_sum]
  rw [← Equiv.sum_comp (M := ℝ) (Fin.appendEquiv (α := Fin 5) m n), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  simp only [Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, Fin.prod_univ_add]
  ring

/-- The pair form does not see a renaming of the sites. -/
theorem pairForm_cast {m m' : ℕ} (h : m = m') (v w : (Fin m → Fin 3) → ℝ) (y : Fin 5 → ℝ) :
    pairForm (fun s : Fin m' → Fin 3 => v (fun i => s (Fin.cast h i)))
      (fun s : Fin m' → Fin 3 => w (fun i => s (Fin.cast h i))) y = pairForm v w y := by
  subst h
  rfl

/-- The singlet on two sites, `e₀ ⊗ e₁ - e₁ ⊗ e₀`. -/
noncomputable def singlet : (Fin 2 → Fin 3) → ℝ :=
  fun s => ∑ a : Fin 2, ![(1 : ℝ), -1] a *
    ∏ i, ![![![(1 : ℝ), 0, 0], ![0, 1, 0]], ![![0, 1, 0], ![1, 0, 0]]] a i (s i)

theorem pairForm_singlet (y : Fin 5 → ℝ) :
    pairForm singlet singlet y = 2 * (y 0 * y 3 - y 1 * y 2) := by
  refine (pairForm_combo ![(1 : ℝ), -1]
    ![![![(1 : ℝ), 0, 0], ![0, 1, 0]], ![![0, 1, 0], ![1, 0, 0]]] ![(1 : ℝ), -1]
    ![![![(1 : ℝ), 0, 0], ![0, 1, 0]], ![![0, 1, 0], ![1, 0, 0]]] y).trans ?_
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, siteForm, Fin.sum_univ_five, pairOne, pairTwo,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The tensor power of the singlet on `2 j` sites. -/
noncomputable def singletPow : (j : ℕ) → (Fin (2 * j) → Fin 3) → ℝ
  | 0 => fun _ => 1
  | j + 1 => tens (singletPow j) singlet

theorem pairForm_singletPow (j : ℕ) (y : Fin 5 → ℝ) :
    pairForm (singletPow j) (singletPow j) y = (2 * (y 0 * y 3 - y 1 * y 2)) ^ j := by
  induction j with
  | zero => simp [singletPow, pairForm]
  | succ j ih =>
    change pairForm (m := 2 * j + 2) (tens (singletPow j) singlet) (tens (singletPow j) singlet) y =
      _
    rw [pairForm_tens, ih, pairForm_singlet, pow_succ]

/-- The node vector `(1, t, 0)`. -/
noncomputable def nodeVec (t : ℝ) : Fin 3 → ℝ := ![1, t, 0]

theorem siteForm_nodeVec (t t' : ℝ) (y : Fin 5 → ℝ) :
    siteForm (nodeVec t) (nodeVec t') y = y 0 + t' * y 1 + t * y 2 + t * t' * y 3 := by
  simp only [siteForm, nodeVec, Fin.sum_univ_five, pairOne, pairTwo, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- A combination of tensor powers of node vectors. -/
noncomputable def nodeCombo {n : ℕ} (r : ℕ) (c t : Fin n → ℝ) : (Fin r → Fin 3) → ℝ :=
  fun s => ∑ a, c a * ∏ i, nodeVec (t a) (s i)

theorem pairForm_nodeCombo {n : ℕ} (r : ℕ) (c t : Fin n → ℝ) (y : Fin 5 → ℝ) :
    pairForm (nodeCombo r c t) (nodeCombo r c t) y =
      ∑ a, ∑ a', c a * c a' * (y 0 + t a' * y 1 + t a * y 2 + t a * t a' * y 3) ^ r := by
  refine (pairForm_combo c (fun a _ => nodeVec (t a)) c (fun a _ => nodeVec (t a)) y).trans ?_
  simp only [siteForm_nodeVec, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The site vector `(0, 0, 3)` of the projector coordinate. -/
noncomputable def piVec : Fin 3 → ℝ := ![0, 0, 3]

/-- The tensor power of `(0, 0, 3)`. -/
noncomputable def piPow (q : ℕ) : (Fin q → Fin 3) → ℝ := fun s => ∏ i, piVec (s i)

theorem pairForm_piPow (q : ℕ) (y : Fin 5 → ℝ) :
    pairForm (piPow q) (piPow q) y = (9 * y 4) ^ q := by
  have hs : siteForm piVec piVec y = 9 * y 4 := by
    simp only [siteForm, piVec, Fin.sum_univ_five, pairOne, pairTwo, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine (pairForm_prod (fun _ => piVec) (fun _ => piVec) y).trans ?_
  simp only [hs, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The block vector: `j` singlets, a node combination of rank `r` and `q` projector sites, on
`m = 2 j + r + q` sites. -/
noncomputable def blockVec (m j r q : ℕ) {n : ℕ} (c t : Fin n → ℝ) : (Fin m → Fin 3) → ℝ :=
  if h : 2 * j + r + q = m then
    fun s => tens (tens (singletPow j) (nodeCombo r c t)) (piPow q) (fun i => s (Fin.cast h i))
  else 0

theorem pairForm_blockVec {m j r q n : ℕ} (h : 2 * j + r + q = m) (c t : Fin n → ℝ)
    (y : Fin 5 → ℝ) :
    pairForm (blockVec m j r q c t) (blockVec m j r q c t) y =
      (2 * (y 0 * y 3 - y 1 * y 2)) ^ j * (9 * y 4) ^ q *
        ∑ a, ∑ a', c a * c a' * (y 0 + t a' * y 1 + t a * y 2 + t a * t a' * y 3) ^ r := by
  rw [blockVec, dif_pos h, pairForm_cast h, pairForm_tens, pairForm_tens, pairForm_singletPow,
    pairForm_nodeCombo, pairForm_piPow]
  ring

/-- The block polynomial of a table of integer Gram matrices on the nodes `0, 1, …`. -/
noncomputable def blockPoly {B n : ℕ} (Z : Fin B → Fin n → Fin n → ℤ) (J R Q : Fin B → ℕ)
    (y : Fin 5 → ℝ) : ℝ :=
  ∑ b, (2 * (y 0 * y 3 - y 1 * y 2)) ^ J b * (9 * y 4) ^ Q b *
    ∑ a : Fin n, ∑ a' : Fin n, (Z b a a' : ℝ) *
      (y 0 + ((a' : ℕ) : ℝ) * y 1 + ((a : ℕ) : ℝ) * y 2 +
        ((a : ℕ) : ℝ) * ((a' : ℕ) : ℝ) * y 3) ^ R b

/-- The block polynomial at integer points. -/
def blockPolyInt {B n : ℕ} (Z : Fin B → Fin n → Fin n → ℤ) (J R Q : Fin B → ℕ)
    (y : Fin 5 → ℤ) : ℤ :=
  ∑ b, (2 * (y 0 * y 3 - y 1 * y 2)) ^ J b * (9 * y 4) ^ Q b *
    ∑ a : Fin n, ∑ a' : Fin n, Z b a a' *
      (y 0 + ((a' : ℕ) : ℤ) * y 1 + ((a : ℕ) : ℤ) * y 2 +
        ((a : ℕ) : ℤ) * ((a' : ℕ) : ℤ) * y 3) ^ R b

theorem blockPoly_intCast {B n : ℕ} (Z : Fin B → Fin n → Fin n → ℤ) (J R Q : Fin B → ℕ)
    (y : Fin 5 → ℤ) :
    blockPoly Z J R Q (fun c => (y c : ℝ)) = (blockPolyInt Z J R Q y : ℝ) := by
  simp only [blockPoly, blockPolyInt]
  push_cast
  rfl

/-- The family of block vectors of a table of `L` columns. -/
noncomputable def blockFamily {m B n : ℕ} (J R Q : Fin B → ℕ) (low : Fin B → Fin n → Fin n → ℚ)
    (k : Fin B × Fin n) : (Fin m → Fin 3) → ℝ :=
  blockVec m (J k.1) (R k.1) (Q k.1) (fun a => (low k.1 a k.2 : ℝ)) (fun a => ((a : ℕ) : ℝ))

/-- The generating function of a family of block vectors with an exact `L D Lᵀ` table. -/
theorem blockFamily_generating {m B n : ℕ} (J R Q : Fin B → ℕ)
    (hm : ∀ b, 2 * J b + R b + Q b = m) (piv : Fin B → Fin n → ℚ)
    (low : Fin B → Fin n → Fin n → ℚ) (Z : Fin B → Fin n → Fin n → ℤ)
    (hZ : ∀ b a a', ∑ l, piv b l * low b a l * low b a' l = Z b a a') (y : Fin 5 → ℝ) :
    ∑ f, squareMoment (fun k : Fin B × Fin n => (piv k.1 k.2 : ℝ))
      (blockFamily (m := m) J R Q low) f *
      ∏ i, y (f i) = blockPoly Z J R Q y := by
  rw [squareMoment_generating, Fintype.sum_prod_type]
  simp only [blockFamily, pairForm_blockVec (hm _)]
  unfold blockPoly
  refine Finset.sum_congr rfl fun b _ => ?_
  have hZ' : ∀ a a', (Z b a a' : ℝ) =
      ∑ l, (piv b l : ℝ) * (low b a l : ℝ) * (low b a' l : ℝ) := by
    intro a a'
    have h := congrArg (fun z : ℚ => (z : ℝ)) (hZ b a a')
    push_cast at h
    exact h.symm
  simp only [hZ', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The refutation law of the decomposable class for two families of block vectors: exact
`L D Lᵀ` tables with nonnegative pivots, one polynomial identity between the substituted block
polynomial of the first family and the block polynomial of the second, and a negative pairing
with `W_m` in integer form. -/
theorem not_decomposable_of_blocks {m B n : ℕ} (J R Q : Fin B → ℕ)
    (hm : ∀ b, 2 * J b + R b + Q b = m) (pivP pivQ : Fin B → Fin n → ℚ)
    (lowP lowQ : Fin B → Fin n → Fin n → ℚ) (ZP ZQ : Fin B → Fin n → Fin n → ℤ) (s : ℕ)
    (hpP : ∀ b l, 0 ≤ pivP b l) (hpQ : ∀ b l, 0 ≤ pivQ b l)
    (hZP : ∀ b a a', ∑ l, pivP b l * lowP b a l * lowP b a' l = ZP b a a')
    (hZQ : ∀ b a a', ∑ l, pivQ b l * lowQ b a l * lowQ b a' l = ZQ b a a')
    (hgen : ∀ x : Fin 5 → ℝ,
      blockPoly ZP J R Q (fun c => ∑ a, (gammaNine a c : ℝ) * x a) = s * blockPoly ZQ J R Q x)
    (hneg : 300 ^ m * blockPolyInt ZP J R Q coefOne + 300 ^ m * blockPolyInt ZP J R Q coefTwo -
      2 * 9 ^ m * blockPolyInt ZP J R Q coefThree < 0) :
    ¬ Decomposable m := by
  set d : Fin B × Fin n → ℝ := fun k => (pivP k.1 k.2 : ℝ) with hd
  set v : Fin B × Fin n → (Fin m → Fin 3) → ℝ := blockFamily J R Q lowP with hv
  have hgenP : ∀ y : Fin 5 → ℝ, ∑ f, squareMoment d v f * ∏ i, y (f i) = blockPoly ZP J R Q y :=
    blockFamily_generating J R Q hm pivP lowP ZP hZP
  have hgenQ : ∀ y : Fin 5 → ℝ, ∑ g, squareMoment (fun k : Fin B × Fin n => (pivQ k.1 k.2 : ℝ))
      (blockFamily (m := m) J R Q lowQ) g * ∏ i, y (g i) = blockPoly ZQ J R Q y :=
    blockFamily_generating J R Q hm pivQ lowQ ZQ hZQ
  have hscale : ∀ g : Fin m → Fin 5,
      squareMoment (fun k : Fin B × Fin n => (s : ℝ) * (pivQ k.1 k.2 : ℝ))
        (blockFamily J R Q lowQ) g =
        s * squareMoment (fun k : Fin B × Fin n => (pivQ k.1 k.2 : ℝ))
          (blockFamily J R Q lowQ) g := by
    intro g
    simp only [squareMoment, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  refine not_decomposable_of_generating d v
    (fun k : Fin B × Fin n => (s : ℝ) * (pivQ k.1 k.2 : ℝ)) (blockFamily J R Q lowQ)
    (fun k => by simp only [hd]; exact_mod_cast hpP k.1 k.2)
    (fun k => mul_nonneg (Nat.cast_nonneg s) (by exact_mod_cast hpQ k.1 k.2)) ?_ ?_
  · intro x
    have h1 := hgenP (fun c => ∑ a, (gammaNine a c : ℝ) * x a)
    have h2 := hgenQ x
    simp only [hscale, mul_assoc, ← Finset.mul_sum]
    rw [h1, h2]
    exact hgen x
  · have hint : ∀ y : Fin 5 → ℤ,
        ∑ f, squareMoment d v f * ∏ i, ((y (f i) : ℤ) : ℝ) = (blockPolyInt ZP J R Q y : ℝ) := by
      intro y
      rw [← blockPoly_intCast]
      exact hgenP (fun c => (y c : ℝ))
    have hsplit : ∑ f, squareMoment d v f * (coefWPow m f : ℝ) =
        300 ^ m * (∑ f, squareMoment d v f * ∏ i, ((coefOne (f i) : ℤ) : ℝ)) +
          300 ^ m * (∑ f, squareMoment d v f * ∏ i, ((coefTwo (f i) : ℤ) : ℝ)) -
            2 * 9 ^ m * (∑ f, squareMoment d v f * ∏ i, ((coefThree (f i) : ℤ) : ℝ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [coefWPow]
      push_cast
      ring
    rw [hsplit, hint, hint, hint]
    exact_mod_cast hneg

end DepolarizingThreshold
