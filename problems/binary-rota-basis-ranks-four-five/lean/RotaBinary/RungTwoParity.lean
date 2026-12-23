import RotaBinary.RungTwo

/-!
# Property `R2`: the marked determinant polynomial in characteristic two

Ercan (arXiv:2612.11136v1, Section 2) proves Theorem A through the integral polynomial (1)
`P_a(A) = ∑_{σ_i(i) = a_i, i < n} (∏ i, sgn σ_i) ∏ c, det (v_{1,σ_1(c)}, …, v_{n,σ_n(c)})` and its
identity (3): `P_a` with last basis `B` equals the cofactor sum `∑_σ (∏ sgn σ_i) det H_σ` times
`det B`; in odd prime dimension `p` over characteristic `p` the identity (2) makes `P_a` a unit
multiple of `∏ det A_i`, so the cofactor sum is nonzero and some placement has `det H_σ ≠ 0`.

Over `ZMod 2` this file proves:

* `markedSum_snoc`: identity (3) over `ZMod 2` (the permanent is the determinant);
* `exists_placement_of_cofactorSum_ne_zero`: the method, a nonzero cofactor sum gives a placement
  respecting the marks with linearly independent column normals;
* `markedSum_coordFrame_eq_zero`, `cofactorSum_coord_eq_zero`,
  `cofactorSum_coord_pow_eq_zero`: in every even dimension `n + 1 ≥ 4`, in particular `2 ^ e`
  with `e ≥ 2`, the polynomial (1) and the cofactor sum vanish at the coordinate frame for every
  tuple of marks. The Latin squares respecting the marks pair up by a fixed-point-free involution:
  a transposition of two labels absent from the marks, or the transposition of the square when the
  `n` marks are distinct (`diag_count_even`: a symmetric Latin square of even order carries every
  label an even number of times on its diagonal);
* `cofactorSum_blind`: at the same frame, with the marks of the cyclic placement `σ i c = c + i`,
  a placement respecting the marks with independent column normals exists
  (`linearIndependent_columnNormal_cyclic`) while the cofactor sum vanishes.

So no choice of marks makes the characteristic-two reduction of (1) a nonzero multiple of
`∏ det A_i` in dimension `2 ^ e ≥ 4`: the identity (2) has no analogue there, and the parity of the
cofactor sum does not decide `R2`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- A sign read in the field with two elements is one. -/
theorem intCast_sign_zmod_two {ι : Type*} [Fintype ι] [DecidableEq ι] (π : Equiv.Perm ι) :
    ((Equiv.Perm.sign π : ℤ) : ZMod 2) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · simp [h]
  · simp [h, CharTwo.neg_eq]

/-- The rows `e (r 0), …, e (r (N - 1))` of coordinate vectors: determinant one over `ZMod 2`
when `r` is injective, zero otherwise. -/
theorem det_coordRows {N : ℕ} (r : Fin N → Fin N) :
    (Matrix.of fun i => (Pi.single (r i) 1 : Fin N → ZMod 2)).det =
      if Function.Injective r then 1 else 0 := by
  split_ifs with hr
  · set π : Equiv.Perm (Fin N) := Equiv.ofBijective r (Finite.injective_iff_bijective.1 hr)
    have hM : (Matrix.of fun i => (Pi.single (r i) 1 : Fin N → ZMod 2)) =
        (1 : Matrix (Fin N) (Fin N) (ZMod 2)).submatrix π id := by
      ext i j
      simp [π, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hM, Matrix.det_permute, Matrix.det_one, mul_one]
    exact intCast_sign_zmod_two π
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, r i = r j ∧ i ≠ j := by
      simpa [Function.Injective] using hr
    exact Matrix.det_zero_of_row_eq hne (by funext k; simp only [of_apply, hij])

/-- The placements of `N` rows of a square of order `N` that respect the marks `a`: row `i < n`
puts its label `a i` in the diagonal cell `(i, i)` (Ercan's normal form `σ_i(i) = a_i`, after
renumbering rows and columns). -/
def marked {n : ℕ} (a : Fin n → Fin (n + 1)) : Finset (Fin (n + 1) → Equiv.Perm (Fin (n + 1))) :=
  univ.filter fun σ => ∀ i : Fin n, σ i.castSucc i.castSucc = a i

/-- **Ercan's prescribed determinant polynomial (1)** (arXiv:2612.11136v1, Section 2) over the
field with two elements, evaluated at the frames `A 0, …, A n` (row `i` lists the vectors
`A i 0, …, A i n`; the last row is the unknown last basis and carries no mark):
`P_a(A) = ∑_{σ respecting a} (∏ i, sgn σ_i) ∏ c, det (A 0 (σ 0 c), …, A n (σ n c))`. -/
def markedSum {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (a : Fin n → Fin (n + 1)) : ZMod 2 :=
  ∑ σ ∈ marked a, (∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ZMod 2)) *
    ∏ c, (Matrix.of fun i => A i (σ i c)).det

/-- The coordinate frame: every row is the coordinate basis `e 0, …, e (N - 1)`. -/
def coordFrame (N : ℕ) : Fin N → Fin N → Fin N → ZMod 2 := fun _ k => Pi.single k 1

/-- A placement is Latin when every column has distinct labels. -/
def IsLatin {N : ℕ} (σ : Fin N → Equiv.Perm (Fin N)) : Prop :=
  ∀ c, Function.Injective fun i => σ i c

open Classical in
/-- At the coordinate frame the summand of `markedSum` is the indicator of a Latin square. -/
theorem markedSum_coordFrame {n : ℕ} (a : Fin n → Fin (n + 1)) :
    markedSum (coordFrame (n + 1)) a = ∑ σ ∈ marked a, if IsLatin σ then 1 else 0 := by
  unfold markedSum
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [intCast_sign_zmod_two, Finset.prod_const_one, one_mul, coordFrame, det_coordRows]
  rw [Fintype.prod_boole]
  by_cases h : IsLatin σ
  · rw [if_pos h, if_pos (show ∀ c, Function.Injective fun i => σ i c from h)]
  · rw [if_neg h, if_neg (show ¬ ∀ c, Function.Injective fun i => σ i c from h)]

/-- In a symmetric placement (`σ i c = σ c i`) of even order whose rows are permutations, every
label occupies an even number of diagonal cells: the off-diagonal cells of a label pair up under
transposition, and the label fills one cell in each of the `N` rows. -/
theorem diag_count_even {N : ℕ} (hN : Even N) (σ : Fin N → Equiv.Perm (Fin N))
    (hsym : ∀ i c, σ i c = σ c i) (k : Fin N) :
    ∑ i, (if σ i i = k then (1 : ZMod 2) else 0) = 0 := by
  classical
  set f : Fin N × Fin N → ZMod 2 := fun p => if σ p.1 p.2 = k then 1 else 0 with hf
  have hrow : ∑ p ∈ (univ : Finset (Fin N)) ×ˢ univ, f p = 0 := by
    rw [Finset.sum_product]
    have hone : ∀ i, ∑ c, f (i, c) = 1 := by
      intro i
      simp only [hf, ← Equiv.eq_symm_apply]
      simp
    simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact ZMod.natCast_eq_zero_iff_even.2 hN
  have hoff : ∑ p ∈ (univ : Finset (Fin N)).offDiag, f p = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p _
      simp only [hf, Prod.fst_swap, Prod.snd_swap, hsym p.2 p.1]
      exact CharTwo.add_self_eq_zero _
    · intro p hp _ h
      rw [Finset.mem_offDiag] at hp
      exact hp.2.2 (congrArg Prod.snd h)
    · intro p hp
      rw [Finset.mem_offDiag] at hp ⊢
      exact ⟨hp.2.1, hp.1, Ne.symm hp.2.2⟩
    · intro p _
      exact Prod.swap_swap p
  rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _), hoff,
    add_zero] at hrow
  rw [Finset.diag, Finset.sum_map] at hrow
  exact hrow

/-- The transpose of a Latin placement. -/
noncomputable def transposeLatin {N : ℕ} (σ : Fin N → Equiv.Perm (Fin N)) (h : IsLatin σ) :
    Fin N → Equiv.Perm (Fin N) :=
  fun i => Equiv.ofBijective (fun c => σ c i) (Finite.injective_iff_bijective.1 (h i))

@[simp] theorem transposeLatin_apply {N : ℕ} (σ : Fin N → Equiv.Perm (Fin N)) (h : IsLatin σ)
    (i c : Fin N) : transposeLatin σ h i c = σ c i := rfl

theorem isLatin_transposeLatin {N : ℕ} (σ : Fin N → Equiv.Perm (Fin N)) (h : IsLatin σ) :
    IsLatin (transposeLatin σ h) := fun c _ _ hij => (σ c).injective hij

theorem transposeLatin_transposeLatin {N : ℕ} (σ : Fin N → Equiv.Perm (Fin N)) (h : IsLatin σ) :
    transposeLatin (transposeLatin σ h) (isLatin_transposeLatin σ h) = σ := by
  funext i
  ext c
  rfl

open Classical in
/-- **Obstruction in characteristic two.** In every even dimension `n + 1 ≥ 4`, for every tuple of
marks `a`, Ercan's prescribed determinant polynomial (1) over `ZMod 2` vanishes at the coordinate
frame. The Latin squares respecting the marks pair up: by a transposition of two labels absent
from the marks when `a` repeats a label, and by transposition of the square when the `n` marks
are distinct (a symmetric square would carry a mark exactly once on its diagonal, against
`diag_count_even`). -/
theorem markedSum_coordFrame_eq_zero {n : ℕ} (hn : 2 ≤ n) (hN : Even (n + 1))
    (a : Fin n → Fin (n + 1)) : markedSum (coordFrame (n + 1)) a = 0 := by
  rw [markedSum_coordFrame, ← Finset.sum_filter]
  by_cases ha : Function.Injective a
  · refine Finset.sum_involution
      (fun σ hσ => transposeLatin σ (Finset.mem_filter.1 hσ).2) ?_ ?_ ?_ ?_
    · intro σ _
      exact CharTwo.add_self_eq_zero _
    · intro σ hσ _ hfix
      have hL := (Finset.mem_filter.1 hσ).2
      have hsym : ∀ i c, σ i c = σ c i := fun i c => by
        have := congrArg (fun τ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)) => τ c i) hfix
        simpa using this
      have hmk : ∀ i : Fin n, σ i.castSucc i.castSucc = a i :=
        (Finset.mem_filter.1 (Finset.mem_filter.1 hσ).1).2
      obtain ⟨j, hj⟩ : ∃ j : Fin n, σ (Fin.last n) (Fin.last n) ≠ a j := by
        by_cases h0 : σ (Fin.last n) (Fin.last n) = a ⟨0, by omega⟩
        · refine ⟨⟨1, by omega⟩, fun h1 => ?_⟩
          have := ha (h0.symm.trans h1)
          simp [Fin.ext_iff] at this
        · exact ⟨⟨0, by omega⟩, h0⟩
      have hcount := diag_count_even hN σ hsym (a j)
      rw [Fin.sum_univ_castSucc, if_neg hj, add_zero] at hcount
      simp only [hmk, ha.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hcount
      exact one_ne_zero hcount
    · intro σ hσ
      have hL := (Finset.mem_filter.1 hσ).2
      have hmk : ∀ i : Fin n, σ i.castSucc i.castSucc = a i :=
        (Finset.mem_filter.1 (Finset.mem_filter.1 hσ).1).2
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ?_⟩,
        isLatin_transposeLatin σ hL⟩
      simpa using hmk i
    · intro σ hσ
      exact transposeLatin_transposeLatin σ _
  · obtain ⟨b, b', hb, hb', hbb'⟩ :
        ∃ b b', b ∉ univ.image a ∧ b' ∉ univ.image a ∧ b ≠ b' := by
      have hlt : (univ.image a).card < n := by
        refine lt_of_le_of_ne ((Finset.card_image_le).trans (by simp)) fun h => ha ?_
        have := Finset.card_image_iff.1 (h.trans (by simp))
        exact Set.injOn_univ.1 (by simpa using this)
      have h2 : 1 < (univ.image a)ᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]
        omega
      obtain ⟨b, b', hb, hb', hne⟩ := Finset.one_lt_card_iff.1 h2
      exact ⟨b, b', Finset.mem_compl.1 hb, Finset.mem_compl.1 hb', hne⟩
    have hab : ∀ i, a i ≠ b ∧ a i ≠ b' := fun i =>
      ⟨fun h => hb (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h⟩),
        fun h => hb' (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h⟩)⟩
    refine Finset.sum_involution
      (fun σ _ => fun i => (σ i).trans (Equiv.swap b b')) ?_ ?_ ?_ ?_
    · intro σ _
      exact CharTwo.add_self_eq_zero _
    · intro σ _ _ hfix
      have := congrArg (fun τ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)) =>
        τ 0 ((σ 0).symm b)) hfix
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left] at this
      exact hbb' this.symm
    · intro σ hσ
      have hL := (Finset.mem_filter.1 hσ).2
      have hmk : ∀ i : Fin n, σ i.castSucc i.castSucc = a i :=
        (Finset.mem_filter.1 (Finset.mem_filter.1 hσ).1).2
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ?_⟩,
        fun c => (Equiv.swap b b').injective.comp (hL c)⟩
      simp only [Equiv.trans_apply, hmk]
      exact Equiv.swap_apply_of_ne_of_ne (hab i).1 (hab i).2
    · intro σ _
      funext i
      ext c
      simp

/-- Ercan's cofactor sum (the left side of his identity (3) over `ZMod 2`): the sum over the
placements of the `n` known rows respecting the marks of `(∏ i, sgn σ_i) det H_σ`, where the rows
of `H_σ` are the column normals. -/
def cofactorSum {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (a : Fin n → Fin (n + 1)) : ZMod 2 :=
  ∑ σ ∈ univ.filter (fun σ : Fin n → Equiv.Perm (Fin (n + 1)) => ∀ i, σ i i.castSucc = a i),
    (∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ZMod 2)) * (Matrix.of (columnNormal A σ)).det

/-- **The method** (Ercan's proof of Theorem A from (3)): a nonzero cofactor sum gives a placement
respecting the marks whose column normals are linearly independent. -/
theorem exists_placement_of_cofactorSum_ne_zero {n : ℕ}
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (a : Fin n → Fin (n + 1))
    (h : cofactorSum A a ≠ 0) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), (∀ i, σ i i.castSucc = a i) ∧
      LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨σ, hσ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨σ, (Finset.mem_filter.1 hσ).2, ?_⟩
  refine (linearIndependent_iff_det_ne_zero (Matrix.of (columnNormal A σ))).2 ?_
  exact right_ne_zero_of_mul hne

/-- The product of the normal matrix and the last basis: entry `(c, k)` is the determinant of
column `c` completed by `b k`. -/
theorem normal_mul_entry {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (σ : Fin n → Equiv.Perm (Fin (n + 1))) (b : Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (c k : Fin (n + 1)) :
    (Matrix.of (columnNormal A σ) * Matrix.of fun j k => b k j) c k =
      (snocRows (fun i => A i (σ i c)) (b k)).det := by
  rw [det_snocRows, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [columnNormal, mul_comm]

/-- Over `ZMod 2` the permanent is the determinant. -/
theorem sum_prod_eq_det {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2)) :
    ∑ τ : Equiv.Perm (Fin m), ∏ c, M c (τ c) = M.det := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, intCast_sign_zmod_two, one_mul]
  rfl

/-- **Ercan's identity (3) over `ZMod 2`**: the prescribed determinant polynomial with last row `b`
is the cofactor sum times `det b`. -/
theorem markedSum_snoc {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (b : Fin (n + 1) → Fin (n + 1) → ZMod 2) (a : Fin n → Fin (n + 1)) :
    markedSum (Fin.snoc (α := fun _ => Fin (n + 1) → Fin (n + 1) → ZMod 2) A b) a =
      cofactorSum A a * (Matrix.of fun j k => b k j).det := by
  classical
  unfold markedSum cofactorSum marked
  simp only [intCast_sign_zmod_two, Finset.prod_const_one, one_mul]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul]
  rw [← (Fin.snocEquiv fun _ => Equiv.Perm (Fin (n + 1))).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc]
  split_ifs with hσ
  · rw [← Matrix.det_mul, ← sum_prod_eq_det]
    refine Finset.sum_congr rfl fun τ _ => ?_
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [normal_mul_entry]
    congr 1
    ext i j
    induction i using Fin.lastCases with
    | last => simp [snocRows]
    | cast i => simp [snocRows]
  · simp

/-- The coordinate frame of order `n + 1` is `n` coordinate rows followed by the coordinate last
basis. -/
theorem coordFrame_eq_snoc (n : ℕ) :
    coordFrame (n + 1) = Fin.snoc (α := fun _ => Fin (n + 1) → Fin (n + 1) → ZMod 2)
      (fun _ k => Pi.single k 1) (fun k => Pi.single k 1) := by
  funext i
  induction i using Fin.lastCases with
  | last => rw [Fin.snoc_last]; rfl
  | cast i => rw [Fin.snoc_castSucc]; rfl

/-- The coordinate last basis has determinant one. -/
theorem det_coordBasis (m : ℕ) :
    (Matrix.of fun j k => (Pi.single k 1 : Fin m → ZMod 2) j).det = 1 := by
  have : (Matrix.of fun j k => (Pi.single k 1 : Fin m → ZMod 2) j) = 1 := by
    ext j k
    simp [Matrix.one_apply, Pi.single_apply]
  rw [this, Matrix.det_one]

/-- **The cofactor sum is blind at the coordinate frame** in every even dimension `n + 1 ≥ 4`, for
every tuple of marks. -/
theorem cofactorSum_coord_eq_zero {n : ℕ} (hn : 2 ≤ n) (hN : Even (n + 1))
    (a : Fin n → Fin (n + 1)) : cofactorSum (fun _ k => Pi.single k 1) a = 0 := by
  have h := markedSum_coordFrame_eq_zero hn hN a
  rw [coordFrame_eq_snoc, markedSum_snoc, det_coordBasis, mul_one] at h
  exact h

/-- In dimension `2 ^ e`, `e ≥ 2`, the cofactor sum vanishes at the coordinate frame for every
tuple of marks. -/
theorem cofactorSum_coord_pow_eq_zero {e : ℕ} (he : 2 ≤ e)
    (a : Fin (2 ^ e - 1) → Fin (2 ^ e - 1 + 1)) :
    cofactorSum (fun _ k => Pi.single k 1) a = 0 := by
  have h4 : 4 ≤ 2 ^ e := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  refine cofactorSum_coord_eq_zero (by omega) ?_ a
  rw [Nat.sub_add_cancel (by omega)]
  exact (Nat.even_pow' (by omega)).2 even_two

/-- `Fin.snoc castSucc x` is injective exactly when `x` is the last index. -/
theorem injective_snoc_castSucc_iff {n : ℕ} (x : Fin (n + 1)) :
    Function.Injective (Fin.snoc (α := fun _ => Fin (n + 1)) Fin.castSucc x) ↔ x = Fin.last n := by
  constructor
  · intro h
    by_contra hx
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 hx
    have := @h k.castSucc (Fin.last n) (by simp)
    exact (Fin.castSucc_lt_last k).ne this
  · rintro rfl
    have : Fin.snoc (α := fun _ => Fin (n + 1)) Fin.castSucc (Fin.last n) = id := by
      funext i
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp
    rw [this]
    exact Function.injective_id

/-- At the coordinate frame the cyclic placement `σ i c = c + i` has column normals
`e (c + n)`: column `c` misses exactly the label `c + n`. -/
theorem columnNormal_cyclic (n : ℕ) (c : Fin (n + 1)) :
    columnNormal (fun _ k => (Pi.single k 1 : Fin (n + 1) → ZMod 2))
      (fun i => Equiv.addRight i.castSucc) c = Pi.single (c + Fin.last n) 1 := by
  funext j
  have hrows : snocRows (fun i : Fin n => (Pi.single (c + i.castSucc) 1 : Fin (n + 1) → ZMod 2))
      (Pi.single j 1) = Matrix.of fun i => (Pi.single
        (c + Fin.snoc (α := fun _ => Fin (n + 1)) Fin.castSucc (j - c) i) 1 :
          Fin (n + 1) → ZMod 2) := by
    ext i k
    induction i using Fin.lastCases with
    | last => simp [snocRows]
    | cast i => simp [snocRows]
  simp only [columnNormal, normal, Equiv.coe_addRight]
  rw [hrows, det_coordRows]
  have hinj : Function.Injective (fun i =>
      c + Fin.snoc (α := fun _ => Fin (n + 1)) Fin.castSucc (j - c) i) ↔ j = c + Fin.last n := by
    rw [show (fun i => c + Fin.snoc (α := fun _ => Fin (n + 1)) Fin.castSucc (j - c) i) =
      (fun x => c + x) ∘ Fin.snoc (α := fun _ => Fin (n + 1)) Fin.castSucc (j - c) from rfl,
      (add_right_injective c).of_comp_iff, injective_snoc_castSucc_iff, sub_eq_iff_eq_add']
  rw [Pi.single_apply]
  by_cases hj : j = c + Fin.last n
  · rw [if_pos hj, if_pos (hinj.2 hj)]
  · rw [if_neg hj, if_neg (fun h => hj (hinj.1 h))]

/-- The cyclic placement of `n` coordinate rows has linearly independent column normals. -/
theorem linearIndependent_columnNormal_cyclic (n : ℕ) :
    LinearIndependent (ZMod 2) (columnNormal (fun _ k => (Pi.single k 1 : Fin (n + 1) → ZMod 2))
      (fun i => Equiv.addRight i.castSucc)) := by
  have h := (Pi.basisFun (ZMod 2) (Fin (n + 1))).linearIndependent.comp _
    (add_left_injective (Fin.last n))
  convert h using 1
  funext c
  simp [columnNormal_cyclic]

/-- **The method is blind, the instance is not.** In every even dimension `n + 1 ≥ 4`, with `n`
coordinate rows and the marks `a i = 2 i` of the cyclic placement, a placement respecting the marks
with linearly independent column normals exists (so `R2`'s conclusion holds at this instance for
these prescriptions), while the cofactor sum vanishes. -/
theorem cofactorSum_blind {n : ℕ} (hn : 2 ≤ n) (hN : Even (n + 1)) :
    (∃ σ : Fin n → Equiv.Perm (Fin (n + 1)),
      (∀ i, σ i i.castSucc = i.castSucc + i.castSucc) ∧
        LinearIndependent (ZMod 2) (columnNormal (fun _ k => Pi.single k 1) σ)) ∧
      cofactorSum (fun _ k => Pi.single k 1) (fun i : Fin n => i.castSucc + i.castSucc) = 0 :=
  ⟨⟨fun i => Equiv.addRight i.castSucc, fun _ => rfl, linearIndependent_columnNormal_cyclic n⟩,
    cofactorSum_coord_eq_zero hn hN _⟩

end RotaBinary
