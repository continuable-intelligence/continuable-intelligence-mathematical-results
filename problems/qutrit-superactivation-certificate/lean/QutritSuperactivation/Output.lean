import QutritSuperactivation.Channel

/-! The two output states of `labelled ⊗ erasure` at a classically correlated pure input, and their
entropies. -/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace QutritSuperactivation

variable {A B E X : Type*} [Fintype A] [Fintype B] [Fintype E] [Fintype X]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq X]
variable (s : A → B → E) (Q : A → B → ℝ) (q : Fin 4 → ℝ) (xs : Fin 4 → X) (as : Fin 4 → A)

/-- The input vector with weights `q` and symbols `xs`, `as`. -/
noncomputable def corrInput (t : X × (A × Fin 4)) : ℂ :=
  if t.1 = xs t.2.2 ∧ t.2.1 = as t.2.2 then (Real.sqrt (q t.2.2) : ℂ) else 0

theorem star_sqrt (r : ℝ) : star ((Real.sqrt r : ℝ) : ℂ) = (Real.sqrt r : ℝ) :=
  Complex.conj_ofReal _

/-- A diagonal positive matrix as a sum of rank-one operators. -/
theorem flag_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (i j : ι) :
    ∑ k, (if i = k then ((Real.sqrt (p i) : ℝ) : ℂ) else 0) *
      star (if j = k then ((Real.sqrt (p j) : ℝ) : ℂ) else 0) =
      if i = j then ((p i : ℝ) : ℂ) else 0 := by
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst h
      rw [if_pos rfl, if_pos rfl, star_sqrt, sqrt_mul_self' (hp i)]
    · rw [if_neg (Ne.symm h), if_neg h, star_zero, mul_zero]
  · intro k _ hk
    rw [if_neg (Ne.symm hk), zero_mul]
  · simp

/-- The Gram matrix of the columns of `flag_sum`. -/
theorem flag_gram {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (j k : ι) :
    ∑ i, star (if i = j then ((Real.sqrt (p i) : ℝ) : ℂ) else 0) *
      (if i = k then ((Real.sqrt (p i) : ℝ) : ℂ) else 0) =
      if j = k then ((p j : ℝ) : ℂ) else 0 := by
  rw [Finset.sum_eq_single j]
  · by_cases h : j = k
    · subst h
      rw [if_pos rfl, if_pos rfl, star_sqrt, sqrt_mul_self' (hp j)]
    · rw [if_neg h, if_neg h, mul_zero]
  · intro i _ hi
    rw [if_neg hi, star_zero, zero_mul]
  · simp

/-- The joint probability of the reference and the output. -/
def probXB (x : X) (b : B) : ℝ := ∑ c, if x = xs c then q c * Q (as c) b else 0

/-- The joint probability of the reference and the label. -/
def probXE (x : X) (e : E) : ℝ := ∑ c, if x = xs c then q c * labelProb s Q (as c) e else 0

/-- The probability of the output. -/
def probB (b : B) : ℝ := ∑ c, q c * Q (as c) b

/-- The probability of the label. -/
def probE (e : E) : ℝ := ∑ c, q c * labelProb s Q (as c) e

/-- The amplitude of `(x, b, c)` with the label `e`. -/
noncomputable def amp (e : E) (x : X) (b : B) (c : Fin 4) : ℂ :=
  if x = xs c then labelled s Q e b (as c) * (Real.sqrt (q c) : ℂ) else 0

omit [DecidableEq B] [Fintype B] [Fintype E] [Fintype X] in
theorem amp_eq (e : E) (x : X) (b : B) (c : Fin 4) :
    ∑ a, labelled s Q e b a * corrInput q xs as (x, (a, c)) = amp s Q q xs as e x b c := by
  by_cases h : x = xs c
  · simp [corrInput, amp, h]
  · simp [corrInput, amp, h]

variable {s Q q}

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype E] [Fintype X] in
theorem amp_column (hQ : ∀ a b, 0 ≤ Q a b) (hq : ∀ c, 0 ≤ q c) (e e' : E) (x y : X) (c : Fin 4) :
    ∑ b, amp s Q q xs as e x b c * star (amp s Q q xs as e' y b c) =
      if e = e' ∧ x = y then (if x = xs c then (q c * labelProb s Q (as c) e : ℝ) else 0 : ℂ)
      else 0 := by
  by_cases h : x = xs c
  · by_cases h' : y = xs c
    · have e1 : ∀ b, amp s Q q xs as e x b c * star (amp s Q q xs as e' y b c) =
          (q c : ℂ) * (labelled s Q e b (as c) * star (labelled s Q e' b (as c))) := by
        intro b
        rw [amp, amp, if_pos h, if_pos h', star_mul', star_sqrt, ← sqrt_mul_self' (hq c)]
        ring
      simp only [e1]
      rw [← Finset.mul_sum, labelled_column hQ]
      have : x = y := h.trans h'.symm
      by_cases he : e = e'
      · simp [he, this, h']
      · simp [he]
    · have : x ≠ y := fun hxy => h' (hxy ▸ h)
      simp [amp, h', this]
  · simp [amp, h]

omit [DecidableEq A] [Fintype A] [Fintype B] [Fintype X] in
theorem amp_row (hQ : ∀ a b, 0 ≤ Q a b) (hq : ∀ c, 0 ≤ q c)
    (hs : ∀ a, Function.Injective (s a)) (x y : X) (b b' : B) (c : Fin 4) :
    ∑ e, amp s Q q xs as e x b c * star (amp s Q q xs as e y b' c) =
      if x = y ∧ b = b' then (if x = xs c then (q c * Q (as c) b : ℝ) else 0 : ℂ) else 0 := by
  by_cases h : x = xs c
  · by_cases h' : y = xs c
    · have e1 : ∀ e, amp s Q q xs as e x b c * star (amp s Q q xs as e y b' c) =
          (q c : ℂ) * (labelled s Q e b (as c) * star (labelled s Q e b' (as c))) := by
        intro e
        rw [amp, amp, if_pos h, if_pos h', star_mul', star_sqrt, ← sqrt_mul_self' (hq c)]
        ring
      simp only [e1]
      rw [← Finset.mul_sum, labelled_row hQ hs]
      have : x = y := h.trans h'.symm
      by_cases hb : b = b'
      · simp [hb, this, h']
      · simp [hb]
    · have : x ≠ y := fun hxy => h' (hxy ▸ h)
      simp [amp, h', this]
  · simp [amp, h]

/-! ### The state with the reference -/

variable (s Q q)

/-- The columns of the output with the reference. -/
noncomputable def colXBF : Matrix (X × (B × (Fin 4 ⊕ Unit))) (E ⊕ X × B) ℂ :=
  of fun t j => match t.2.2, j with
    | Sum.inl c, Sum.inl e => (Real.sqrt (1 / 2) : ℂ) * amp s Q q xs as e t.1 t.2.1 c
    | Sum.inr (), Sum.inr j => if (t.1, t.2.1) = j then
        (Real.sqrt (1 / 2 * probXB Q q xs as t.1 t.2.1) : ℂ) else 0
    | _, _ => 0

/-- The columns of the output without the reference. -/
noncomputable def colBF : Matrix (B × (Fin 4 ⊕ Unit)) ((X × E) ⊕ B) ℂ :=
  of fun t j => match t.2, j with
    | Sum.inl c, Sum.inl e => (Real.sqrt (1 / 2) : ℂ) * amp s Q q xs as e.2 e.1 t.1 c
    | Sum.inr (), Sum.inr j => if t.1 = j then
        (Real.sqrt (1 / 2 * probB Q q as t.1) : ℂ) else 0
    | _, _ => 0

variable {s Q q}

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] [Fintype X] in
theorem probXB_nonneg (hQ : ∀ a b, 0 ≤ Q a b) (hq : ∀ c, 0 ≤ q c) (x : X) (b : B) :
    0 ≤ probXB Q q xs as x b :=
  Finset.sum_nonneg fun c _ => by
    split_ifs
    · exact mul_nonneg (hq c) (hQ _ _)
    · exact le_rfl

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
theorem probB_nonneg (hQ : ∀ a b, 0 ≤ Q a b) (hq : ∀ c, 0 ≤ q c) (b : B) : 0 ≤ probB Q q as b :=
  Finset.sum_nonneg fun c _ => mul_nonneg (hq c) (hQ _ _)

theorem half_mul_star (z w : ℂ) : (Real.sqrt (1 / 2) : ℂ) * z * star ((Real.sqrt (1 / 2) : ℂ) * w) =
    1 / 2 * (z * star w) := by
  rw [star_mul', star_sqrt, ← sqrt_half_mul]
  ring

omit [Fintype B] [Fintype X] in
/-- The output with the reference: an entry with one flag pair. -/
theorem out_entry (hQ : ∀ a b, 0 ≤ Q a b) (hq : ∀ c, 0 ≤ q c)
    (hs : ∀ a, Function.Injective (s a)) (x y : X) (b b' : B) (g h : Fin 4 ⊕ Unit) :
    ∑ k, (tensor (labelled s Q) erasure k *ᵥ fun a => corrInput q xs as (x, a)) (b, g) *
        star ((tensor (labelled s Q) erasure k *ᵥ fun a => corrInput q xs as (y, a)) (b', h)) =
      match g, h with
      | Sum.inl c, Sum.inl c' =>
          ∑ e, 1 / 2 * (amp s Q q xs as e x b c * star (amp s Q q xs as e y b' c'))
      | Sum.inr (), Sum.inr () =>
          if x = y ∧ b = b' then ((1 / 2 * probXB Q q xs as x b : ℝ) : ℂ) else 0
      | _, _ => 0 := by
  rw [Fintype.sum_prod_type]
  simp only [tensor_erasure_mulVec, Fintype.sum_sum_type]
  rcases g with c | ⟨⟩ <;> rcases h with c' | ⟨⟩
  · simp only [zero_mul, Finset.sum_const_zero, zero_add, Finset.univ_unique,
      Finset.sum_singleton, amp_eq, half_mul_star]
  · simp
  · simp
  · simp only [amp_eq, half_mul_star, Finset.univ_unique, Finset.sum_singleton, zero_mul,
      add_zero]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, amp_row xs as hQ hq hs]
    by_cases hxy : x = y ∧ b = b'
    · simp only [if_pos hxy, probXB]
      rw [Complex.ofReal_mul, Complex.ofReal_sum]
      simp only [apply_ite Complex.ofReal, Complex.ofReal_mul, Complex.ofReal_zero]
      norm_num
    · simp [if_neg hxy]

theorem outXBF (hQ : ∀ a b, 0 ≤ Q a b) (hq : ∀ c, 0 ≤ q c) (hs : ∀ a, Function.Injective (s a)) :
    krausMap (tensor (idKraus (ξ := X)) (tensor (labelled s Q) erasure))
      (pure (corrInput q xs as)) = colXBF s Q q xs as * (colXBF s Q q xs as)ᴴ := by
  ext ⟨x, b, g⟩ ⟨y, b', h⟩
  rw [krausMap_tensor_id_pure, out_entry xs as hQ hq hs, mul_apply, Fintype.sum_sum_type]
  rcases g with c | ⟨⟩ <;> rcases h with c' | ⟨⟩
  · simp only [colXBF, conjTranspose_apply, of_apply, half_mul_star, zero_mul,
      Finset.sum_const_zero, add_zero]
  · simp [colXBF]
  · simp [colXBF]
  · simp only [colXBF, conjTranspose_apply, of_apply, zero_mul, Finset.sum_const_zero, zero_add]
    rw [flag_sum (fun t : X × B => 1 / 2 * probXB Q q xs as t.1 t.2) (fun t => mul_nonneg
      (by norm_num) (probXB_nonneg xs as hQ hq t.1 t.2)) (x, b) (y, b')]
    simp only [Prod.mk.injEq]

omit [DecidableEq A] [Fintype A] [Fintype E] in
theorem colXBF_orth (hQ : ∀ a b, 0 ≤ Q a b) (hq : ∀ c, 0 ≤ q c) :
    (colXBF s Q q xs as)ᴴ * colXBF s Q q xs as =
      diagonal fun j => ((Sum.elim (fun e => 1 / 2 * probE s Q q as e)
        (fun p => 1 / 2 * probXB Q q xs as p.1 p.2) j : ℝ) : ℂ) := by
  ext j k
  rw [mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  rcases j with e | ⟨y, b⟩ <;> rcases k with e' | ⟨z, b'⟩
  · simp only [colXBF, conjTranspose_apply, of_apply, mul_zero, add_zero]
    have e1 : ∀ (x : X) (b : B) (c : Fin 4),
        star ((Real.sqrt (1 / 2) : ℂ) * amp s Q q xs as e x b c) *
          ((Real.sqrt (1 / 2) : ℂ) * amp s Q q xs as e' x b c) =
        1 / 2 * (amp s Q q xs as e' x b c * star (amp s Q q xs as e x b c)) := by
      intro x b c
      rw [mul_comm, half_mul_star]
    simp only [e1]
    have e2 : ∀ x : X, ∑ b, ∑ c, (1 / 2 : ℂ) *
        (amp s Q q xs as e' x b c * star (amp s Q q xs as e x b c)) =
        ∑ c, (1 / 2 : ℂ) * (if e' = e ∧ x = x then
          (if x = xs c then (q c * labelProb s Q (as c) e' : ℝ) else 0 : ℂ) else 0) := by
      intro x
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, amp_column xs as hQ hq]
    simp only [e2]
    rw [Finset.sum_comm, diagonal_apply]
    by_cases he : e = e'
    · subst he
      simp [probE, Finset.mul_sum]
    · simp [he, Ne.symm he]
  · simp [colXBF]
  · simp [colXBF]
  · simp only [colXBF, conjTranspose_apply, of_apply, star_zero, zero_mul, Finset.sum_const_zero,
      zero_add]
    rw [← Fintype.sum_prod_type (f := fun p : X × B => star (if (p.1, p.2) = (y, b) then
        (Real.sqrt (1 / 2 * probXB Q q xs as p.1 p.2) : ℂ) else 0) *
        (if (p.1, p.2) = (z, b') then (Real.sqrt (1 / 2 * probXB Q q xs as p.1 p.2) : ℂ) else 0)),
      flag_gram (fun t : X × B => 1 / 2 * probXB Q q xs as t.1 t.2) (fun t => mul_nonneg
      (by norm_num) (probXB_nonneg xs as hQ hq t.1 t.2)) (y, b) (z, b'), diagonal_apply]
    simp only [Sum.inr.injEq, Sum.elim_inr]

theorem entropy_outXBF (hQ : ∀ a b, 0 ≤ Q a b) (hq : ∀ c, 0 ≤ q c)
    (hs : ∀ a, Function.Injective (s a)) :
    entropy (krausMap (tensor (idKraus (ξ := X)) (tensor (labelled s Q) erasure))
      (pure (corrInput q xs as))) =
      ∑ e, Real.negMulLog (1 / 2 * probE s Q q as e) +
        ∑ x, ∑ b, Real.negMulLog (1 / 2 * probXB Q q xs as x b) := by
  rw [outXBF xs as hQ hq hs, entropy_mul_conjTranspose _ _ (colXBF_orth xs as hQ hq),
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]

/-! ### The state without the reference -/

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
theorem sum_probXB (b : B) : ∑ x, probXB Q q xs as x b = probB Q q as b := by
  simp only [probXB, probB]
  rw [Finset.sum_comm]
  simp

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype E] in
theorem sum_probXE (e : E) : ∑ x, probXE s Q q xs as x e = probE s Q q as e := by
  simp only [probXE, probE]
  rw [Finset.sum_comm]
  simp

theorem outBF (hQ : ∀ a b, 0 ≤ Q a b) (hq : ∀ c, 0 ≤ q c) (hs : ∀ a, Function.Injective (s a)) :
    krausMap (tensor (labelled s Q) erasure) (traceLeft (pure (corrInput q xs as))) =
      colBF s Q q xs as * (colBF s Q q xs as)ᴴ := by
  ext ⟨b, g⟩ ⟨b', h⟩
  rw [krausMap_traceLeft_pure]
  simp only [out_entry xs as hQ hq hs]
  rw [mul_apply, Fintype.sum_sum_type]
  rcases g with c | ⟨⟩ <;> rcases h with c' | ⟨⟩
  · simp only [colBF, conjTranspose_apply, of_apply, half_mul_star, zero_mul,
      Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
  · simp [colBF]
  · simp [colBF]
  · simp only [colBF, conjTranspose_apply, of_apply, zero_mul, Finset.sum_const_zero, zero_add]
    rw [flag_sum (fun t : B => 1 / 2 * probB Q q as t) (fun t => mul_nonneg
      (by norm_num) (probB_nonneg as hQ hq t)) b b']
    by_cases hb : b = b'
    · simp only [hb, true_and, if_true]
      rw [← Complex.ofReal_sum, ← Finset.mul_sum, sum_probXB]
    · simp [hb]

omit [DecidableEq A] [Fintype A] [Fintype E] [Fintype X] in
theorem colBF_orth (hQ : ∀ a b, 0 ≤ Q a b) (hq : ∀ c, 0 ≤ q c) :
    (colBF s Q q xs as)ᴴ * colBF s Q q xs as =
      diagonal fun j => ((Sum.elim (fun e => 1 / 2 * probXE s Q q xs as e.1 e.2)
        (fun b => 1 / 2 * probB Q q as b) j : ℝ) : ℂ) := by
  ext j k
  rw [mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  rcases j with ⟨x, e⟩ | b <;> rcases k with ⟨y, e'⟩ | b'
  · simp only [colBF, conjTranspose_apply, of_apply, mul_zero, add_zero]
    have e1 : ∀ (b : B) (c : Fin 4),
        star ((Real.sqrt (1 / 2) : ℂ) * amp s Q q xs as e x b c) *
          ((Real.sqrt (1 / 2) : ℂ) * amp s Q q xs as e' y b c) =
        1 / 2 * (amp s Q q xs as e' y b c * star (amp s Q q xs as e x b c)) := by
      intro b c
      rw [mul_comm, half_mul_star]
    simp only [e1]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, amp_column xs as hQ hq]
    rw [diagonal_apply]
    by_cases h : e = e' ∧ x = y
    · obtain ⟨rfl, rfl⟩ := h
      simp [probXE, Finset.mul_sum, apply_ite]
    · have h' : ¬ (e' = e ∧ y = x) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
      have h'' : ¬ ((Sum.inl (x, e) : X × E ⊕ B) = Sum.inl (y, e')) := by
        intro h''
        have := Prod.mk.inj (Sum.inl.inj h'')
        exact h ⟨this.2, this.1⟩
      simp only [if_neg h', if_neg h'', Finset.sum_const_zero, mul_zero]
  · simp [colBF]
  · simp [colBF]
  · simp only [colBF, conjTranspose_apply, of_apply, star_zero, zero_mul, Finset.sum_const_zero,
      zero_add]
    rw [flag_gram (fun t : B => 1 / 2 * probB Q q as t) (fun t => mul_nonneg
      (by norm_num) (probB_nonneg as hQ hq t)) b b', diagonal_apply]
    simp only [Sum.inr.injEq, Sum.elim_inr]

theorem entropy_outBF (hQ : ∀ a b, 0 ≤ Q a b) (hq : ∀ c, 0 ≤ q c)
    (hs : ∀ a, Function.Injective (s a)) :
    entropy (krausMap (tensor (labelled s Q) erasure) (traceLeft (pure (corrInput q xs as)))) =
      ∑ x, ∑ e, Real.negMulLog (1 / 2 * probXE s Q q xs as x e) +
        ∑ b, Real.negMulLog (1 / 2 * probB Q q as b) := by
  rw [outBF xs as hQ hq hs, entropy_mul_conjTranspose _ _ (colBF_orth xs as hQ hq),
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]

end QutritSuperactivation
