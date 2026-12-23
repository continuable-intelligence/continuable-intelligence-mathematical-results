import ZarembaSeven.Raney

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The transcriber reading of the Raney layer: a run of `k` equal letters in an
`R`/`L` word forces a partial quotient at least `k`. For a pair `(X, Y)` of natural numbers,
`quotients Y X` is the continued fraction of `X / Y` with its integer part (Euclid's algorithm on
`(Y, X)`); `Big k X Y` says that one of its partial quotients is at least `k`. The action of `R`
is `(X, Y) ↦ (X + Y, Y)` and the action of `L` is `(X, Y) ↦ (X, X + Y)`; both keep `Big k`
(`big_R`, `big_L`), and `R ^ k`, `L ^ k` create it (`big_rep_true`, `big_rep_false`). Hence the
image of a positive pair under an `R`/`L` word containing a run of `k` equal letters has a partial
quotient at least `k` (`big_run`), uniformly in the word. -/

/-- One partial quotient of `X / Y` (integer part included) is at least `k`. -/
def Big (k X Y : ℕ) : Prop := ∃ x ∈ quotients Y X, k ≤ x

theorem quotients_pos (Y X : ℕ) (hY : 0 < Y) :
    quotients Y X = X / Y :: quotients (X % Y) Y := by
  rw [quotients, if_neg hY.ne']

/-- For `0 < X < Y` the expansion of `X / Y` is `0` followed by the expansion of `Y / X`. -/
theorem quotients_lt (Y X : ℕ) (hX : 0 < X) (h : X < Y) :
    quotients Y X = 0 :: quotients X Y := by
  rw [quotients_pos Y X (hX.trans h), Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]

/-- `Big` is symmetric for `k ≥ 1`: inverting the value only adds or removes a leading zero. -/
theorem big_swap (k X Y : ℕ) (hk : 1 ≤ k) (h : Big k X Y) : Big k Y X := by
  obtain ⟨x, hx, hkx⟩ := h
  rcases Nat.eq_zero_or_pos Y with rfl | hY
  · simp [quotients] at hx
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · rw [quotients_pos Y 0 hY, Nat.zero_div, Nat.zero_mod] at hx
    simp [quotients] at hx
    omega
  rcases lt_trichotomy X Y with hXY | rfl | hXY
  · rw [quotients_lt Y X hX hXY] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact ⟨x, hx, hkx⟩
  · exact ⟨x, hx, hkx⟩
  · refine ⟨x, ?_, hkx⟩
    rw [quotients_lt X Y hY hXY]
    exact List.mem_cons_of_mem _ hx

/-- The action of `R` keeps `Big k`. -/
theorem big_R (k X Y : ℕ) (h : Big k X Y) : Big k (X + Y) Y := by
  obtain ⟨x, hx, hkx⟩ := h
  rcases Nat.eq_zero_or_pos Y with rfl | hY
  · simp [quotients] at hx
  rw [quotients_pos Y X hY] at hx
  rw [Big, quotients_pos Y (X + Y) hY, Nat.add_div_right X hY, Nat.add_mod_right]
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨X / Y + 1, List.mem_cons_self, Nat.le_succ_of_le hkx⟩
  · exact ⟨x, List.mem_cons_of_mem _ hx, hkx⟩

/-- The action of `L` keeps `Big k` for `k ≥ 1`. -/
theorem big_L (k X Y : ℕ) (hk : 1 ≤ k) (h : Big k X Y) : Big k X (X + Y) := by
  have h1 := big_R k Y X (big_swap k X Y hk h)
  rw [Nat.add_comm] at h1
  exact big_swap k _ _ hk h1

/-- `R ^ k` creates a partial quotient at least `k`. -/
theorem big_rep_true (k X Y : ℕ) (hY : 0 < Y) : Big k (X + k * Y) Y := by
  refine ⟨(X + k * Y) / Y, ?_, ?_⟩
  · rw [quotients_pos Y _ hY]
    exact List.mem_cons_self
  · rw [Nat.add_mul_div_right X k hY]
    exact Nat.le_add_left k (X / Y)

/-- `L ^ k` creates a partial quotient at least `k` (`k ≥ 1`). -/
theorem big_rep_false (k X Y : ℕ) (hk : 1 ≤ k) (hX : 0 < X) : Big k X (Y + k * X) :=
  big_swap k _ _ hk (big_rep_true k Y X hX)

/-- The action of an `R`/`L` word on a pair of natural numbers. -/
def lrAct : List Bool → ℕ × ℕ → ℕ × ℕ
  | [], v => v
  | true :: W, v => ((lrAct W v).1 + (lrAct W v).2, (lrAct W v).2)
  | false :: W, v => ((lrAct W v).1, (lrAct W v).1 + (lrAct W v).2)

theorem lrAct_append (U W : List Bool) (v : ℕ × ℕ) :
    lrAct (U ++ W) v = lrAct U (lrAct W v) := by
  induction U with
  | nil => rfl
  | cons x U ih => cases x <;> simp only [List.cons_append, lrAct, ih]

theorem lrAct_rep_true (k : ℕ) (v : ℕ × ℕ) :
    lrAct (List.replicate k true) v = (v.1 + k * v.2, v.2) := by
  induction k with
  | zero => simp [lrAct]
  | succ k ih =>
    rw [List.replicate_succ, lrAct, ih]
    simp only [Prod.mk.injEq, and_true]
    ring

theorem lrAct_rep_false (k : ℕ) (v : ℕ × ℕ) :
    lrAct (List.replicate k false) v = (v.1, v.2 + k * v.1) := by
  induction k with
  | zero => simp [lrAct]
  | succ k ih =>
    rw [List.replicate_succ, lrAct, ih]
    simp only [Prod.mk.injEq, true_and]
    ring

theorem lrAct_pos (W : List Bool) (v : ℕ × ℕ) (h1 : 0 < v.1) (h2 : 0 < v.2) :
    0 < (lrAct W v).1 ∧ 0 < (lrAct W v).2 := by
  induction W with
  | nil => exact ⟨h1, h2⟩
  | cons x W ih =>
    cases x <;> simp only [lrAct] <;> omega

/-- Prefixing an `R`/`L` word keeps `Big k` (`k ≥ 1`). -/
theorem big_lrAct (k : ℕ) (hk : 1 ≤ k) (U : List Bool) (v : ℕ × ℕ) (h : Big k v.1 v.2) :
    Big k (lrAct U v).1 (lrAct U v).2 := by
  induction U with
  | nil => exact h
  | cons x U ih =>
    cases x
    · exact big_L k _ _ hk ih
    · exact big_R k _ _ ih

/-- The transcriber reading: the image of a positive pair under an `R`/`L` word with a run of
`k ≥ 1` equal letters has a partial quotient at least `k`. -/
theorem big_run (k : ℕ) (hk : 1 ≤ k) (U W : List Bool) (b : Bool) (v : ℕ × ℕ) (h1 : 0 < v.1)
    (h2 : 0 < v.2) : Big k (lrAct (U ++ List.replicate k b ++ W) v).1
      (lrAct (U ++ List.replicate k b ++ W) v).2 := by
  rw [List.append_assoc, lrAct_append, lrAct_append]
  apply big_lrAct k hk
  obtain ⟨p1, p2⟩ := lrAct_pos W v h1 h2
  cases b
  · rw [lrAct_rep_false]
    exact big_rep_false k _ _ hk p1
  · rw [lrAct_rep_true]
    exact big_rep_true k _ _ p2

/-- The `R`/`L` word acts on pairs as its matrix: the first column of `lrMat W * [[x, *], [y, *]]`
is `lrAct W (x, y)`. -/
theorem lrAct_mat (W : List Bool) (x y : ℕ) :
    (lrMat W).q * x + (lrMat W).b * y = ((lrAct W (x, y)).1 : ℤ) ∧
      (lrMat W).a * x + (lrMat W).s * y = ((lrAct W (x, y)).2 : ℤ) := by
  induction W with
  | nil => simp [lrMat, matI, lrAct]
  | cons c W ih =>
    obtain ⟨h1, h2⟩ := ih
    cases c
    · simp only [lrMat, Bool.false_eq_true, ↓reduceIte, mul, matL, lrAct]
      push_cast
      exact ⟨by linear_combination h1, by linear_combination h1 + h2⟩
    · simp only [lrMat, ↓reduceIte, mul, matR, lrAct]
      push_cast
      exact ⟨by linear_combination h1 + h2, by linear_combination h2⟩

/-- `l` contains `k` equal consecutive letters. -/
def hasRun (k : ℕ) : List Bool → Bool
  | [] => false
  | x :: l => (List.replicate k x).isPrefixOf (x :: l) || hasRun k l

theorem hasRun_spec (k : ℕ) (l : List Bool) (h : hasRun k l = true) :
    ∃ U W b, l = U ++ List.replicate k b ++ W := by
  induction l with
  | nil => simp [hasRun] at h
  | cons x l ih =>
    rw [hasRun, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨W, hW⟩ := (List.isPrefixOf_iff_prefix.mp h)
      exact ⟨[], W, x, by simp [hW]⟩
    · obtain ⟨U, W, b, rfl⟩ := ih h
      exact ⟨x :: U, W, b, by simp⟩

end ZarembaSeven
