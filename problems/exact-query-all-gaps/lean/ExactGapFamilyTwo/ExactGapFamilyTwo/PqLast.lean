import ExactGapFamilyTwo.ESplit

/-!
# The query of `{p, q}` last: the row `k = 0` reduced to the variables of `C`

The row `ESD_0(m)` has one accepting point relative to `x_r` (every sign equal to `x_r`). If the
variables of `C` alone are decided from the degree-two kernel with `m - 2` queries (the test
`fC`: `x_r s_C = m`), one more query, half on `p` and half on `q`, decides `f`: the factor
`(x_p y_p + x_q y_q) / 2` vanishes between the accepting point and every point that passes `fC`
and fails `f` (the promise leaves `y_p + y_q = 0` there). The support of the kernel is kept by every
step, since the diagonal is invariant under queries of signs.

* `Solv.pqLast`: the query of `{p, q}` appended at the end.
* `BaseAC`, `BaseACAll`: the row `k = 0` on the variables of `C` alone, `m - 2` queries.
* `esd0_of_AC`: `BaseACAll m a → BaseESDAll 0 m a` for `m ≥ 2`.
* `esd0_one_of_AC`: the first lemma of `statement_of_ESD_ge_seven` (`ESD0_1`) from the base `ESD_0(3)` and `AC(m)`,
  `m ≥ 4`.

`BaseAC` is the subject of the implications here, not a premise of `Statement`;
`baseAC_witness` is a regression guard on one fixed degenerate instance.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

variable {X ι : Type}

/-- A Gram kernel vanishes on the row and the column of a point where its diagonal vanishes. -/
theorem IsGram.eq_zero_of_diag {K : X → X → ℝ} (hK : IsGram K) {x y : X}
    (h : K x x = 0 ∨ K y y = 0) : K x y = 0 := by
  obtain ⟨W, _, v, hv⟩ := hK
  have hz : ∀ z, K z z = 0 → ∀ w, v z w = 0 := by
    intro z hz w
    rw [hv] at hz
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      (fun w _ => mul_self_nonneg (v z w))).1 hz w (Finset.mem_univ w))
  rw [hv]
  rcases h with h | h
  · simp [hz x h]
  · simp [hz y h]

theorem sgn_mul_self {χ : X → ι → ℝ} (hχ : IsSign χ) (x : X) (i : Option ι) :
    sgn χ x i * sgn χ x i = 1 := by
  cases i with
  | none => simp [sgn]
  | some l => exact hχ.sq x l

variable [Fintype ι]

/-- **The query of `{p, q}` last.** A kernel that decides `f'` with `T` queries decides `f` with
`T + 1`, when every pair of points that `f` separates and `f'` does not is off the support or
has `x_p y_p + x_q y_q = 0`. -/
theorem Solv.pqLast {χ : X → ι → ℝ} (hχ : IsSign χ) {f f' : X → Bool} {p q : ι} (hpq : p ≠ q) :
    ∀ {T : ℕ} {K : X → X → ℝ}, Solv χ f' T K →
      (∀ x y, f x ≠ f y → f' x = f' y →
        K x x = 0 ∨ K y y = 0 ∨ χ x p * χ y p + χ x q * χ y q = 0) →
      Solv χ f (T + 1) K
  | 0, K, ⟨hG, hsep⟩, hH => by
    classical
    let w : ι → ℝ := fun l => (if l = p then 1 / 2 else 0) + (if l = q then 1 / 2 else 0)
    have hw : ∀ l, 0 ≤ w l := fun l => by
      simp only [w]
      split_ifs <;> norm_num
    have hsw : ∀ a : ι → ℝ, ∑ l, a l * w l = (a p + a q) / 2 := by
      intro a
      simp only [w, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      ring
    let M : Option ι → X → X → ℝ := fun i => match i with
      | none => fun _ _ => 0
      | some l => fun x y => w l * K x y
    have hMg : ∀ i, IsGram (M i) := fun i => by
      cases i with
      | none => exact isGram_zero
      | some l => exact hG.smul (hw l)
    have hMs : ∀ (a : ι → ℝ) x y, (∑ i, sgn χ x i * sgn χ y i * M i x y) =
        χ x p * χ y p * K x y / 2 + χ x q * χ y q * K x y / 2 := by
      intro a x y
      rw [Fintype.sum_option]
      have e2 := hsw fun l => χ x l * χ y l * K x y
      simp only [M, sgn, mul_zero, zero_add]
      rw [show (∑ l, χ x l * χ y l * (w l * K x y)) =
          ∑ l, χ x l * χ y l * K x y * w l from
        Finset.sum_congr rfl fun l _ => by ring, e2]
      ring
    refine ⟨M, hMg, fun x y => ?_, isGram_sum Finset.univ
      (fun i x y => sgn χ x i * sgn χ y i * M i x y) fun i _ => (hMg i).congr fun x => sgn χ x i,
      fun x y hxy => ?_⟩
    · rw [Fintype.sum_option]
      have e := hsw fun _ => K x y
      simp only [M, zero_add]
      rw [show (∑ l, w l * K x y) = ∑ l, K x y * w l from
        Finset.sum_congr rfl fun l _ => mul_comm _ _, e]
      ring
    · change (∑ i, sgn χ x i * sgn χ y i * M i x y) = 0
      rw [hMs (fun _ => 0) x y]
      by_cases h' : f' x = f' y
      · rcases hH x y hxy h' with h | h | h
        · rw [hG.eq_zero_of_diag (Or.inl h)]
          ring
        · rw [hG.eq_zero_of_diag (Or.inr h)]
          ring
        · linear_combination K x y / 2 * h
      · rw [hsep x y h']
        ring
  | T + 1, K, ⟨M, hM, hK, hT⟩, hH => by
    refine ⟨M, hM, hK, Solv.pqLast hχ hpq hT ?_⟩
    have hd : ∀ z, (∑ i, sgn χ z i * sgn χ z i * M i z z) = K z z := by
      intro z
      rw [hK]
      exact Finset.sum_congr rfl fun i _ => by rw [sgn_mul_self hχ, one_mul]
    intro x y hxy h'
    simp only [hd]
    exact hH x y hxy h'

/-- The test of the variables of `C` alone: every sign of `C` equals the reference sign. -/
noncomputable def fC (χ : X → ι → ℝ) (C : Finset ι) (r : ι) (m : ℕ) : X → Bool :=
  fun x => decide (χ x r * sA χ C x = (m : ℝ))

/-- **The row `k = 0` on the variables of `C` alone** (`AC(m)`): on every set `C` of `m`
variables and every reference `r ∉ C` there are `α, β ≥ 0`, `α + β = 1`, such that the
degree-two kernel of `ESD_0(m)` decides `fC` with `m - 2` queries. -/
def BaseAC (χ : X → ι → ℝ) (m : ℕ) (a : ℝ) : Prop :=
  ∀ (C : Finset ι) (r : ι) (g : X → ℝ), C.card = m → r ∉ C →
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧ Solv χ (fC χ C r m) (m - 2) fun x y =>
      g x * g y * (a * (χ x r * χ y r) + sA χ C x * sA χ C y) *
        (α * (χ x r * χ y r) + β / (m : ℝ) ^ 2 * (sA χ C x * sA χ C y))

/-- `AC(m)` in every model of signs. -/
def BaseACAll (m : ℕ) (a : ℝ) : Prop :=
  ∀ (X ι : Type) [Fintype ι] (χ : X → ι → ℝ), IsSign χ → BaseAC χ m a

omit [Fintype ι] in
/-- On the support, a point accepted by `f` and a point that passes `fC` and fails `f` have
`x_p y_p + x_q y_q = 0`. -/
theorem pq_zero_of_fC {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {m : ℕ}
    {C : Finset ι} {p q r : ι} {g : X → ℝ} (hC : C.card = m)
    (hprom : ∀ x, g x ≠ 0 → χ x p = χ x r ∨ χ x q = χ x r)
    (hf : ∀ x, g x ≠ 0 → (f x = true ↔
      χ x r * (χ x p + χ x q + sA χ C x) = (m : ℝ) + 2 - 2 * ((0 : ℕ) : ℝ)))
    {x y : X} (gx : g x ≠ 0) (gy : g y ≠ 0) (fx : f x = true) (fy : f y = false)
    (h' : fC χ C r m x = fC χ C r m y) : χ x p * χ y p + χ x q * χ y q = 0 := by
  have hx := (hf x gx).1 fx
  simp only [Nat.cast_zero, mul_zero, sub_zero] at hx
  have b1 := ref_mul_le hχ x r p
  have b2 := ref_mul_le hχ x r q
  have b3 := ref_sA_le hχ C r x
  rw [hC] at b3
  have ex : χ x r * χ x p + χ x r * χ x q + χ x r * sA χ C x = (m : ℝ) + 2 := by
    rw [← hx]
    ring
  have hxp : χ x p = χ x r := eq_of_ref_mul hχ (by linarith)
  have hxq : χ x q = χ x r := eq_of_ref_mul hχ (by linarith)
  have hxC : χ x r * sA χ C x = m := by linarith
  have hyC : χ y r * sA χ C y = m := by
    have h1 : fC χ C r m x = true := decide_eq_true hxC
    rw [h'] at h1
    exact of_decide_eq_true h1
  have hny : ¬ (χ y r * (χ y p + χ y q + sA χ C y) = (m : ℝ) + 2 - 2 * ((0 : ℕ) : ℝ)) := by
    intro h
    have := (hf y gy).2 h
    rw [fy] at this
    exact Bool.false_ne_true this
  simp only [Nat.cast_zero, mul_zero, sub_zero] at hny
  have hs : χ y p + χ y q = 0 := by
    have ey : χ y r * (χ y p + χ y q + sA χ C y) =
        χ y r * χ y p + χ y r * χ y q + m := by
      rw [← hyC]
      ring
    rw [ey] at hny
    rcases hprom y gy with e | e
    · rw [e] at hny ⊢
      rcases hχ y q with h1 | h1 <;> rcases hχ y r with h2 | h2 <;> simp only [h1, h2] at hny ⊢ <;>
        first | (exfalso; apply hny; linarith) | norm_num
    · rw [e] at hny ⊢
      rcases hχ y p with h1 | h1 <;> rcases hχ y r with h2 | h2 <;> simp only [h1, h2] at hny ⊢ <;>
        first | (exfalso; apply hny; linarith) | norm_num
  rw [hxp, hxq, ← mul_add, hs, mul_zero]

/-- **`ESD_0(m)` from the variables of `C` alone**: the query of `{p, q}` is the last one. -/
theorem esd0_of_AC {m : ℕ} (hm : 2 ≤ m) {a : ℝ} (h : BaseACAll m a) : BaseESDAll 0 m a := by
  intro X ι _ χ f hχ
  unfold BaseESD
  intro C p q r g hC hp hq hr hpq hrp hrq hprom hf
  obtain ⟨α, β, hα, hβ, hab, hS⟩ := h X ι χ hχ C r g hC hr
  refine ⟨α, β, hα, hβ, hab, ?_⟩
  rw [show m - 0 - 1 = m - 2 + 1 by omega]
  refine hS.pqLast hχ hpq ?_
  intro x y hxy h'
  by_cases gx : g x = 0
  · left
    simp [gx]
  by_cases gy : g y = 0
  · right; left
    simp [gy]
  right; right
  cases hfx : f x <;> cases hfy : f y <;> rw [hfx, hfy] at hxy
  · exact absurd rfl hxy
  · rw [add_comm, mul_comm (χ x p), mul_comm (χ x q), add_comm]
    exact pq_zero_of_fC hχ hC hprom hf gy gx hfy hfx h'.symm
  · exact pq_zero_of_fC hχ hC hprom hf gx gy hfx hfy h'
  · exact absurd rfl hxy

/-- **`ESD0_1` from the base `ESD_0(3)` and `AC(m)` for `m ≥ 4`** (the first lemma of `statement_of_ESD_ge_seven`). -/
theorem esd0_one_of_AC (h3 : BaseESDAll 0 3 1) (h : ∀ m, 4 ≤ m → BaseACAll m 1) :
    ∀ m, 3 ≤ m → BaseESDAll 0 m 1 := by
  intro m hm
  rcases (by omega : m = 3 ∨ 4 ≤ m) with rfl | h4
  · exact h3
  · exact esd0_of_AC (by omega) (h m h4)

/-- Regression guard (satisfiability witness of the hypothesis `BaseAC` of `esd0_of_AC` on one
fixed degenerate model: one point, four variables, `m = 3`, `a = 1`). -/
theorem baseAC_witness : BaseAC (fun (_ : Unit) (_ : Fin 4) => (1 : ℝ)) 3 1 :=
  fun C r g _ _ => ⟨1, 0, zero_le_one, le_rfl, by norm_num,
    solv_of_const (fun _ _ => rfl) _
      (isGram_ESD (c := 0 / ((3 : ℕ) : ℝ) ^ 2) (fun (_ : Unit) (_ : Fin 4) => (1 : ℝ)) C r g
        zero_le_one zero_le_one (by norm_num))⟩

end ExactGapFamilyTwo
