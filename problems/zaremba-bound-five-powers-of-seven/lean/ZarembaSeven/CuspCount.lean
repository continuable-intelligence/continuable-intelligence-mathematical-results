import ZarembaSeven.Words

set_option autoImplicit false

namespace ZarembaSeven

open Finset Filter

/-! The cusp of the projective line over `ℤ / 7 ^ k` against twisted counts at level one.

`S T` is a finite set of objects whose columns `col x = (q, p)` have `1 ≤ q ≤ T`, `S T₁` is the
part of `S T₂` with `q ≤ T₁`, and at most `M (T + 2)` objects have the denominator `T + 1`
(`ColumnFamily`); the words `X` of a class with `den X ≤ T` and their columns `(den X, num X)`
are one instance, with `M = 2`. The points of `P¹ (ℤ / 7 ^ k)` are the classes of the primitive
vectors (`primVec k`: one coordinate is a unit) under the units, `φ (7 ^ k)` vectors each; so a
function on `P¹ (ℤ / 7 ^ k)` is a unit-invariant function on `primVec k`, and its mean
and its normalized `L²` norm are those over `primVec k`. A real function is a complex one, so the
real form of a bound below follows from the complex form.

`LevelOneBound S β σ C T₁`: for every level `k ≥ 1`, every bound `T ≥ 7 ^ k` with `T ≥ T₁` and
every such function `f` of mean zero, `|∑_{x ∈ S T} f (col x)| ≤ C T ^ (β - σ) ‖f‖₂`; the modulus
is at most the bound (level one), the range in which a count at `den = 7 ^ k` is read.
`CountLowerBound S c₀ β T₀`: `c₀ T ^ β ≤ #(S T)` for every `T ≥ T₀`.

The law: no denominator `q` with `j 7 ^ k < q < (j + 1) 7 ^ k` lies on the cusp `(0 : 1)`. For the
cusp function `f_k = [v.1 = 0] - m_k`, with `m_k` the share of the cusp among the primitive
vectors, the twisted sum over the window of denominators `(j 7 ^ k, (j + 1) 7 ^ k - 1]` is exactly
`-m_k` times the count of the window (`sum_window`), while `‖f_k‖₂ ^ 2 = (1 - m_k) m_k ≤ m_k`
(`cuspFun_sq_sum`, `cuspFun_norm_le`) and `m_k ≥ 6 / 7 ^ (k + 1)` (`cuspShare_ge`). So the bound
at both ends of the window bounds the count of the window by
`2 |C| (7 ^ (k + 1)) ^ max (β - σ) 0 (7 ^ (k + 1)) ^ (1 / 2)` (`window_count_le`). The six windows
between `7 ^ k` and `7 ^ (k + 1)` and the six denominators `j 7 ^ k`, each with at most
`M (j 7 ^ k + 1)` objects (`jump_le`), give the step from `7 ^ k - 1` to `7 ^ (k + 1) - 1`
(`level_step`), and the steps sum to `#(S (7 ^ K - 1)) = O (7 ^ (K ρ))` with
`ρ = max (β - σ + 1 / 2) 1`. Against the count at the exponent `β` this forces `σ ≤ 1 / 2` or
`β ≤ 1` (`level_one_sigma_le`).

No decide site. -/

instance pow_seven_neZero (k : ℕ) : NeZero (7 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩

open scoped Classical in
/-- The primitive vectors of `(ℤ / 7 ^ k) ^ 2`: one coordinate is a unit. -/
noncomputable def primVec (k : ℕ) : Finset (ZMod (7 ^ k) × ZMod (7 ^ k)) :=
  univ.filter fun v => IsUnit v.1 ∨ IsUnit v.2

/-- A function on `(ℤ / 7 ^ k) ^ 2` constant on the classes under the units; on the primitive
vectors, a function on `P¹ (ℤ / 7 ^ k)`. -/
def UnitInvariant (k : ℕ) (f : ZMod (7 ^ k) × ZMod (7 ^ k) → ℝ) : Prop :=
  ∀ (u : (ZMod (7 ^ k))ˣ) (v : ZMod (7 ^ k) × ZMod (7 ^ k)),
    f ((u : ZMod (7 ^ k)) * v.1, (u : ZMod (7 ^ k)) * v.2) = f v

/-- The primitive vectors on the cusp `(0 : 1)`. -/
noncomputable def cuspVec (k : ℕ) : Finset (ZMod (7 ^ k) × ZMod (7 ^ k)) :=
  (primVec k).filter fun v => v.1 = 0

/-- The share of the cusp among the primitive vectors. -/
noncomputable def cuspShare (k : ℕ) : ℝ := ((cuspVec k).card : ℝ) / (primVec k).card

/-- The cusp function: the indicator of the cusp minus its share. -/
noncomputable def cuspFun (k : ℕ) (v : ZMod (7 ^ k) × ZMod (7 ^ k)) : ℝ :=
  (if v.1 = 0 then 1 else 0) - cuspShare k

theorem card_cuspVec_ge (k : ℕ) (hk : 1 ≤ k) : 6 * 7 ^ (k - 1) ≤ (cuspVec k).card := by
  have h1 : (univ : Finset (ZMod (7 ^ k))ˣ).card ≤ (cuspVec k).card := by
    refine card_le_card_of_injOn (fun u => ((0 : ZMod (7 ^ k)), (u : ZMod (7 ^ k)))) ?_ ?_
    · intro u _
      unfold cuspVec primVec
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, Or.inr u.isUnit⟩, rfl⟩
    · intro u _ w _ h
      exact Units.ext (congrArg Prod.snd h)
  have h2 : (univ : Finset (ZMod (7 ^ k))ˣ).card = 6 * 7 ^ (k - 1) := by
    have h6 : (7 : ℕ) - 1 = 6 := rfl
    rw [card_univ, ZMod.card_units_eq_totient, Nat.totient_prime_pow (by norm_num) (by omega),
      h6, mul_comm]
  omega

theorem card_primVec_le (k : ℕ) : (primVec k).card ≤ 7 ^ k * 7 ^ k := by
  unfold primVec
  refine (card_filter_le _ _).trans ?_
  rw [card_univ, Fintype.card_prod, ZMod.card]

theorem primVec_card_pos (k : ℕ) : 0 < (primVec k).card := by
  refine card_pos.2 ⟨(0, 1), ?_⟩
  unfold primVec
  exact mem_filter.2 ⟨mem_univ _, Or.inr isUnit_one⟩

theorem cuspShare_nonneg (k : ℕ) : 0 ≤ cuspShare k := by
  unfold cuspShare
  positivity

/-- The share of the cusp is at least `6 / 7 ^ (k + 1)`. -/
theorem cuspShare_ge (k : ℕ) (hk : 1 ≤ k) : 6 / (7 : ℝ) ^ (k + 1) ≤ cuspShare k := by
  have hc := card_cuspVec_ge k hk
  have hn := card_primVec_le k
  have hn0 : (0 : ℝ) < (primVec k).card := by exact_mod_cast primVec_card_pos k
  unfold cuspShare
  rw [div_le_div_iff₀ (by positivity) hn0]
  have key : 6 * (primVec k).card ≤ (cuspVec k).card * 7 ^ (k + 1) := by
    calc 6 * (primVec k).card ≤ 6 * (7 ^ k * 7 ^ k) := Nat.mul_le_mul_left _ hn
      _ = 6 * 7 ^ (k - 1) * 7 ^ (k + 1) := by
          rw [mul_assoc, ← pow_add, ← pow_add, show k - 1 + (k + 1) = k + k by omega]
      _ ≤ (cuspVec k).card * 7 ^ (k + 1) := Nat.mul_le_mul_right _ hc
  exact_mod_cast key

theorem cuspFun_unitInvariant (k : ℕ) : UnitInvariant k (cuspFun k) := by
  intro u v
  have h : (u : ZMod (7 ^ k)) * v.1 = 0 ↔ v.1 = 0 := Units.mul_right_eq_zero u
  simp only [cuspFun, h]

/-- The cusp function has mean zero over the primitive vectors. -/
theorem cuspFun_sum (k : ℕ) : ∑ v ∈ primVec k, cuspFun k v = 0 := by
  have hn0 : ((primVec k).card : ℝ) ≠ 0 := by exact_mod_cast (primVec_card_pos k).ne'
  have hm : ((primVec k).card : ℝ) * cuspShare k = (cuspVec k).card := by
    rw [cuspShare, mul_div_assoc', mul_div_cancel_left₀ _ hn0]
  simp only [cuspFun, sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul, hm]
  exact sub_self _

theorem cuspFun_sq (k : ℕ) (v : ZMod (7 ^ k) × ZMod (7 ^ k)) :
    cuspFun k v ^ 2 =
      (1 - cuspShare k) * (if v.1 = 0 then 1 else 0) - cuspShare k * cuspFun k v := by
  unfold cuspFun
  split_ifs <;> ring

theorem cuspFun_sq_sum (k : ℕ) :
    ∑ v ∈ primVec k, cuspFun k v ^ 2 = (1 - cuspShare k) * (cuspVec k).card := by
  simp only [cuspFun_sq, sum_sub_distrib, ← mul_sum, cuspFun_sum, mul_zero, sub_zero, sum_boole]
  rfl

/-- The normalized `L²` norm square of the cusp function is at most the share of the cusp. -/
theorem cuspFun_norm_le (k : ℕ) :
    (∑ v ∈ primVec k, cuspFun k v ^ 2) / (primVec k).card ≤ cuspShare k := by
  rw [cuspFun_sq_sum, mul_div_assoc]
  have h : ((cuspVec k).card : ℝ) / (primVec k).card = cuspShare k := rfl
  rw [h]
  exact mul_le_of_le_one_left (cuspShare_nonneg k) (by linarith [cuspShare_nonneg k])

/-- A family ordered by the denominator of its columns: `S T` holds objects whose column
`col x = (q, p)` has `1 ≤ q ≤ T`, `S T₁` is the part of `S T₂` with `q ≤ T₁`, and at most
`M (T + 2)` objects have the denominator `T + 1` (for words and their columns `(den, num)`:
`M = 2`, two words per column; for a set of columns with `p ≤ q`: `M = 1`, `columns_jump`). -/
structure ColumnFamily {α : Type*} (S : ℕ → Finset α) (col : α → ℕ × ℕ) (M : ℕ) : Prop where
  col_le : ∀ T, ∀ x ∈ S T, 1 ≤ (col x).1 ∧ (col x).1 ≤ T
  trunc : ∀ T₁ T₂, T₁ ≤ T₂ → S T₁ = (S T₂).filter fun x => (col x).1 ≤ T₁
  jump : ∀ T, ((S (T + 1)).filter fun x => ¬ (col x).1 ≤ T).card ≤ M * (T + 2)

/-- The twisted count bound at level one, at the exponent `β` with the saving `σ`: for every level
`k ≥ 1`, every bound `T ≥ 7 ^ k` with `T ≥ T₁` and every function on `P¹ (ℤ / 7 ^ k)` of mean zero,
the sum over `S T` of its values at the columns reduced modulo `7 ^ k` is at most `C T ^ (β - σ)`
times the normalized `L²` norm. -/
def LevelOneBound {α : Type*} (S : ℕ → Finset α) (col : α → ℕ × ℕ) (β σ C : ℝ) (T₁ : ℕ) :
    Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ T : ℕ, 7 ^ k ≤ T → T₁ ≤ T →
    ∀ f : ZMod (7 ^ k) × ZMod (7 ^ k) → ℝ, UnitInvariant k f → ∑ v ∈ primVec k, f v = 0 →
      |∑ x ∈ S T, f (((col x).1 : ZMod (7 ^ k)), ((col x).2 : ZMod (7 ^ k)))| ≤
        C * (T : ℝ) ^ (β - σ) * Real.sqrt ((∑ v ∈ primVec k, f v ^ 2) / (primVec k).card)

/-- The count at the exponent `β`: at least `c₀ T ^ β` objects in `S T` for every `T ≥ T₀`. -/
def CountLowerBound {α : Type*} (S : ℕ → Finset α) (c₀ β : ℝ) (T₀ : ℕ) : Prop :=
  ∀ T : ℕ, T₀ ≤ T → c₀ * (T : ℝ) ^ β ≤ (S T).card

/-- A set of distinct columns `(q, p)` with `p ≤ q` has at most `T + 2` columns of denominator
`T + 1`. -/
theorem columns_jump (S : ℕ → Finset (ℕ × ℕ)) (hcol : ∀ T, ∀ x ∈ S T, x.1 ≤ T ∧ x.2 ≤ x.1)
    (T : ℕ) : ((S (T + 1)).filter fun x => ¬ x.1 ≤ T).card ≤ 1 * (T + 2) := by
  rw [one_mul]
  calc ((S (T + 1)).filter fun x => ¬ x.1 ≤ T).card ≤ (range (T + 2)).card := by
        refine card_le_card_of_injOn (fun x => x.2) ?_ ?_
        · intro x hx
          have hx' := mem_filter.1 hx
          have h := hcol _ x hx'.1
          exact mem_range.2 (show x.2 < T + 2 by omega)
        · intro x hx y hy hxy
          have hx' := mem_filter.1 hx
          have hy' := mem_filter.1 hy
          have cx := hcol _ x hx'.1
          have cy := hcol _ y hy'.1
          exact Prod.ext (by omega) hxy
    _ = T + 2 := card_range _

/-- A denominator strictly between two consecutive multiples of `7 ^ k` is not on the cusp. -/
theorem window_ne_zero {k j q : ℕ} (h1 : j * 7 ^ k < q) (h2 : q < (j + 1) * 7 ^ k) :
    (q : ZMod (7 ^ k)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  rintro ⟨t, rfl⟩
  have ha : j < t := by
    have h : 7 ^ k * j < 7 ^ k * t := by rw [mul_comm]; exact h1
    exact Nat.lt_of_mul_lt_mul_left h
  have hb : t < j + 1 := by
    have h : 7 ^ k * t < 7 ^ k * (j + 1) := by rw [mul_comm (7 ^ k) (j + 1)]; exact h2
    exact Nat.lt_of_mul_lt_mul_left h
  omega

/-- Over a window of denominators off the cusp the twisted sum of the cusp function drops by the
share of the cusp times the count of the window. -/
theorem sum_window {α : Type*} (S : ℕ → Finset α) (col : α → ℕ × ℕ) {M : ℕ}
    (hF : ColumnFamily S col M) {T₁ T₂ k : ℕ} (h12 : T₁ ≤ T₂)
    (hw : ∀ x ∈ S T₂, T₁ < (col x).1 → ((col x).1 : ZMod (7 ^ k)) ≠ 0) :
    ∑ x ∈ S T₂, cuspFun k (((col x).1 : ZMod (7 ^ k)), ((col x).2 : ZMod (7 ^ k))) =
      ∑ x ∈ S T₁, cuspFun k (((col x).1 : ZMod (7 ^ k)), ((col x).2 : ZMod (7 ^ k))) -
        cuspShare k * (((S T₂).card : ℝ) - (S T₁).card) := by
  have htr := hF.trunc T₁ T₂ h12
  have hcard : (S T₂).card =
      (S T₁).card + ((S T₂).filter fun x => ¬ (col x).1 ≤ T₁).card := by
    rw [htr, card_filter_add_card_filter_not]
  have h : ∀ x ∈ (S T₂).filter (fun x => ¬ (col x).1 ≤ T₁),
      cuspFun k (((col x).1 : ZMod (7 ^ k)), ((col x).2 : ZMod (7 ^ k))) = -cuspShare k := by
    intro x hx
    have hx' := mem_filter.1 hx
    have hne := hw x hx'.1 (by omega)
    simp [cuspFun, hne]
  rw [← sum_filter_add_sum_filter_not (S T₂) (fun x => (col x).1 ≤ T₁), ← htr, sum_congr rfl h,
    sum_const, nsmul_eq_mul, hcard]
  push_cast
  ring

/-- The count of one window between `j 7 ^ k` and `(j + 1) 7 ^ k - 1`, `1 ≤ j ≤ 6`, under the
twisted bound at level one. -/
theorem window_count_le {α : Type*} (S : ℕ → Finset α) (col : α → ℕ × ℕ) {M : ℕ}
    (hF : ColumnFamily S col M) {β σ C : ℝ} {T₁ : ℕ} (hgap : LevelOneBound S col β σ C T₁)
    (k j : ℕ) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hj6 : j ≤ 6) (hT : T₁ ≤ 7 ^ k) :
    ((S ((j + 1) * 7 ^ k - 1)).card : ℝ) ≤ (S (j * 7 ^ k)).card +
      2 * |C| * ((7 : ℝ) ^ (k + 1)) ^ max (β - σ) 0 * Real.sqrt ((7 : ℝ) ^ (k + 1)) := by
  have hP : 1 ≤ 7 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have e1 : (j + 1) * 7 ^ k = j * 7 ^ k + 7 ^ k := by ring
  have e7 : 7 ^ (k + 1) = 7 * 7 ^ k := by ring
  have hj7 : j * 7 ^ k ≤ 6 * 7 ^ k := Nat.mul_le_mul_right _ hj6
  have hA : 7 ^ k ≤ j * 7 ^ k := by
    calc 7 ^ k = 1 * 7 ^ k := (one_mul _).symm
      _ ≤ j * 7 ^ k := Nat.mul_le_mul_right _ hj1
  have hAB : j * 7 ^ k ≤ (j + 1) * 7 ^ k - 1 := by rw [e1]; omega
  have hB7 : (j + 1) * 7 ^ k - 1 ≤ 7 ^ (k + 1) := by rw [e1, e7]; omega
  have hA7 : j * 7 ^ k ≤ 7 ^ (k + 1) := by rw [e7]; omega
  have hw : ∀ x ∈ S ((j + 1) * 7 ^ k - 1), j * 7 ^ k < (col x).1 →
      ((col x).1 : ZMod (7 ^ k)) ≠ 0 := by
    intro x hx h
    have hx1 := (hF.col_le _ x hx).2
    exact window_ne_zero h (by rw [e1] at hx1 ⊢; omega)
  have hsum := sum_window S col hF hAB hw
  have hb1 := hgap k hk (j * 7 ^ k) hA (le_trans hT hA) (cuspFun k) (cuspFun_unitInvariant k)
    (cuspFun_sum k)
  have hb2 := hgap k hk ((j + 1) * 7 ^ k - 1) (hA.trans hAB) (le_trans hT (hA.trans hAB))
    (cuspFun k) (cuspFun_unitInvariant k) (cuspFun_sum k)
  have hmono : (S (j * 7 ^ k)).card ≤ (S ((j + 1) * 7 ^ k - 1)).card := by
    rw [hF.trunc _ _ hAB]
    exact card_filter_le _ _
  have hm0 := cuspShare_nonneg k
  have hm : 6 / (7 : ℝ) ^ (k + 1) ≤ cuspShare k := cuspShare_ge k hk
  have hmpos : 0 < cuspShare k := lt_of_lt_of_le (by positivity) hm
  have hmonoR : ((S (j * 7 ^ k)).card : ℝ) ≤ (S ((j + 1) * 7 ^ k - 1)).card := by
    exact_mod_cast hmono
  set N₁ : ℝ := ((S (j * 7 ^ k)).card : ℝ)
  set N₂ : ℝ := ((S ((j + 1) * 7 ^ k - 1)).card : ℝ)
  set m : ℝ := cuspShare k
  set s₁ : ℝ :=
    ∑ x ∈ S (j * 7 ^ k), cuspFun k (((col x).1 : ZMod (7 ^ k)), ((col x).2 : ZMod (7 ^ k)))
  set s₂ : ℝ := ∑ x ∈ S ((j + 1) * 7 ^ k - 1),
    cuspFun k (((col x).1 : ZMod (7 ^ k)), ((col x).2 : ZMod (7 ^ k)))
  set q : ℝ := (∑ v ∈ primVec k, cuspFun k v ^ 2) / (primVec k).card
  set B : ℝ := (7 : ℝ) ^ (k + 1) with hBdef
  set γ : ℝ := max (β - σ) 0
  have hD : 0 ≤ N₂ - N₁ := sub_nonneg.2 hmonoR
  have hq0 : 0 ≤ q := by positivity
  have hqm : q ≤ m := cuspFun_norm_le k
  have hsq0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hB0 : 0 < B := by positivity
  have hXB : ∀ T : ℕ, 1 ≤ T → T ≤ 7 ^ (k + 1) → (T : ℝ) ^ (β - σ) ≤ B ^ γ := by
    intro T h1 h2
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast h1
    have hT2 : (T : ℝ) ≤ B := by rw [hBdef]; exact_mod_cast h2
    calc (T : ℝ) ^ (β - σ) ≤ (T : ℝ) ^ γ := Real.rpow_le_rpow_of_exponent_le hT1 (le_max_left _ _)
      _ ≤ B ^ γ := Real.rpow_le_rpow (by linarith) hT2 (le_max_right _ _)
  have hCX : ∀ T : ℕ, 1 ≤ T → T ≤ 7 ^ (k + 1) →
      C * (T : ℝ) ^ (β - σ) * Real.sqrt q ≤ |C| * B ^ γ * Real.sqrt q := by
    intro T h1 h2
    have hX0 : 0 ≤ (T : ℝ) ^ (β - σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    apply mul_le_mul_of_nonneg_right _ hsq0
    calc C * (T : ℝ) ^ (β - σ) ≤ |C| * (T : ℝ) ^ (β - σ) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hX0
      _ ≤ |C| * B ^ γ := mul_le_mul_of_nonneg_left (hXB T h1 h2) (abs_nonneg C)
  have hc1 := hCX (j * 7 ^ k) (hP.trans hA) hA7
  have hc2 := hCX ((j + 1) * 7 ^ k - 1) (hP.trans (hA.trans hAB)) hB7
  have hmD : m * (N₂ - N₁) ≤ 2 * |C| * B ^ γ * Real.sqrt q := by
    have e : m * (N₂ - N₁) = s₁ - s₂ := by rw [hsum]; ring
    rw [e]
    have t1 := le_abs_self s₁
    have t2 := neg_abs_le s₂
    linarith
  have hmD0 : 0 ≤ m * (N₂ - N₁) := mul_nonneg hm0 hD
  have h1 := mul_self_le_mul_self hmD0 hmD
  have e2 : 2 * |C| * B ^ γ * Real.sqrt q * (2 * |C| * B ^ γ * Real.sqrt q) =
      (2 * |C| * B ^ γ) * (2 * |C| * B ^ γ) * (Real.sqrt q * Real.sqrt q) := by ring
  rw [e2, Real.mul_self_sqrt hq0] at h1
  have h2 : m * (m * ((N₂ - N₁) * (N₂ - N₁))) ≤ m * ((2 * |C| * B ^ γ) * (2 * |C| * B ^ γ)) := by
    calc m * (m * ((N₂ - N₁) * (N₂ - N₁))) = m * (N₂ - N₁) * (m * (N₂ - N₁)) := by ring
      _ ≤ (2 * |C| * B ^ γ) * (2 * |C| * B ^ γ) * q := h1
      _ ≤ (2 * |C| * B ^ γ) * (2 * |C| * B ^ γ) * m :=
          mul_le_mul_of_nonneg_left hqm (mul_self_nonneg _)
      _ = m * ((2 * |C| * B ^ γ) * (2 * |C| * B ^ γ)) := by ring
  have h3 : m * ((N₂ - N₁) * (N₂ - N₁)) ≤ (2 * |C| * B ^ γ) * (2 * |C| * B ^ γ) :=
    le_of_mul_le_mul_left h2 hmpos
  have h4 : (N₂ - N₁) * (N₂ - N₁) ≤
      (2 * |C| * B ^ γ * Real.sqrt B) * (2 * |C| * B ^ γ * Real.sqrt B) := by
    have e3 : (2 * |C| * B ^ γ * Real.sqrt B) * (2 * |C| * B ^ γ * Real.sqrt B) =
        (2 * |C| * B ^ γ) * (2 * |C| * B ^ γ) * B := by
      rw [show (2 * |C| * B ^ γ * Real.sqrt B) * (2 * |C| * B ^ γ * Real.sqrt B) =
        (2 * |C| * B ^ γ) * (2 * |C| * B ^ γ) * (Real.sqrt B * Real.sqrt B) by ring,
        Real.mul_self_sqrt hB0.le]
    rw [e3]
    have h6 : 6 / B * ((N₂ - N₁) * (N₂ - N₁)) ≤ (2 * |C| * B ^ γ) * (2 * |C| * B ^ γ) :=
      (mul_le_mul_of_nonneg_right hm (mul_self_nonneg _)).trans h3
    rw [div_mul_eq_mul_div, div_le_iff₀ hB0] at h6
    nlinarith [mul_self_nonneg (N₂ - N₁), mul_self_nonneg (2 * |C| * B ^ γ)]
  have hR0 : 0 ≤ 2 * |C| * B ^ γ * Real.sqrt B := by positivity
  have h5 := (mul_self_le_mul_self_iff hD hR0).2 h4
  linarith

/-- One denominator adds at most `M (T + 2)` objects. -/
theorem jump_le {α : Type*} (S : ℕ → Finset α) (col : α → ℕ × ℕ) {M : ℕ}
    (hF : ColumnFamily S col M) (T : ℕ) :
    ((S (T + 1)).card : ℝ) ≤ (S T).card + M * ((T : ℝ) + 2) := by
  have htr := hF.trunc T (T + 1) (Nat.le_succ T)
  have hcard : (S (T + 1)).card =
      (S T).card + ((S (T + 1)).filter fun x => ¬ (col x).1 ≤ T).card := by
    rw [htr, card_filter_add_card_filter_not]
  have hle : (((S (T + 1)).filter fun x => ¬ (col x).1 ≤ T).card : ℝ) ≤ M * ((T : ℝ) + 2) := by
    exact_mod_cast hF.jump T
  rw [hcard]
  push_cast
  linarith

/-- The step from `7 ^ k - 1` to `7 ^ (k + 1) - 1` under the twisted bound at level one. -/
theorem level_step {α : Type*} (S : ℕ → Finset α) (col : α → ℕ × ℕ) {M : ℕ}
    (hF : ColumnFamily S col M) {β σ C : ℝ} {T₁ : ℕ} (hgap : LevelOneBound S col β σ C T₁)
    (k : ℕ) (hk : 1 ≤ k) (hT : T₁ ≤ 7 ^ k) :
    ((S (7 ^ (k + 1) - 1)).card : ℝ) ≤ (S (7 ^ k - 1)).card +
      6 * (M * (7 : ℝ) ^ (k + 1) +
        2 * |C| * ((7 : ℝ) ^ (k + 1)) ^ max (β - σ) 0 * Real.sqrt ((7 : ℝ) ^ (k + 1))) := by
  have hP : 1 ≤ 7 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have e7 : 7 ^ (k + 1) = 7 * 7 ^ k := by ring
  have step : ∀ a b : ℕ, b = a + 1 → 1 ≤ a → a ≤ 6 →
      ((S (b * 7 ^ k - 1)).card : ℝ) ≤ (S (a * 7 ^ k - 1)).card +
        (M * (7 : ℝ) ^ (k + 1) +
          2 * |C| * ((7 : ℝ) ^ (k + 1)) ^ max (β - σ) 0 * Real.sqrt ((7 : ℝ) ^ (k + 1))) := by
    intro a b hb ha1 ha6
    subst hb
    have hA : 7 ^ k ≤ a * 7 ^ k := by
      calc 7 ^ k = 1 * 7 ^ k := (one_mul _).symm
        _ ≤ a * 7 ^ k := Nat.mul_le_mul_right _ ha1
    have ha7 : a * 7 ^ k ≤ 6 * 7 ^ k := Nat.mul_le_mul_right _ ha6
    have hj := jump_le S col hF (a * 7 ^ k - 1)
    have e : a * 7 ^ k - 1 + 1 = a * 7 ^ k := by omega
    rw [e] at hj
    have hw := window_count_le S col hF hgap k a hk ha1 ha6 hT
    have hc : (((a * 7 ^ k - 1 : ℕ) : ℝ) + 2) ≤ (7 : ℝ) ^ (k + 1) := by
      have h : a * 7 ^ k - 1 + 2 ≤ 7 ^ (k + 1) := by rw [e7]; omega
      exact_mod_cast h
    have hMc := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
    linarith
  have s1 := step 1 2 rfl le_rfl (by norm_num)
  have s2 := step 2 3 rfl (by norm_num) (by norm_num)
  have s3 := step 3 4 rfl (by norm_num) (by norm_num)
  have s4 := step 4 5 rfl (by norm_num) (by norm_num)
  have s5 := step 5 6 rfl (by norm_num) (by norm_num)
  have s6 := step 6 7 rfl (by norm_num) le_rfl
  rw [one_mul] at s1
  rw [← e7] at s6
  linarith

/-- `(7 ^ n) ^ y = (7 ^ y) ^ n` for a natural `n` and a real `y`. -/
theorem pow_rpow_seven (n : ℕ) (y : ℝ) : ((7 : ℝ) ^ n) ^ y = ((7 : ℝ) ^ y) ^ n := by
  have h7 : (0 : ℝ) ≤ 7 := by norm_num
  calc ((7 : ℝ) ^ n) ^ y = ((7 : ℝ) ^ (n : ℝ)) ^ y := by rw [Real.rpow_natCast]
    _ = (7 : ℝ) ^ ((n : ℝ) * y) := (Real.rpow_mul h7 _ _).symm
    _ = (7 : ℝ) ^ (y * (n : ℝ)) := by rw [mul_comm]
    _ = ((7 : ℝ) ^ y) ^ (n : ℝ) := Real.rpow_mul h7 _ _
    _ = ((7 : ℝ) ^ y) ^ n := Real.rpow_natCast _ _

/-- The twisted count bound at level one and the count at the same exponent force `σ ≤ 1 / 2` or
`β ≤ 1`: a bound with a saving `σ > 1 / 2`, uniform in the level, with the modulus at most the
bound, is incompatible with a count of exponent `β > 1`. -/
theorem level_one_sigma_le {α : Type*} (S : ℕ → Finset α) (col : α → ℕ × ℕ) {M : ℕ}
    (hF : ColumnFamily S col M) {β σ C c₀ : ℝ} {T₀ T₁ : ℕ}
    (hgap : LevelOneBound S col β σ C T₁) (hcount : CountLowerBound S c₀ β T₀) (hc₀ : 0 < c₀) :
    σ ≤ 1 / 2 ∨ β ≤ 1 := by
  by_contra hcon
  rw [not_or] at hcon
  have hσ : 1 / 2 < σ := not_le.mp hcon.1
  have hβ : 1 < β := not_le.mp hcon.2
  set γ : ℝ := max (β - σ) 0 with hγ
  set ρ : ℝ := max (β - σ + 1 / 2) 1 with hρ
  have hρ1 : 1 ≤ ρ := le_max_right _ _
  have hγρ : γ + 1 / 2 ≤ ρ := by
    have : γ ≤ ρ - 1 / 2 :=
      max_le (by linarith [le_max_left (β - σ + 1 / 2) 1]) (by linarith)
    linarith
  have hρβ : ρ < β := max_lt (by linarith) hβ
  set r : ℝ := (7 : ℝ) ^ ρ with hr
  set s : ℝ := (7 : ℝ) ^ β with hs
  have hr7 : 7 ≤ r := by
    calc (7 : ℝ) = 7 ^ (1 : ℝ) := (Real.rpow_one 7).symm
      _ ≤ 7 ^ ρ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hρ1
  have hrs : r < s := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hρβ
  have hr0 : 0 < r := by linarith
  have hE : ∀ k : ℕ, M * (7 : ℝ) ^ (k + 1) +
      2 * |C| * ((7 : ℝ) ^ (k + 1)) ^ γ * Real.sqrt ((7 : ℝ) ^ (k + 1)) ≤
        (M + 2 * |C|) * r ^ (k + 1) := by
    intro k
    have hB1 : (1 : ℝ) ≤ (7 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    have hB0 : (0 : ℝ) < (7 : ℝ) ^ (k + 1) := by positivity
    have hBr : ((7 : ℝ) ^ (k + 1)) ^ ρ = r ^ (k + 1) := pow_rpow_seven (k + 1) ρ
    have h1 : (7 : ℝ) ^ (k + 1) ≤ ((7 : ℝ) ^ (k + 1)) ^ ρ := by
      calc (7 : ℝ) ^ (k + 1) = ((7 : ℝ) ^ (k + 1)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((7 : ℝ) ^ (k + 1)) ^ ρ := Real.rpow_le_rpow_of_exponent_le hB1 hρ1
    have h2 : ((7 : ℝ) ^ (k + 1)) ^ γ * Real.sqrt ((7 : ℝ) ^ (k + 1)) ≤
        ((7 : ℝ) ^ (k + 1)) ^ ρ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB0]
      exact Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
    have hC0 : 0 ≤ 2 * |C| := by positivity
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    calc M * (7 : ℝ) ^ (k + 1) +
          2 * |C| * ((7 : ℝ) ^ (k + 1)) ^ γ * Real.sqrt ((7 : ℝ) ^ (k + 1))
        = M * (7 : ℝ) ^ (k + 1) +
            2 * |C| * (((7 : ℝ) ^ (k + 1)) ^ γ * Real.sqrt ((7 : ℝ) ^ (k + 1))) := by ring
      _ ≤ M * ((7 : ℝ) ^ (k + 1)) ^ ρ + 2 * |C| * ((7 : ℝ) ^ (k + 1)) ^ ρ := by
          have := mul_le_mul_of_nonneg_left h2 hC0
          have := mul_le_mul_of_nonneg_left h1 hM0
          linarith
      _ = (M + 2 * |C|) * r ^ (k + 1) := by rw [hBr]; ring
  have hgrow : ∀ k : ℕ, k + 1 ≤ 7 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  set k₀ : ℕ := T₁ + 1 with hk₀
  set K : ℝ := 6 * (M + 2 * |C|) with hK
  have hK0 : 0 ≤ K := by positivity
  have hstep : ∀ k : ℕ, k₀ ≤ k →
      ((S (7 ^ (k + 1) - 1)).card : ℝ) ≤ (S (7 ^ k - 1)).card + K * r ^ (k + 1) := by
    intro k hk
    have hk1 : 1 ≤ k := by omega
    have hT : T₁ ≤ 7 ^ k := by have := hgrow k; omega
    have h := level_step S col hF hgap k hk1 hT
    have := hE k
    have h6 := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 6)
    calc ((S (7 ^ (k + 1) - 1)).card : ℝ) ≤ (S (7 ^ k - 1)).card +
          6 * (M * (7 : ℝ) ^ (k + 1) +
            2 * |C| * ((7 : ℝ) ^ (k + 1)) ^ γ * Real.sqrt ((7 : ℝ) ^ (k + 1))) := h
      _ ≤ (S (7 ^ k - 1)).card + K * r ^ (k + 1) := by rw [hK]; linarith
  set N₀ : ℝ := ((S (7 ^ k₀ - 1)).card : ℝ) with hN₀
  have hN0 : 0 ≤ N₀ := Nat.cast_nonneg _
  have htel : ∀ n : ℕ, ((S (7 ^ (k₀ + n) - 1)).card : ℝ) ≤ N₀ + 2 * K * r ^ (k₀ + n) := by
    intro n
    induction n with
    | zero =>
      have : 0 ≤ 2 * K * r ^ (k₀ + 0) := by positivity
      simp only [add_zero] at this ⊢
      linarith
    | succ n ih =>
      have h := hstep (k₀ + n) (by omega)
      have hrr : 2 * r ^ (k₀ + n) ≤ r ^ (k₀ + n + 1) := by
        rw [pow_succ]
        have : 0 ≤ r ^ (k₀ + n) := by positivity
        nlinarith
      have h2 := mul_le_mul_of_nonneg_left hrr hK0
      rw [← add_assoc]
      nlinarith
  have hsr : 1 < s / r := by rw [one_lt_div hr0]; exact hrs
  set M : ℝ := 2 ^ β * (N₀ + 2 * K) / c₀ with hM
  obtain ⟨L, hL1, hL2⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hsr).eventually_gt_atTop M).and
    (eventually_ge_atTop (k₀ + T₀)) |>.exists
  have hL : k₀ + (L - k₀) = L := by omega
  have hNL := htel (L - k₀)
  rw [hL] at hNL
  have hgL := hgrow L
  have hc := hcount (7 ^ L - 1) (by omega)
  have h2L : (2 : ℝ) ≤ (7 : ℝ) ^ L := by
    have : 2 ≤ 7 ^ L := by omega
    exact_mod_cast this
  have hcast : ((7 ^ L - 1 : ℕ) : ℝ) = (7 : ℝ) ^ L - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hlow : s ^ L / 2 ^ β ≤ ((7 ^ L - 1 : ℕ) : ℝ) ^ β := by
    rw [hcast]
    calc s ^ L / 2 ^ β = ((7 : ℝ) ^ L) ^ β / 2 ^ β := by rw [pow_rpow_seven]
      _ = ((7 : ℝ) ^ L / 2) ^ β := (Real.div_rpow (by positivity) (by norm_num) _).symm
      _ ≤ ((7 : ℝ) ^ L - 1) ^ β :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have hrL : 1 ≤ r ^ L := one_le_pow₀ (by linarith)
  have hrL0 : 0 < r ^ L := by positivity
  have h2β : 0 < (2 : ℝ) ^ β := by positivity
  have hA : c₀ * (s ^ L / 2 ^ β) ≤ N₀ + 2 * K * r ^ L :=
    ((mul_le_mul_of_nonneg_left hlow hc₀.le).trans hc).trans hNL
  have hB : M * r ^ L < s ^ L := by
    have := hL1
    rw [div_pow, lt_div_iff₀ hrL0] at this
    exact this
  have hC : 2 ^ β * (N₀ + 2 * K * r ^ L) ≤ c₀ * (M * r ^ L) := by
    rw [hM]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hrL hN0]
  have hD : c₀ * (M * r ^ L) < c₀ * s ^ L := mul_lt_mul_of_pos_left hB hc₀
  have hE' : c₀ * s ^ L = 2 ^ β * (c₀ * (s ^ L / 2 ^ β)) := by
    field_simp
  nlinarith

end ZarembaSeven
