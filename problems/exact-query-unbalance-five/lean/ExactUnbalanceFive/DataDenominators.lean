import ExactUnbalanceFive.Base5
import ExactUnbalanceFive.Base7
import ExactUnbalanceFive.Base9
import ExactUnbalanceFive.Base11
import ExactUnbalanceFive.Base13

/-!
# The denominators of the base data

The remark "the data" after `thm:base`: every weight of the base data of `R_5`, …, `R_13` is a
rational number, every polynomial of the data is a sum of monomials with distinct exponents and
rational coefficients, all these denominators are below `10 ^ 117`, and a weight of step 5 on
13 variables has a denominator of 117 digits.

The rational value of a written number is read off by instance resolution (`RatRepr`, `PolyRepr`,
`LevelRepr`, `StepRepr`): the instances follow the syntax of the data (numerals, sums, products,
quotients, negation, monomials `c * s ^ k`), and the kernel evaluates the resulting rational
numbers (`decide +kernel`). This is the fixed data about which the remark speaks.
-/

set_option autoImplicit false

namespace ExactUnbalanceFive

/-- The real number `x` is written as a rational expression with value `val`. -/
class RatRepr (x : ℝ) where
  val : ℚ
  eq : (val : ℝ) = x

instance ratRepr_zero : RatRepr 0 := ⟨0, by simp⟩

instance ratRepr_one : RatRepr 1 := ⟨1, by simp⟩

instance ratRepr_ofNat (n : ℕ) [n.AtLeastTwo] : RatRepr (no_index (OfNat.ofNat n : ℝ)) :=
  ⟨OfNat.ofNat n, by simp⟩

instance ratRepr_add (x y : ℝ) [RatRepr x] [RatRepr y] : RatRepr (x + y) :=
  ⟨RatRepr.val x + RatRepr.val y, by rw [Rat.cast_add, RatRepr.eq, RatRepr.eq]⟩

instance ratRepr_mul (x y : ℝ) [RatRepr x] [RatRepr y] : RatRepr (x * y) :=
  ⟨RatRepr.val x * RatRepr.val y, by rw [Rat.cast_mul, RatRepr.eq, RatRepr.eq]⟩

instance ratRepr_div (x y : ℝ) [RatRepr x] [RatRepr y] : RatRepr (x / y) :=
  ⟨RatRepr.val x / RatRepr.val y, by rw [Rat.cast_div, RatRepr.eq, RatRepr.eq]⟩

instance ratRepr_neg (x : ℝ) [RatRepr x] : RatRepr (-x) :=
  ⟨-RatRepr.val x, by rw [Rat.cast_neg, RatRepr.eq]⟩

/-- The polynomial function with the monomials `a * s ^ k`, `(k, a) ∈ ts`. -/
noncomputable def evalT (ts : List (ℕ × ℚ)) (s : ℝ) : ℝ :=
  (ts.map fun p => (p.2 : ℝ) * s ^ p.1).sum

/-- The function `f` is written as a sum of monomials with rational coefficients. -/
class PolyRepr (f : ℝ → ℝ) where
  terms : List (ℕ × ℚ)
  eq : f = evalT terms

instance polyRepr_const (c : ℝ) [RatRepr c] : PolyRepr (fun _ => c) :=
  ⟨[(0, RatRepr.val c)], by funext s; simp [evalT, RatRepr.eq]⟩

instance polyRepr_lin (c : ℝ) [RatRepr c] : PolyRepr (fun s => c * s) :=
  ⟨[(1, RatRepr.val c)], by funext s; simp [evalT, RatRepr.eq]⟩

instance polyRepr_mono (c : ℝ) (k : ℕ) [RatRepr c] : PolyRepr (fun s => c * s ^ k) :=
  ⟨[(k, RatRepr.val c)], by funext s; simp [evalT, RatRepr.eq]⟩

instance polyRepr_add (f g : ℝ → ℝ) [PolyRepr f] [PolyRepr g] :
    PolyRepr (fun s => f s + g s) :=
  ⟨PolyRepr.terms f ++ PolyRepr.terms g, by
    funext s
    simp only [evalT, List.map_append, List.sum_append]
    rw [show f s = evalT (PolyRepr.terms f) s from congrFun PolyRepr.eq s,
      show g s = evalT (PolyRepr.terms g) s from congrFun PolyRepr.eq s]
    rfl⟩

/-- The real triple of a rational triple. -/
noncomputable def reflectTriple (t : ℚ × List (ℕ × ℚ) × List (ℕ × ℚ)) :
    ℝ × (ℝ → ℝ) × (ℝ → ℝ) :=
  ((t.1 : ℝ), evalT t.2.1, evalT t.2.2)

/-- A level of the data read as rational data. -/
class LevelRepr (L : Level) where
  data : List (ℚ × List (ℕ × ℚ) × List (ℕ × ℚ))
  eq : L = data.map reflectTriple

instance levelRepr_nil : LevelRepr [] := ⟨[], rfl⟩

instance levelRepr_cons (c : ℝ) (u v : ℝ → ℝ) (l : Level) [RatRepr c] [PolyRepr u]
    [PolyRepr v] [LevelRepr l] : LevelRepr ((c, u, v) :: l) :=
  ⟨(RatRepr.val c, PolyRepr.terms u, PolyRepr.terms v) :: LevelRepr.data l, by
    rw [List.map_cons, ← LevelRepr.eq]
    simp only [reflectTriple, RatRepr.eq, ← PolyRepr.eq]⟩

/-- A step of the data read as rational data. -/
class StepRepr (W : List Level) where
  data : List (List (ℚ × List (ℕ × ℚ) × List (ℕ × ℚ)))
  eq : W = data.map (List.map reflectTriple)

instance stepRepr_nil : StepRepr [] := ⟨[], rfl⟩

instance stepRepr_cons (L : Level) (W : List Level) [LevelRepr L] [StepRepr W] :
    StepRepr (L :: W) :=
  ⟨LevelRepr.data L :: StepRepr.data W, by
    rw [List.map_cons, ← StepRepr.eq, ← LevelRepr.eq]⟩

/-- The real number `x` is a rational number whose reduced denominator is below `B`. -/
def RatBelow (B : ℕ) (x : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = x ∧ q.den < B

/-- The function `f` is a sum of monomials `a * s ^ k` with distinct exponents `k` and rational
coefficients `a` whose reduced denominators are below `B`. -/
def PolyBelow (B : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ ts : List (ℕ × ℚ), f = evalT ts ∧ (ts.map Prod.fst).Nodup ∧ ∀ p ∈ ts, p.2.den < B

/-- The check of a list of monomials. -/
def termsOk (B : ℕ) (ts : List (ℕ × ℚ)) : Bool :=
  decide (ts.map Prod.fst).Nodup && ts.all fun p => decide (p.2.den < B)

/-- The check of a step read as rational data. -/
def stepOk (B : ℕ) (d : List (List (ℚ × List (ℕ × ℚ) × List (ℕ × ℚ)))) : Bool :=
  d.all fun L => L.all fun t => decide (t.1.den < B) && termsOk B t.2.1 && termsOk B t.2.2

theorem polyBelow_of_termsOk {B : ℕ} {ts : List (ℕ × ℚ)} (h : termsOk B ts = true) :
    PolyBelow B (evalT ts) := by
  simp only [termsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨ts, rfl, h.1, h.2⟩

/-- A step whose rational reading passes `stepOk` has all denominators below `B`. -/
theorem below_of_stepOk {B : ℕ} {W : List Level} [StepRepr W]
    (h : stepOk B (StepRepr.data W) = true) :
    ∀ L ∈ W, ∀ t ∈ L, RatBelow B t.1 ∧ PolyBelow B t.2.1 ∧ PolyBelow B t.2.2 := by
  rw [StepRepr.eq (W := W)]
  simp only [stepOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  intro L hL t ht
  obtain ⟨L', hL', rfl⟩ := List.mem_map.1 hL
  obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
  obtain ⟨⟨h1, h2⟩, h3⟩ := h L' hL' t' ht'
  exact ⟨⟨t'.1, rfl, h1⟩, polyBelow_of_termsOk h2, polyBelow_of_termsOk h3⟩

/-- A step whose rational reading has a weight with denominator at least `B` has such a weight. -/
theorem attained_of_stepAny {B : ℕ} {W : List Level} [StepRepr W]
    (h : (StepRepr.data W).any (fun L => L.any fun t => decide (B ≤ t.1.den)) = true) :
    ∃ L ∈ W, ∃ t ∈ L, ∃ q : ℚ, (q : ℝ) = t.1 ∧ B ≤ q.den := by
  rw [StepRepr.eq (W := W)]
  simp only [List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨L', hL', t', ht', hd⟩ := h
  exact ⟨_, List.mem_map_of_mem hL', _, List.mem_map_of_mem ht', t'.1, rfl, hd⟩

/-- The 25 steps of the base data of `R_5`, `R_7`, `R_9`, `R_11` and `R_13`. -/
noncomputable def baseSteps : List (List Level) :=
  [w5_0, w5_1, w5_2, w7_0, w7_1, w7_2, w7_3, w9_0, w9_1,
    w9_2, w9_3, w9_4, w11_0, w11_1, w11_2, w11_3, w11_4, w11_5,
    w13_0, w13_1, w13_2, w13_3, w13_4, w13_5, w13_6]

/-- All denominators of one step are below `B`. -/
def StepBelow (B : ℕ) (W : List Level) : Prop :=
  ∀ L ∈ W, ∀ t ∈ L, RatBelow B t.1 ∧ PolyBelow B t.2.1 ∧ PolyBelow B t.2.2

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w5_0 : StepBelow (10 ^ 117) w5_0 := by
  unfold StepBelow w5_0
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w5_1 : StepBelow (10 ^ 117) w5_1 := by
  unfold StepBelow w5_1
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w5_2 : StepBelow (10 ^ 117) w5_2 := by
  unfold StepBelow w5_2
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w7_0 : StepBelow (10 ^ 117) w7_0 := by
  unfold StepBelow w7_0
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w7_1 : StepBelow (10 ^ 117) w7_1 := by
  unfold StepBelow w7_1
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w7_2 : StepBelow (10 ^ 117) w7_2 := by
  unfold StepBelow w7_2
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w7_3 : StepBelow (10 ^ 117) w7_3 := by
  unfold StepBelow w7_3
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w9_0 : StepBelow (10 ^ 117) w9_0 := by
  unfold StepBelow w9_0
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w9_1 : StepBelow (10 ^ 117) w9_1 := by
  unfold StepBelow w9_1
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w9_2 : StepBelow (10 ^ 117) w9_2 := by
  unfold StepBelow w9_2
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w9_3 : StepBelow (10 ^ 117) w9_3 := by
  unfold StepBelow w9_3
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w9_4 : StepBelow (10 ^ 117) w9_4 := by
  unfold StepBelow w9_4
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w11_0 : StepBelow (10 ^ 117) w11_0 := by
  unfold StepBelow w11_0
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w11_1 : StepBelow (10 ^ 117) w11_1 := by
  unfold StepBelow w11_1
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w11_2 : StepBelow (10 ^ 117) w11_2 := by
  unfold StepBelow w11_2
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w11_3 : StepBelow (10 ^ 117) w11_3 := by
  unfold StepBelow w11_3
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w11_4 : StepBelow (10 ^ 117) w11_4 := by
  unfold StepBelow w11_4
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w11_5 : StepBelow (10 ^ 117) w11_5 := by
  unfold StepBelow w11_5
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w13_0 : StepBelow (10 ^ 117) w13_0 := by
  unfold StepBelow w13_0
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w13_1 : StepBelow (10 ^ 117) w13_1 := by
  unfold StepBelow w13_1
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w13_2 : StepBelow (10 ^ 117) w13_2 := by
  unfold StepBelow w13_2
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w13_3 : StepBelow (10 ^ 117) w13_3 := by
  unfold StepBelow w13_3
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w13_4 : StepBelow (10 ^ 117) w13_4 := by
  unfold StepBelow w13_4
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w13_5 : StepBelow (10 ^ 117) w13_5 := by
  unfold StepBelow w13_5
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
theorem stepBelow_w13_6 : StepBelow (10 ^ 117) w13_6 := by
  unfold StepBelow w13_6
  exact below_of_stepOk (by decide +kernel)

set_option synthInstance.maxSize 1000000 in
/-- A weight of step 5 on 13 variables has a denominator of at least 117 digits. -/
theorem w13_5_den_attained :
    ∃ L ∈ w13_5, ∃ t ∈ L, ∃ q : ℚ, (q : ℝ) = t.1 ∧ 10 ^ 116 ≤ q.den := by
  unfold w13_5
  exact attained_of_stepAny (by decide +kernel)

/-- The remark "the data" after `thm:base`: every weight of the base data is a rational number
and every polynomial a sum of monomials with distinct exponents and rational coefficients, all
with reduced denominators below `10 ^ 117`; and a weight of step 5 on 13 variables has a reduced
denominator of at least `10 ^ 116`, so the largest denominator has 117 digits. -/
theorem base_den_max :
    (∀ W ∈ baseSteps, ∀ L ∈ W, ∀ t ∈ L,
      RatBelow (10 ^ 117) t.1 ∧ PolyBelow (10 ^ 117) t.2.1 ∧ PolyBelow (10 ^ 117) t.2.2) ∧
    ∃ L ∈ w13_5, ∃ t ∈ L, ∃ q : ℚ, (q : ℝ) = t.1 ∧ 10 ^ 116 ≤ q.den := by
  refine ⟨fun W hW => ?_, w13_5_den_attained⟩
  simp only [baseSteps, List.mem_cons, List.not_mem_nil, or_false] at hW
  rcases hW with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl
  exacts [stepBelow_w5_0, stepBelow_w5_1, stepBelow_w5_2, stepBelow_w7_0,
    stepBelow_w7_1, stepBelow_w7_2, stepBelow_w7_3, stepBelow_w9_0,
    stepBelow_w9_1, stepBelow_w9_2, stepBelow_w9_3, stepBelow_w9_4,
    stepBelow_w11_0, stepBelow_w11_1, stepBelow_w11_2, stepBelow_w11_3,
    stepBelow_w11_4, stepBelow_w11_5, stepBelow_w13_0, stepBelow_w13_1,
    stepBelow_w13_2, stepBelow_w13_3, stepBelow_w13_4, stepBelow_w13_5,
    stepBelow_w13_6]

end ExactUnbalanceFive
