import ZarembaSeven.ClassCount
import ZarembaSeven.Glue

set_option autoImplicit false

namespace ZarembaSeven

open Mat Finset

/-! Twisted sums over loop words, and the oscillation contraction of a walk on a finite set.

The column of a word modulo `N` satisfies `colMod N (u ++ v) = mat u · colMod N v`
(`colMod_append`).
On the projective line of `F_7` (`Option (ZMod 7)`: `none` is the line `(1 : 0)` of the empty word,
`some t` the line `(t : 1)`) the matrix of a word acts by `mob7` (`line7_matVec`), injectively since
its determinant is `± 1` (`mob7_injective`). For a list `Λ` of closed paths at the configuration `0`
of the class of `C*(2)`, the words `loopWords Λ n` (all concatenations of `n` loops) are class
words with `den w ≤ (2 D) ^ n` (`loopWords_classWords`), and the twisted sum of a function of the
line of their columns is the `n`-th iterate at `none` of the walk of the loop matrices
(`twisted_loop_sum`): an exact iterate of an operator on eight points.

The walk of maps `σs` of a finite set: `walk σs F x = ∑ F (σ x)`; its `L`-th iterate is the sum of
`F` over the `r ^ L` images `walkImg σs L x` (`walk_iterate`). Two lists of one length `M` with
common part `c` (the sum over the points of the smaller count) have sums of `F` differing by at
most `(M - c) osc F` (`pair_sum_sub_le`); so the oscillation of the `L`-th iterate is at most
`κ osc F` when `κ` bounds `r ^ L - c` over all pairs of points (`osc_walk_iterate_le`), and
`osc (W ^ (L m + j) F) ≤ r ^ j κ ^ m osc F` (`osc_iterate_le`). Injective maps keep the sum
(`walk_sum`), a function of sum zero is bounded by its oscillation (`abs_le_osc`), and the
oscillation by twice the `ℓ²` norm (`osc_le_two_norm`).

At level one, a loop list and a step `L` with the coefficient `κ` give, for every `n` and every
`f` on the eight points of sum zero, `|∑ f (line7 (colMod 7 w))| ≤ 2 r ^ (n % L) κ ^ (n / L) ‖f‖₂`
over `loopWords Λ n` (`level_theta_rel_loop`), and at least `r ^ n / 8 - r ^ (n % L) κ ^ (n / L)`
loop words with `7 ∣ den` (`cusp_loop_count`).

The closed path of minimal length at the configuration `0` of the class of `C*(2)` is the word
`[1, 5, 4, 3]`; its matrix permutes the eight points in the cycles `(none 5 6 0) (1 3 2 4)`, so
the walk of this one loop keeps a function of an orbit (`minimal_loop_invariant`), and `7 ∣ den`
of its `n`-th power iff `n % 4 = 3` (`minimal_loop_cusp`).

Decide sites: the path of the loop `[1, 5, 4, 3]` along `edgesTwo` and the values of the action of
its matrix on the eight points (`minimal_loop_pathEnd`, `minimal_loop_table`). -/

section Walk

variable {X : Type}

/-- One step of the walk of the maps `σs`: the sum of `F` over the images of `x`. -/
def walk (σs : List (X → X)) (F : X → ℝ) (x : X) : ℝ := (σs.map fun σ => F (σ x)).sum

/-- The images of `x` along all words of length `L` in the maps. -/
def walkImg (σs : List (X → X)) : ℕ → X → List X
  | 0, x => [x]
  | L + 1, x => σs.flatMap fun σ => walkImg σs L (σ x)

theorem sum_map_flatMap {α β : Type} (l : List α) (g : α → List β) (F : β → ℝ) :
    ((l.flatMap g).map F).sum = (l.map fun a => ((g a).map F).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem list_sum_comm {α β : Type} (l₁ : List α) (l₂ : List β) (g : α → β → ℝ) :
    (l₁.map fun a => (l₂.map fun b => g a b).sum).sum =
      (l₂.map fun b => (l₁.map fun a => g a b).sum).sum := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp [ih, List.sum_map_add]

theorem walk_iterate (σs : List (X → X)) (F : X → ℝ) :
    ∀ L x, (walk σs)^[L] F x = ((walkImg σs L x).map F).sum := by
  intro L
  induction L with
  | zero => intro x; simp [walkImg]
  | succ L ih =>
    intro x
    rw [Function.iterate_succ_apply', walkImg, sum_map_flatMap]
    simp only [walk, ih]

theorem walkImg_length (σs : List (X → X)) :
    ∀ L x, (walkImg σs L x).length = σs.length ^ L := by
  intro L
  induction L with
  | zero => intro x; simp [walkImg]
  | succ L ih =>
    intro x
    simp only [walkImg, List.length_flatMap, ih, List.map_const', List.sum_replicate, smul_eq_mul,
      pow_succ]
    ring

/-- The number of entries of a list equal to `y`. -/
def cnt [DecidableEq X] (A : List X) (y : X) : ℕ := (A.filter fun a => decide (a = y)).length

theorem cnt_cons [DecidableEq X] (a : X) (A : List X) (y : X) :
    cnt (a :: A) y = cnt A y + (if a = y then 1 else 0) := by
  unfold cnt
  rw [List.filter_cons]
  by_cases hy : a = y <;> simp [hy]

/-- The sum of `F` over a list is the sum over the points of the count times the value. -/
theorem list_sum_eq_cnt [Fintype X] [DecidableEq X] (A : List X) (F : X → ℝ) :
    (A.map F).sum = ∑ y, (cnt A y : ℝ) * F y := by
  induction A with
  | nil => simp [cnt]
  | cons a A ih =>
    have e : ∀ y, ((cnt (a :: A) y : ℕ) : ℝ) * F y =
        (cnt A y : ℝ) * F y + (if a = y then F y else 0) := by
      intro y
      rw [cnt_cons]
      by_cases hy : a = y
      · rw [if_pos hy, if_pos hy]; push_cast; ring
      · rw [if_neg hy, if_neg hy]; simp
    simp only [List.map_cons, List.sum_cons, e, Finset.sum_add_distrib, ih, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    ring

/-- The oscillation of a function on a finite set. -/
noncomputable def osc [Fintype X] [Nonempty X] (F : X → ℝ) : ℝ :=
  univ.sup' univ_nonempty F - univ.inf' univ_nonempty F

theorem osc_nonneg [Fintype X] [Nonempty X] (F : X → ℝ) : 0 ≤ osc F := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have h1 := Finset.inf'_le F (mem_univ x)
  have h2 := Finset.le_sup' F (mem_univ x)
  unfold osc
  linarith

/-- Two lists of one length with common part `c`: the sums of `F` differ by at most
`(M - c) osc F`. -/
theorem pair_sum_sub_le [Fintype X] [DecidableEq X] [Nonempty X] (A B : List X)
    (hAB : A.length = B.length) (F : X → ℝ) :
    (A.map F).sum - (B.map F).sum ≤
      ((A.length : ℝ) - ∑ y, ((min (cnt A y) (cnt B y) : ℕ) : ℝ)) * osc F := by
  set m : X → ℝ := fun y => ((min (cnt A y) (cnt B y) : ℕ) : ℝ) with hm
  have hcA : ∀ y, m y ≤ (cnt A y : ℝ) := fun y => by
    simp only [hm]; exact_mod_cast min_le_left _ _
  have hcB : ∀ y, m y ≤ (cnt B y : ℝ) := fun y => by
    simp only [hm]; exact_mod_cast min_le_right _ _
  have hlen : ∀ C : List X, (C.length : ℝ) = ∑ y, (cnt C y : ℝ) := by
    intro C
    have := list_sum_eq_cnt C (fun _ => (1 : ℝ))
    simpa using this
  have eA : (A.map F).sum = ∑ y, ((cnt A y : ℝ) - m y) * F y + ∑ y, m y * F y := by
    rw [list_sum_eq_cnt, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have eB : (B.map F).sum = ∑ y, ((cnt B y : ℝ) - m y) * F y + ∑ y, m y * F y := by
    rw [list_sum_eq_cnt, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have uA : ∑ y, ((cnt A y : ℝ) - m y) * F y ≤
      ∑ y, ((cnt A y : ℝ) - m y) * univ.sup' univ_nonempty F :=
    Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (Finset.le_sup' F (mem_univ y)) (by linarith [hcA y])
  have uB : ∑ y, ((cnt B y : ℝ) - m y) * univ.inf' univ_nonempty F ≤
      ∑ y, ((cnt B y : ℝ) - m y) * F y :=
    Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (Finset.inf'_le F (mem_univ y)) (by linarith [hcB y])
  have sA : ∑ y, ((cnt A y : ℝ) - m y) = (A.length : ℝ) - ∑ y, m y := by
    rw [Finset.sum_sub_distrib, hlen A]
  have sB : ∑ y, ((cnt B y : ℝ) - m y) = (A.length : ℝ) - ∑ y, m y := by
    rw [Finset.sum_sub_distrib, ← hlen B, hAB]
  rw [← Finset.sum_mul, sA] at uA
  rw [← Finset.sum_mul, sB] at uB
  rw [eA, eB]
  unfold osc
  nlinarith

/-- The oscillation of the `L`-th iterate under the coefficient `κ` of the counting lists. -/
theorem osc_walk_iterate_le [Fintype X] [DecidableEq X] [Nonempty X] (σs : List (X → X)) (L : ℕ)
    (κ : ℝ)
    (hκ : ∀ x x', ((σs.length ^ L : ℕ) : ℝ) -
      ∑ y, ((min (cnt (walkImg σs L x) y) (cnt (walkImg σs L x') y) : ℕ) : ℝ) ≤ κ)
    (F : X → ℝ) : osc ((walk σs)^[L] F) ≤ κ * osc F := by
  set G := (walk σs)^[L] F with hG
  have key : ∀ x x', G x - G x' ≤ κ * osc F := by
    intro x x'
    rw [hG, walk_iterate, walk_iterate]
    have h := pair_sum_sub_le (walkImg σs L x) (walkImg σs L x')
      (by rw [walkImg_length, walkImg_length]) F
    rw [walkImg_length] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hκ x x') (osc_nonneg F))
  have h1 : univ.sup' univ_nonempty G ≤ univ.inf' univ_nonempty G + κ * osc F := by
    refine Finset.sup'_le _ _ fun x _ => ?_
    have : G x - κ * osc F ≤ univ.inf' univ_nonempty G :=
      Finset.le_inf' _ _ fun x' _ => by linarith [key x x']
    linarith
  change univ.sup' univ_nonempty G - univ.inf' univ_nonempty G ≤ κ * osc F
  linarith

/-- One step of the oscillation: at most `r ^ j`. -/
theorem osc_iterate_le_pow [Fintype X] [Nonempty X] (σs : List (X → X)) (j : ℕ) (F : X → ℝ) :
    osc ((walk σs)^[j] F) ≤ (σs.length : ℝ) ^ j * osc F := by
  classical
  have hc : ((σs.length ^ j : ℕ) : ℝ) = (σs.length : ℝ) ^ j := by push_cast; ring
  exact osc_walk_iterate_le σs j ((σs.length : ℝ) ^ j) (fun x x' => by
    have : (0 : ℝ) ≤ ∑ y, ((min (cnt (walkImg σs j x) y)
        (cnt (walkImg σs j x') y) : ℕ) : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    rw [hc]
    linarith) F

/-- The stopped certificate iterated: `osc (W ^ (L m + j) F) ≤ r ^ j κ ^ m osc F`. -/
theorem osc_iterate_le [Fintype X] [DecidableEq X] [Nonempty X] (σs : List (X → X)) (L : ℕ)
    (κ : ℝ) (hκ0 : 0 ≤ κ)
    (hκ : ∀ x x', ((σs.length ^ L : ℕ) : ℝ) -
      ∑ y, ((min (cnt (walkImg σs L x) y) (cnt (walkImg σs L x') y) : ℕ) : ℝ) ≤ κ)
    (F : X → ℝ) (m j : ℕ) :
    osc ((walk σs)^[L * m + j] F) ≤ (σs.length : ℝ) ^ j * κ ^ m * osc F := by
  have hm : ∀ m : ℕ, osc ((walk σs)^[L * m] F) ≤ κ ^ m * osc F := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show L * (m + 1) = L + L * m by ring, Function.iterate_add_apply]
      calc osc ((walk σs)^[L] ((walk σs)^[L * m] F)) ≤ κ * osc ((walk σs)^[L * m] F) :=
            osc_walk_iterate_le σs L κ hκ _
        _ ≤ κ * (κ ^ m * osc F) := mul_le_mul_of_nonneg_left ih hκ0
        _ = κ ^ (m + 1) * osc F := by ring
  rw [show L * m + j = j + L * m by ring, Function.iterate_add_apply]
  calc osc ((walk σs)^[j] ((walk σs)^[L * m] F)) ≤
        (σs.length : ℝ) ^ j * osc ((walk σs)^[L * m] F) := osc_iterate_le_pow σs j _
    _ ≤ (σs.length : ℝ) ^ j * (κ ^ m * osc F) :=
        mul_le_mul_of_nonneg_left (hm m) (by positivity)
    _ = (σs.length : ℝ) ^ j * κ ^ m * osc F := by ring

/-- Injective maps keep the sum: `∑ walk σs F = r ∑ F`. -/
theorem walk_sum [Fintype X] (σs : List (X → X)) (hσ : ∀ σ ∈ σs, Function.Injective σ) (F : X → ℝ) :
    ∑ x, walk σs F x = σs.length * ∑ x, F x := by
  induction σs with
  | nil => simp [walk]
  | cons σ σs ih =>
    have h1 : ∑ x, F (σ x) = ∑ x, F x :=
      Fintype.sum_bijective σ (Finite.injective_iff_bijective.mp (hσ σ List.mem_cons_self))
        _ _ fun _ => rfl
    have h2 := ih fun τ hτ => hσ τ (List.mem_cons_of_mem _ hτ)
    have e : ∀ x, walk (σ :: σs) F x = F (σ x) + walk σs F x := fun x => by
      simp [walk]
    simp only [e, Finset.sum_add_distrib, h1, h2, List.length_cons]
    push_cast
    ring

theorem walk_iterate_sum_zero [Fintype X] (σs : List (X → X))
    (hσ : ∀ σ ∈ σs, Function.Injective σ)
    (F : X → ℝ) (hF : ∑ x, F x = 0) : ∀ n, ∑ x, (walk σs)^[n] F x = 0 := by
  intro n
  induction n with
  | zero => simpa using hF
  | succ n ih => rw [Function.iterate_succ', Function.comp_apply]; simp [walk_sum σs hσ, ih]

/-- A function of sum zero is bounded by its oscillation. -/
theorem abs_le_osc [Fintype X] [Nonempty X] (G : X → ℝ) (hG : ∑ x, G x = 0) (x : X) :
    |G x| ≤ osc G := by
  have hlo : ∃ x₁, G x₁ ≤ 0 := by
    by_contra h
    simp only [not_exists, not_le] at h
    have : 0 < ∑ x, G x := Finset.sum_pos (fun x _ => h x) univ_nonempty
    linarith
  have hhi : ∃ x₂, 0 ≤ G x₂ := by
    by_contra h
    simp only [not_exists, not_le] at h
    have : ∑ x, G x < 0 := Finset.sum_neg (fun x _ => h x) univ_nonempty
    linarith
  obtain ⟨x₁, h₁⟩ := hlo
  obtain ⟨x₂, h₂⟩ := hhi
  have a1 := Finset.inf'_le G (mem_univ x₁)
  have a2 := Finset.le_sup' G (mem_univ x₂)
  have a3 := Finset.inf'_le G (mem_univ x)
  have a4 := Finset.le_sup' G (mem_univ x)
  unfold osc
  rw [abs_le]
  constructor <;> linarith

/-- The oscillation is at most twice the `ℓ²` norm. -/
theorem osc_le_two_norm [Fintype X] [Nonempty X] (F : X → ℝ) :
    osc F ≤ 2 * Real.sqrt (∑ x, F x ^ 2) := by
  have hb : ∀ x, |F x| ≤ Real.sqrt (∑ y, F y ^ 2) := fun x =>
    Real.abs_le_sqrt (Finset.single_le_sum (fun y _ => sq_nonneg (F y)) (mem_univ x))
  have h1 : univ.sup' univ_nonempty F ≤ Real.sqrt (∑ y, F y ^ 2) :=
    Finset.sup'_le _ _ fun x _ => (le_abs_self _).trans (hb x)
  have h2 : -Real.sqrt (∑ y, F y ^ 2) ≤ univ.inf' univ_nonempty F :=
    Finset.le_inf' _ _ fun x _ => by linarith [neg_abs_le (F x), hb x]
  unfold osc
  linarith

/-- The twisted bound of a walk by injective maps under the coefficient `κ` at the step `L`. -/
theorem twisted_walk_bound [Fintype X] [DecidableEq X] [Nonempty X] (σs : List (X → X))
    (hσ : ∀ σ ∈ σs, Function.Injective σ) (L : ℕ) (κ : ℝ) (hκ0 : 0 ≤ κ)
    (hκ : ∀ x x', ((σs.length ^ L : ℕ) : ℝ) -
      ∑ y, ((min (cnt (walkImg σs L x) y) (cnt (walkImg σs L x') y) : ℕ) : ℝ) ≤ κ)
    (F : X → ℝ) (hF : ∑ x, F x = 0) (n : ℕ) (x : X) :
    |(walk σs)^[n] F x| ≤ (σs.length : ℝ) ^ (n % L) * κ ^ (n / L) * osc F := by
  have h0 := walk_iterate_sum_zero σs hσ F hF n
  have h1 := abs_le_osc _ h0 x
  have h2 := osc_iterate_le σs L κ hκ0 hκ F (n / L) (n % L)
  rw [Nat.div_add_mod] at h2
  exact h1.trans h2

end Walk

/-! ### Columns modulo seven and loop words -/

/-- The column `(den w, num w)` of a word modulo `N`. -/
def colMod (N : ℕ) (w : List ℕ) : ZMod N × ZMod N := ((den w : ZMod N), (num w : ZMod N))

/-- A matrix acting on `(ℤ / N) ^ 2`. -/
def matVec {N : ℕ} (M : Mat) (v : ZMod N × ZMod N) : ZMod N × ZMod N :=
  ((M.q : ZMod N) * v.1 + (M.b : ZMod N) * v.2, (M.a : ZMod N) * v.1 + (M.s : ZMod N) * v.2)

theorem colMod_append (N : ℕ) (u v : List ℕ) :
    colMod N (u ++ v) = matVec (mat u) (colMod N v) := by
  have e1 := (mat_den (u ++ v)).1
  have e2 := (mat_den (u ++ v)).2
  have h3 := (mat_den v).1
  have h4 := (mat_den v).2
  rw [mat_append] at e1 e2
  simp only [Mat.mul] at e1 e2
  have f1 : ((den (u ++ v) : ℤ)) = (mat u).q * (den v : ℤ) + (mat u).b * (num v : ℤ) := by
    rw [← e1, h3, h4]
  have f2 : ((num (u ++ v) : ℤ)) = (mat u).a * (den v : ℤ) + (mat u).s * (num v : ℤ) := by
    rw [← e2, h3, h4]
  have g1 := congrArg (fun z : ℤ => (z : ZMod N)) f1
  have g2 := congrArg (fun z : ℤ => (z : ZMod N)) f2
  push_cast at g1 g2
  simp only [colMod, matVec, Prod.mk.injEq]
  exact ⟨g1, g2⟩

/-- The point of `P¹(F_7)` of a vector: `none` for `(x : 0)`, `some (x y⁻¹)` otherwise, with
`y⁻¹ = y ^ 5`. -/
def line7 (v : ZMod 7 × ZMod 7) : Option (ZMod 7) :=
  if v.2 = 0 then none else some (v.1 * v.2 ^ 5)

/-- The representative vector of a point of `P¹(F_7)`. -/
def rep7 : Option (ZMod 7) → ZMod 7 × ZMod 7
  | none => (1, 0)
  | some t => (t, 1)

/-- The action of a matrix on `P¹(F_7)`. -/
def mob7 (M : Mat) (t : Option (ZMod 7)) : Option (ZMod 7) := line7 (matVec M (rep7 t))

theorem pow_six_seven (c : ZMod 7) (hc : c ≠ 0) : c ^ 6 = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  simpa using ZMod.pow_card_sub_one_eq_one hc

theorem line7_smul (c : ZMod 7) (hc : c ≠ 0) (v : ZMod 7 × ZMod 7) :
    line7 (c * v.1, c * v.2) = line7 v := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  unfold line7
  by_cases h : v.2 = 0
  · simp [h]
  · have h' : c * v.2 ≠ 0 := mul_ne_zero hc h
    simp only [h, h', if_false]
    congr 1
    calc c * v.1 * (c * v.2) ^ 5 = c ^ 6 * (v.1 * v.2 ^ 5) := by ring
      _ = v.1 * v.2 ^ 5 := by rw [pow_six_seven c hc, one_mul]

theorem one_ne_zero_seven : (1 : ZMod 7) ≠ 0 := by decide

theorem line7_rep7 (t : Option (ZMod 7)) : line7 (rep7 t) = t := by
  cases t with
  | none => simp [line7, rep7]
  | some t => simp [line7, rep7, one_ne_zero_seven]

theorem line7_matVec (M : Mat) (v : ZMod 7 × ZMod 7) (hv : v ≠ 0) :
    line7 (matVec M v) = mob7 M (line7 v) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  unfold mob7
  by_cases h : v.2 = 0
  · have h1 : v.1 ≠ 0 := fun h1 => hv (Prod.ext h1 h)
    have hl : line7 v = none := by simp [line7, h]
    rw [hl]
    have e : matVec M v = (v.1 * (matVec M (rep7 none)).1, v.1 * (matVec M (rep7 none)).2) := by
      simp only [matVec, rep7, h]
      ext <;> simp <;> ring
    rw [e, line7_smul _ h1]
  · have hl : line7 v = some (v.1 * v.2 ^ 5) := by simp [line7, h]
    rw [hl]
    have h6 := pow_six_seven v.2 h
    have e : matVec M v =
        (v.2 * (matVec M (rep7 (some (v.1 * v.2 ^ 5)))).1,
          v.2 * (matVec M (rep7 (some (v.1 * v.2 ^ 5)))).2) := by
      simp only [matVec, rep7]
      ext
      · simp only
        linear_combination (-((M.q : ZMod 7) * v.1)) * h6
      · simp only
        linear_combination (-((M.a : ZMod 7) * v.1)) * h6
    rw [e, line7_smul _ h]

theorem matVec_adj (M : Mat) (v : ZMod 7 × ZMod 7) :
    matVec ⟨M.s, -M.b, -M.a, M.q⟩ (matVec M v) =
      (((det M : ℤ) : ZMod 7) * v.1, ((det M : ℤ) : ZMod 7) * v.2) := by
  simp only [matVec, det]
  ext <;> push_cast <;> ring

theorem mob7_injective (M : Mat) (hM : ((det M : ℤ) : ZMod 7) ≠ 0) :
    Function.Injective (mob7 M) := by
  have hne : ∀ t, matVec M (rep7 t) ≠ 0 := by
    intro t h0
    have h := matVec_adj M (rep7 t)
    rw [h0] at h
    have z : matVec (N := 7) ⟨M.s, -M.b, -M.a, M.q⟩ 0 = 0 := by
      ext <;> simp [matVec]
    rw [z] at h
    cases t with
    | none =>
      have := congrArg Prod.fst h
      simp only [rep7, Prod.fst_zero, mul_one] at this
      exact hM this.symm
    | some t =>
      have := congrArg Prod.snd h
      simp only [rep7, Prod.snd_zero, mul_one] at this
      exact hM this.symm
  have hl : ∀ t, mob7 ⟨M.s, -M.b, -M.a, M.q⟩ (mob7 M t) = t := by
    intro t
    have e : mob7 M t = line7 (matVec M (rep7 t)) := rfl
    rw [e, ← line7_matVec _ _ (hne t), matVec_adj, line7_smul _ hM, line7_rep7]
  exact Function.LeftInverse.injective hl

theorem mob7_mat_injective (l : List ℕ) : Function.Injective (mob7 (mat l)) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine mob7_injective _ ?_
  rw [det_mat]
  push_cast
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

theorem colMod_ne_zero (w : List ℕ) : colMod 7 w ≠ 0 := by
  intro h
  have h1 : ((den w : ℕ) : ZMod 7) = 0 := congrArg Prod.fst h
  have h2 : ((num w : ℕ) : ZMod 7) = 0 := congrArg Prod.snd h
  rw [ZMod.natCast_eq_zero_iff] at h1 h2
  have hc := coprime_word w
  have h7 : 7 ∣ Nat.gcd (num w) (den w) := Nat.dvd_gcd h2 h1
  rw [hc.gcd_eq_one] at h7
  omega

theorem line7_colMod_eq_zero_iff (w : List ℕ) : line7 (colMod 7 w) = some 0 ↔ 7 ∣ den w := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hne := colMod_ne_zero w
  rw [← ZMod.natCast_eq_zero_iff]
  unfold line7 colMod at *
  by_cases h : ((num w : ℕ) : ZMod 7) = 0
  · have h1 : ((den w : ℕ) : ZMod 7) ≠ 0 := fun h1 => hne (Prod.ext h1 h)
    simp [h, h1]
  · simp only [h, if_false, Option.some.injEq]
    constructor
    · intro e
      rcases mul_eq_zero.mp e with h1 | h1
      · exact h1
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h1) h
    · intro e
      rw [e, zero_mul]

/-- The words of `n` loops of the list `Λ`: all concatenations `l₁ ++ … ++ lₙ`. -/
def loopWords (Λ : List (List ℕ)) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => Λ.flatMap fun l => (loopWords Λ n).map (l ++ ·)

theorem loopWords_length (Λ : List (List ℕ)) : ∀ n, (loopWords Λ n).length = Λ.length ^ n := by
  intro n
  induction n with
  | zero => simp [loopWords]
  | succ n ih =>
    simp only [loopWords, List.length_flatMap, List.length_map, ih, List.map_const',
      List.sum_replicate, smul_eq_mul, pow_succ]
    ring

theorem walk_iterate_list_sum {X : Type} (σs : List (X → X))
    (F : X → ℝ) (n : ℕ) (x : X) :
    (walk σs)^[n] (walk σs F) x = (σs.map fun σ => (walk σs)^[n] (fun y => F (σ y)) x).sum := by
  rw [walk_iterate]
  simp only [walk_iterate]
  exact list_sum_comm _ _ _

/-- The twisted sum over the loop words is the iterate of the walk of the loop matrices on
`P¹(F_7)` at the line of the empty word. -/
theorem twisted_loop_sum (Λ : List (List ℕ)) :
    ∀ n (F : Option (ZMod 7) → ℝ), ((loopWords Λ n).map fun w => F (line7 (colMod 7 w))).sum =
      (walk (Λ.map fun l => mob7 (mat l)))^[n] F none := by
  intro n
  induction n with
  | zero =>
    intro F
    simp [loopWords, colMod, line7, num]
  | succ n ih =>
    intro F
    rw [Function.iterate_succ_apply, walk_iterate_list_sum, loopWords, sum_map_flatMap,
      List.map_map]
    congr 1
    refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp_def, List.map_map]
    rw [← ih (fun y => F (mob7 (mat l) y))]
    congr 1
    refine List.map_congr_left fun w _ => ?_
    rw [colMod_append, line7_matVec _ _ (colMod_ne_zero w)]

/-- The end configuration of a path along `E` from `i`, if every letter has an edge. -/
def pathEnd (E : List (ℕ × ℕ × ℕ)) : ℕ → List ℕ → Option ℕ
  | i, [] => some i
  | i, a :: l =>
    match E.find? (fun e => e.1 == i && e.2.1 == a) with
    | some e => pathEnd E e.2.2 l
    | none => none

theorem pathEnd_append_mem (E : List (ℕ × ℕ × ℕ)) :
    ∀ (l : List ℕ) (i j : ℕ), pathEnd E i l = some j →
      ∀ m w, w ∈ wordsIdx E m j → l ++ w ∈ wordsIdx E (l.length + m) i := by
  intro l
  induction l with
  | nil =>
    intro i j h m w hw
    simp only [pathEnd, Option.some.injEq] at h
    subst h
    simpa using hw
  | cons a l ih =>
    intro i j h m w hw
    simp only [pathEnd] at h
    rcases hf : E.find? (fun e => e.1 == i && e.2.1 == a) with _ | e
    · rw [hf] at h
      exact absurd h (by simp)
    · rw [hf] at h
      have hmem := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      rw [show (a :: l).length + m = (l.length + m) + 1 by simp; ring, mem_wordsIdx_succ]
      exact ⟨e, ⟨hmem, hp.1⟩, l ++ w, ih e.2.2 j h m w hw, by simp [hp.2]⟩

theorem den_append_le (u v : List ℕ) (hu : ∀ x ∈ u, 1 ≤ x) (hv : ∀ x ∈ v, 1 ≤ x) :
    den (u ++ v) ≤ 2 * den u * den v := by
  have e := (mat_den (u ++ v)).1
  rw [mat_append] at e
  simp only [Mat.mul] at e
  have hq := (mat_den u).1
  have hqv := (mat_den v).1
  have hav := (mat_den v).2
  have hr := mat_den u.reverse
  rw [mat_reverse] at hr
  simp only [tr] at hr
  have h1 := num_le_den_pos u.reverse fun x hx => hu x (List.mem_reverse.mp hx)
  have h2 := num_le_den_pos v hv
  have a1 : (num u.reverse : ℤ) ≤ den u := by
    have : (num u.reverse : ℤ) ≤ den u.reverse := by exact_mod_cast h1.1
    rw [← hr.1, hq] at this
    exact this
  have a2 : (num v : ℤ) ≤ den v := by exact_mod_cast h2.1
  have a3 : (0 : ℤ) ≤ num u.reverse := by positivity
  have a4 : (0 : ℤ) ≤ num v := by positivity
  zify
  rw [← e, hq, hqv, hav, hr.2]
  nlinarith [mul_le_mul a1 a2 a4 (by positivity : (0 : ℤ) ≤ den u)]

theorem loopWords_den_le (Λ : List (List ℕ)) (D : ℕ)
    (hΛ : ∀ l ∈ Λ, (∀ x ∈ l, 1 ≤ x) ∧ den l ≤ D) :
    ∀ n, ∀ w ∈ loopWords Λ n, (∀ x ∈ w, 1 ≤ x) ∧ den w ≤ (2 * D) ^ n := by
  intro n
  induction n with
  | zero =>
    intro w hw
    simp only [loopWords, List.mem_singleton] at hw
    subst hw
    simp [den]
  | succ n ih =>
    intro w hw
    simp only [loopWords, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨l, hl, w', hw', rfl⟩ := hw
    obtain ⟨hl1, hl2⟩ := hΛ l hl
    obtain ⟨hw1, hw2⟩ := ih w' hw'
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact hl1 x hx
      · exact hw1 x hx
    · calc den (l ++ w') ≤ 2 * den l * den w' := den_append_le l w' hl1 hw1
        _ ≤ 2 * D * (2 * D) ^ n := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hl2) hw2
        _ = (2 * D) ^ (n + 1) := by ring

theorem loopWords_wordsIdx (E : List (ℕ × ℕ × ℕ)) (Λ : List (List ℕ))
    (hΛ : ∀ l ∈ Λ, pathEnd E 0 l = some 0) :
    ∀ n, ∀ w ∈ loopWords Λ n, w ∈ wordsIdx E w.length 0 := by
  intro n
  induction n with
  | zero =>
    intro w hw
    simp only [loopWords, List.mem_singleton] at hw
    subst hw
    simp [wordsIdx]
  | succ n ih =>
    intro w hw
    simp only [loopWords, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨l, hl, w', hw', rfl⟩ := hw
    have := pathEnd_append_mem E l 0 0 (hΛ l hl) w'.length w' (ih w' hw')
    simpa using this

/-- The loop words of a list of closed paths at `C*(2)` along `edgesTwo` are class words with
`den ≤ (2 D) ^ n`. -/
theorem loopWords_classWords (Λ : List (List ℕ)) (hΛ : ∀ l ∈ Λ, pathEnd edgesTwo 0 l = some 0)
    (D : ℕ) (hD : ∀ l ∈ Λ, den l ≤ D) :
    ∀ n, ∀ w ∈ loopWords Λ n, w ∈ classWords edgesTwo 0 ((2 * D) ^ n) := by
  have hE : ∀ e ∈ edgesTwo, edgeOk tableTwo e = true := List.all_eq_true.mp edges_ok_two
  have hpos := wordsIdx_letters tableTwo edgesTwo hE
  have hlet : ∀ l ∈ Λ, (∀ x ∈ l, 1 ≤ x) ∧ den l ≤ D := by
    intro l hl
    have h := pathEnd_append_mem edgesTwo l 0 0 (hΛ l hl) 0 [] (by simp [wordsIdx])
    rw [List.append_nil] at h
    exact ⟨hpos _ _ l h, hD l hl⟩
  intro n w hw
  have hmem := loopWords_wordsIdx edgesTwo Λ hΛ n w hw
  obtain ⟨hw1, hw2⟩ := loopWords_den_le Λ D hlet n w hw
  rw [mem_classWords]
  exact ⟨⟨w.length, (length_le_den w hw1).trans hw2, hmem⟩, hw2⟩

/-! ### The level one in the loop form -/

/-- The maps of a loop list on `P¹(F_7)`. -/
def loopMaps (Λ : List (List ℕ)) : List (Option (ZMod 7) → Option (ZMod 7)) :=
  Λ.map fun l => mob7 (mat l)

theorem loopMaps_injective (Λ : List (List ℕ)) :
    ∀ σ ∈ loopMaps Λ, Function.Injective σ := by
  intro σ hσ
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hσ
  exact mob7_mat_injective l

/-- The level bound at level one in the loop form: under the coefficient `κ` of the walk of the
loop matrices at the step `L`, every function of sum zero on `P¹(F_7)` has twisted sum over the
`r ^ n` loop words at most `2 r ^ (n % L) κ ^ (n / L)` times its `ℓ²` norm. -/
theorem level_theta_rel_loop (Λ : List (List ℕ)) (L : ℕ) (κ : ℝ) (hκ0 : 0 ≤ κ)
    (hκ : ∀ x x', (((loopMaps Λ).length ^ L : ℕ) : ℝ) - ∑ y, ((min
      (cnt (walkImg (loopMaps Λ) L x) y) (cnt (walkImg (loopMaps Λ) L x') y) : ℕ) : ℝ) ≤ κ)
    (n : ℕ) (f : Option (ZMod 7) → ℝ) (hf : ∑ y, f y = 0) :
    |((loopWords Λ n).map fun w => f (line7 (colMod 7 w))).sum| ≤
      2 * (Λ.length : ℝ) ^ (n % L) * κ ^ (n / L) * Real.sqrt (∑ y, f y ^ 2) := by
  rw [twisted_loop_sum]
  have h := twisted_walk_bound (loopMaps Λ) (loopMaps_injective Λ) L κ hκ0 hκ f hf n none
  have hlen : (loopMaps Λ).length = Λ.length := by simp [loopMaps]
  rw [hlen] at h
  have h2 := osc_le_two_norm f
  have hp : (0 : ℝ) ≤ (Λ.length : ℝ) ^ (n % L) * κ ^ (n / L) := by positivity
  calc |(walk (Λ.map fun l => mob7 (mat l)))^[n] f none| ≤
        (Λ.length : ℝ) ^ (n % L) * κ ^ (n / L) * osc f := h
    _ ≤ (Λ.length : ℝ) ^ (n % L) * κ ^ (n / L) * (2 * Real.sqrt (∑ y, f y ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 hp
    _ = 2 * (Λ.length : ℝ) ^ (n % L) * κ ^ (n / L) * Real.sqrt (∑ y, f y ^ 2) := by ring

theorem list_sum_map_sub {α : Type} (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_map_ite_eq_length_filter {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    (l.map fun w => if p w then (1 : ℝ) else 0).sum = (l.filter fun w => decide (p w)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a
    · simp [h, ih]; ring
    · simp [h, ih]

/-- The count of loop words with `7 ∣ den` under the coefficient `κ`. -/
theorem cusp_loop_count (Λ : List (List ℕ)) (L : ℕ) (κ : ℝ) (hκ0 : 0 ≤ κ)
    (hκ : ∀ x x', (((loopMaps Λ).length ^ L : ℕ) : ℝ) - ∑ y, ((min
      (cnt (walkImg (loopMaps Λ) L x) y) (cnt (walkImg (loopMaps Λ) L x') y) : ℕ) : ℝ) ≤ κ)
    (n : ℕ) :
    (Λ.length : ℝ) ^ n / 8 - (Λ.length : ℝ) ^ (n % L) * κ ^ (n / L) ≤
      (((loopWords Λ n).filter fun w => decide (7 ∣ den w)).length : ℝ) := by
  set F : Option (ZMod 7) → ℝ := fun y => (if y = some 0 then 1 else 0) - 1 / 8 with hFdef
  have hcard : (Fintype.card (Option (ZMod 7)) : ℝ) = 8 := by
    rw [Fintype.card_option, ZMod.card]; norm_num
  have hF : ∑ y, F y = 0 := by
    simp only [hFdef, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, if_true,
      Finset.sum_const, card_univ, nsmul_eq_mul, hcard]
    norm_num
  have hosc : osc F ≤ 1 := by
    have h1 : univ.sup' univ_nonempty F ≤ 7 / 8 := Finset.sup'_le _ _ fun y _ => by
      simp only [hFdef]; split_ifs <;> norm_num
    have h2 : -1 / 8 ≤ univ.inf' univ_nonempty F := Finset.le_inf' _ _ fun y _ => by
      simp only [hFdef]; split_ifs <;> norm_num
    unfold osc
    linarith
  have h := twisted_walk_bound (loopMaps Λ) (loopMaps_injective Λ) L κ hκ0 hκ F hF n none
  have hlen : (loopMaps Λ).length = Λ.length := by simp [loopMaps]
  rw [hlen] at h
  rw [loopMaps, ← twisted_loop_sum] at h
  have hp : (0 : ℝ) ≤ (Λ.length : ℝ) ^ (n % L) * κ ^ (n / L) := by positivity
  have h' : |((loopWords Λ n).map fun w => F (line7 (colMod 7 w))).sum| ≤
      (Λ.length : ℝ) ^ (n % L) * κ ^ (n / L) :=
    h.trans (by nlinarith)
  have hs : ((loopWords Λ n).map fun w => F (line7 (colMod 7 w))).sum =
      (((loopWords Λ n).filter fun w => decide (7 ∣ den w)).length : ℝ) -
        (Λ.length : ℝ) ^ n / 8 := by
    have e1 : ((loopWords Λ n).map fun w => F (line7 (colMod 7 w))) =
        ((loopWords Λ n).map fun w => (if 7 ∣ den w then (1 : ℝ) else 0) - 1 / 8) := by
      refine List.map_congr_left fun w _ => ?_
      simp only [hFdef, line7_colMod_eq_zero_iff]
    rw [e1, list_sum_map_sub, sum_map_ite_eq_length_filter]
    simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, loopWords_length]
    push_cast
    ring
  rw [hs] at h'
  have := (abs_le.mp h').1
  linarith

/-! ### The closed path of minimal length at `C*(2)` -/

/-- The loop `[1, 5, 4, 3]` is a closed path at the configuration `0` along `edgesTwo`, checked
by `decide` on this one word. -/
theorem minimal_loop_pathEnd : pathEnd edgesTwo 0 [1, 5, 4, 3] = some 0 := by decide +kernel

/-- The action of the matrix of `[1, 5, 4, 3]` on the eight points of `P¹(F_7)`, checked by
`decide` on this one matrix. -/
theorem minimal_loop_table :
    mob7 (mat [1, 5, 4, 3]) none = some 5 ∧ mob7 (mat [1, 5, 4, 3]) (some 5) = some 6 ∧
      mob7 (mat [1, 5, 4, 3]) (some 6) = some 0 ∧ mob7 (mat [1, 5, 4, 3]) (some 0) = none ∧
      mob7 (mat [1, 5, 4, 3]) (some 1) = some 3 ∧ mob7 (mat [1, 5, 4, 3]) (some 3) = some 2 ∧
      mob7 (mat [1, 5, 4, 3]) (some 2) = some 4 ∧ mob7 (mat [1, 5, 4, 3]) (some 4) = some 1 := by
  decide +kernel

/-- The orbit `{none, 0, 5, 6}` of the minimal loop. -/
def minimalOrbit (t : Option (ZMod 7)) : Prop := t = none ∨ t = some 0 ∨ t = some 5 ∨ t = some 6

instance (t : Option (ZMod 7)) : Decidable (minimalOrbit t) := by
  unfold minimalOrbit; infer_instance

/-- The orbit is invariant, checked by `decide` on the eight points of this one matrix. -/
theorem minimal_loop_orbit :
    ∀ t, minimalOrbit (mob7 (mat [1, 5, 4, 3]) t) ↔ minimalOrbit t := by
  decide +kernel

/-- The walk of the one minimal loop keeps the function `±1/2` of its orbit, of sum zero: no
contraction for this loop list. -/
theorem minimal_loop_invariant (n : ℕ) :
    (walk [mob7 (mat [1, 5, 4, 3])])^[n]
        (fun t => if minimalOrbit t then (1 / 2 : ℝ) else -1 / 2) =
      fun t => if minimalOrbit t then (1 / 2 : ℝ) else -1 / 2 := by
  have h1 : walk [mob7 (mat [1, 5, 4, 3])]
      (fun t => if minimalOrbit t then (1 / 2 : ℝ) else -1 / 2) =
      fun t => if minimalOrbit t then (1 / 2 : ℝ) else -1 / 2 := by
    funext t
    simp only [walk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      minimal_loop_orbit]
  exact Function.iterate_fixed h1 n

theorem minimal_loop_line (n : ℕ) :
    ∀ w ∈ loopWords [[1, 5, 4, 3]] n, line7 (colMod 7 w) = (mob7 (mat [1, 5, 4, 3]))^[n] none := by
  induction n with
  | zero =>
    intro w hw
    simp only [loopWords, List.mem_singleton] at hw
    subst hw
    simp [colMod, line7, den, num]
  | succ n ih =>
    intro w hw
    simp only [loopWords, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at hw
    obtain ⟨w', hw', rfl⟩ := hw
    rw [colMod_append, line7_matVec _ _ (colMod_ne_zero w'), ih w' hw',
      Function.iterate_succ_apply']

/-- One loop gives `7 ∣ den` exactly at the powers `n ≡ 3 (mod 4)`; the period and the three
values are checked by `decide` on this one matrix. -/
theorem minimal_loop_cusp (n : ℕ) :
    ∀ w ∈ loopWords [[1, 5, 4, 3]] n, (7 ∣ den w ↔ n % 4 = 3) := by
  have h4n : (mob7 (mat [1, 5, 4, 3]))^[4] none = none := by decide +kernel
  have hval : ∀ r < 4, ((mob7 (mat [1, 5, 4, 3]))^[r] none = some 0 ↔ r = 3) := by
    decide +kernel
  have hper : ∀ q r, (mob7 (mat [1, 5, 4, 3]))^[4 * q + r] none =
      (mob7 (mat [1, 5, 4, 3]))^[r] none := by
    intro q r
    rw [show 4 * q + r = r + 4 * q by ring, Function.iterate_add_apply, Function.iterate_mul,
      Function.iterate_fixed h4n]
  intro w hw
  rw [← line7_colMod_eq_zero_iff, minimal_loop_line n w hw, ← Nat.div_add_mod n 4, hper]
  have hmod : (4 * (n / 4) + n % 4) % 4 = n % 4 := by omega
  rw [hmod]
  exact hval _ (Nat.mod_lt _ (by norm_num))

end ZarembaSeven
