import ExactUnbalanceEight.Solv

/-! # Nested kernels and one query -/

set_option autoImplicit false

namespace ExactUnbalanceEight

variable {X ι : Type}

/-- The sum of the signs over a set of variables. -/
def sA (χ : X → ι → ℝ) (A : Finset ι) (x : X) : ℝ := ∑ i ∈ A, χ x i

/-- The nested kernel: `P₀(s, s') + ½ ∑ (x_i - x_j)(y_i - y_j) (…)` over ordered pairs of the
remaining variables, recursively. -/
noncomputable def Ker [DecidableEq ι] (χ : X → ι → ℝ) : List (ℝ → ℝ → ℝ) → Finset ι → X → X → ℝ
  | [], _, _, _ => 0
  | P :: Ps, A, x, y => P (sA χ A x) (sA χ A y) + 1 / 2 * ∑ i ∈ A, ∑ j ∈ A,
      (χ x i - χ x j) * (χ y i - χ y j) * Ker χ Ps ((A.erase i).erase j) x y

/-- A level: terms `(c, u, v)` with weight `c` and the amplitude `u(s) + x_l v(s)`. -/
abbrev Level := List (ℝ × (ℝ → ℝ) × (ℝ → ℝ))

/-- The kernel of the part of the state that queries the variable `l`. -/
noncomputable def Mk [DecidableEq ι] (χ : X → ι → ℝ) : List Level → Finset ι → ι → X → X → ℝ
  | [], _, _, _, _ => 0
  | W :: Ws, A, l, x, y => (if l ∈ A then (W.map fun a =>
      a.1 * (a.2.1 (sA χ A x) + χ x l * a.2.2 (sA χ A x)) *
        (a.2.1 (sA χ A y) + χ y l * a.2.2 (sA χ A y))).sum else 0) +
      1 / 2 * ∑ i ∈ A, ∑ j ∈ A,
        (χ x i - χ x j) * (χ y i - χ y j) * Mk χ Ws ((A.erase i).erase j) l x y

/-- The nested kernel before the query, with a carry from the previous level. -/
noncomputable def pre : ℕ → (ℝ → ℝ → ℝ) → List Level → List (ℝ → ℝ → ℝ)
  | _, κ, [] => [κ]
  | m, κ, W :: Ws => (fun s s' => κ s s' + 1 / (m : ℝ) * (W.map fun a =>
      a.1 * (m * a.2.1 s + s * a.2.2 s) * (m * a.2.1 s' + s' * a.2.2 s')).sum) ::
      pre (m - 2) (fun s s' => 1 / (m : ℝ) * (W.map fun a => a.1 * a.2.2 s * a.2.2 s').sum) Ws

/-- The exchange of `u` and `v`: the effect of the query. -/
def swap (W : Level) : Level := W.map fun a => (a.1, a.2.2, a.2.1)

/-- The signs are `±1`. -/
def IsSign (χ : X → ι → ℝ) : Prop := ∀ x i, χ x i = 1 ∨ χ x i = -1

theorem IsSign.sq {χ : X → ι → ℝ} (hχ : IsSign χ) (x : X) (i : ι) : χ x i * χ x i = 1 := by
  rcases hχ x i with h | h <;> rw [h] <;> norm_num

theorem sA_erase [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {A : Finset ι} {i j : ι}
    (hi : i ∈ A) (hj : j ∈ A) {x : X} (h : χ x i - χ x j ≠ 0) :
    sA χ ((A.erase i).erase j) x = sA χ A x := by
  have hij : i ≠ j := by
    rintro rfl
    exact h (sub_self _)
  have h1 : χ x i + χ x j = 0 := by
    have : (χ x i - χ x j) * (χ x i + χ x j) = 0 := by
      ring_nf
      rw [pow_two, pow_two, hχ.sq, hχ.sq]
      ring
    exact (mul_eq_zero.1 this).resolve_left h
  have h2 : j ∈ A.erase i := Finset.mem_erase.2 ⟨hij.symm, hj⟩
  unfold sA
  rw [← Finset.add_sum_erase A (fun i => χ x i) hi, ← Finset.add_sum_erase _ (fun i => χ x i) h2]
  linarith

theorem card_erase_erase [DecidableEq ι] {A : Finset ι} {i j : ι} (hi : i ∈ A) (hj : j ∈ A)
    (hij : i ≠ j) :
    ((A.erase i).erase j).card = A.card - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, hj⟩), Finset.card_erase_of_mem hi]
  omega

theorem pair_sum (A : Finset ι) (a b : ι → ℝ) :
    1 / 2 * ∑ i ∈ A, ∑ j ∈ A, (a i - a j) * (b i - b j) =
      (A.card : ℝ) * ∑ i ∈ A, a i * b i - (∑ i ∈ A, a i) * ∑ i ∈ A, b i := by
  have h : ∀ i ∈ A, ∑ j ∈ A, (a i - a j) * (b i - b j) =
      (A.card : ℝ) * (a i * b i) - a i * ∑ j ∈ A, b j - b i * ∑ j ∈ A, a j +
        ∑ j ∈ A, a j * b j := by
    intro i _
    have : ∀ j ∈ A, (a i - a j) * (b i - b j) =
        a i * b i - a i * b j - b i * a j + a j * b j := fun j _ => by ring
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- The identity of one level. -/
theorem level_identity (A : Finset ι) (a b : ι → ℝ) (s s' : ℝ) (hs : s = ∑ i ∈ A, a i)
    (hs' : s' = ∑ i ∈ A, b i) (W : Level) :
    ∑ l ∈ A, (W.map fun w => w.1 * (w.2.1 s + a l * w.2.2 s) * (w.2.1 s' + b l * w.2.2 s')).sum =
      1 / (A.card : ℝ) * (W.map fun w =>
        w.1 * (A.card * w.2.1 s + s * w.2.2 s) * (A.card * w.2.1 s' + s' * w.2.2 s')).sum +
      1 / 2 * (∑ i ∈ A, ∑ j ∈ A, (a i - a j) * (b i - b j)) *
        (1 / (A.card : ℝ) * (W.map fun w => w.1 * w.2.2 s * w.2.2 s').sum) := by
  rw [pair_sum, ← hs, ← hs']
  by_cases hA : A.card = 0
  · rw [Finset.card_eq_zero] at hA
    subst hA
    simp
  have hm : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hA
  induction W with
  | nil => simp
  | cons w W ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [ih]
    have h1 : ∑ l ∈ A, w.1 * (w.2.1 s + a l * w.2.2 s) * (w.2.1 s' + b l * w.2.2 s') =
        w.1 * (A.card * w.2.1 s * w.2.1 s' + w.2.1 s * w.2.2 s' * s' + w.2.2 s * w.2.1 s' * s +
          w.2.2 s * w.2.2 s' * ∑ i ∈ A, a i * b i) := by
      have : ∀ l ∈ A, w.1 * (w.2.1 s + a l * w.2.2 s) * (w.2.1 s' + b l * w.2.2 s') =
          w.1 * (w.2.1 s * w.2.1 s') + w.1 * w.2.1 s * w.2.2 s' * b l +
            w.1 * w.2.2 s * w.2.1 s' * a l + w.1 * w.2.2 s * w.2.2 s' * (a l * b l) :=
        fun l _ => by ring
      rw [Finset.sum_congr rfl this]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      rw [← hs, ← hs']
      ring
    rw [h1]
    field_simp
    ring

/-- **One query.** The parts of the state sum up to the nested kernel before the query. -/
theorem onestep [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) (Ws : List Level) :
    ∀ (A : Finset ι) (κ : ℝ → ℝ → ℝ) (x y : X),
      ∑ l, Mk χ Ws A l x y + κ (sA χ A x) (sA χ A y) = Ker χ (pre A.card κ Ws) A x y := by
  induction Ws with
  | nil => intro A κ x y; simp [Mk, pre, Ker]
  | cons W Ws ih =>
    intro A κ x y
    simp only [Mk, pre, Ker]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∀ i ∈ A, ∑ l, ∑ j ∈ A, (χ x i - χ x j) * (χ y i - χ y j) *
        Mk χ Ws ((A.erase i).erase j) l x y =
        ∑ j ∈ A, (χ x i - χ x j) * (χ y i - χ y j) *
          (Ker χ (pre (A.card - 2) (fun s s' => 1 / (A.card : ℝ) *
            (W.map fun a => a.1 * a.2.2 s * a.2.2 s').sum) Ws) ((A.erase i).erase j) x y -
            1 / (A.card : ℝ) *
              (W.map fun a => a.1 * a.2.2 (sA χ A x) * a.2.2 (sA χ A y)).sum) := by
      intro i hi
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.mul_sum]
      by_cases hx : χ x i - χ x j = 0
      · rw [hx]; ring
      by_cases hy : χ y i - χ y j = 0
      · rw [hy]; ring
      have hij : i ≠ j := by
        rintro rfl
        exact hx (sub_self _)
      rw [← card_erase_erase hi hj hij, ← ih, sA_erase hχ hi hj hx, sA_erase hχ hi hj hy,
        add_sub_cancel_right]
    rw [Finset.sum_congr rfl h1]
    have h2 : ∑ l, (if l ∈ A then (W.map fun a =>
        a.1 * (a.2.1 (sA χ A x) + χ x l * a.2.2 (sA χ A x)) *
          (a.2.1 (sA χ A y) + χ y l * a.2.2 (sA χ A y))).sum else 0) =
        ∑ l ∈ A, (W.map fun a =>
          a.1 * (a.2.1 (sA χ A x) + χ x l * a.2.2 (sA χ A x)) *
            (a.2.1 (sA χ A y) + χ y l * a.2.2 (sA χ A y))).sum := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h2, level_identity A (χ x) (χ y) (sA χ A x) (sA χ A y) rfl rfl W]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring

theorem isGram_list (L : List (X → X → ℝ)) (h : ∀ K ∈ L, IsGram K) :
    IsGram fun x y => (L.map fun K => K x y).sum := by
  induction L with
  | nil => simpa using isGram_zero
  | cons K L ih =>
    have := (h K List.mem_cons_self).add (ih fun M hM => h M (List.mem_cons_of_mem _ hM))
    simpa using this

/-- Nonnegative weights. -/
def Nonneg (Ws : List Level) : Prop := ∀ W ∈ Ws, ∀ a ∈ W, 0 ≤ a.1

theorem isGram_Mk [DecidableEq ι] (χ : X → ι → ℝ) (Ws : List Level) (hW : Nonneg Ws) :
    ∀ (A : Finset ι) (l : ι), IsGram (Mk χ Ws A l) := by
  induction Ws with
  | nil => intro A l; exact isGram_zero
  | cons W Ws ih =>
    intro A l
    refine IsGram.add (K := fun x y => if l ∈ A then (W.map fun a =>
      a.1 * (a.2.1 (sA χ A x) + χ x l * a.2.2 (sA χ A x)) *
        (a.2.1 (sA χ A y) + χ y l * a.2.2 (sA χ A y))).sum else 0) ?_ ?_
    · by_cases hl : l ∈ A
      · simp only [if_pos hl]
        have := isGram_list (W.map fun a => fun x y =>
          a.1 * (a.2.1 (sA χ A x) + χ x l * a.2.2 (sA χ A x)) *
            (a.2.1 (sA χ A y) + χ y l * a.2.2 (sA χ A y))) (by
          intro K hK
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hK
          have h1 := (isGram_rank_one fun x =>
            a.2.1 (sA χ A x) + χ x l * a.2.2 (sA χ A x)).smul (hW W List.mem_cons_self a ha)
          simpa only [mul_assoc] using h1)
        simpa only [List.map_map, Function.comp_def] using this
      · simp only [if_neg hl]
        exact isGram_zero
    · refine (isGram_sum A _ fun i _ => isGram_sum A _ fun j _ => ?_).smul (by norm_num)
      exact (ih (fun V hV => hW V (List.mem_cons_of_mem _ hV)) _ l).congr fun x => χ x i - χ x j

theorem Mk_swap [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) (Ws : List Level) :
    ∀ (A : Finset ι) (l : ι) (x y : X),
      χ x l * χ y l * Mk χ Ws A l x y = Mk χ (Ws.map swap) A l x y := by
  induction Ws with
  | nil => intro A l x y; simp [Mk]
  | cons W Ws ih =>
    intro A l x y
    simp only [Mk, List.map_cons, swap, List.map_map, Function.comp_def]
    rw [mul_add]
    congr 1
    · by_cases hl : l ∈ A
      · simp only [if_pos hl]
        rw [← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun a _ => ?_
        have hx := hχ.sq x l
        have hy := hχ.sq y l
        have e : χ x l * χ y l * (a.1 * (a.2.1 (sA χ A x) + χ x l * a.2.2 (sA χ A x)) *
            (a.2.1 (sA χ A y) + χ y l * a.2.2 (sA χ A y))) =
            a.1 * (χ x l * a.2.1 (sA χ A x) + (χ x l * χ x l) * a.2.2 (sA χ A x)) *
              (χ y l * a.2.1 (sA χ A y) + (χ y l * χ y l) * a.2.2 (sA χ A y)) := by ring
        rw [e, hx, hy]
        ring
      · simp [if_neg hl]
    · rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← ih]
      ring

/-- **The step.** -/
theorem solv_step [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    {T : ℕ} (A : Finset ι) (h : X → ℝ) (Ws : List Level) (hW : Nonneg Ws)
    (hS : Solv χ f T fun x y =>
      h x * h y * Ker χ (pre A.card (fun _ _ => 0) (Ws.map swap)) A x y) :
    Solv χ f (T + 1) fun x y => h x * h y * Ker χ (pre A.card (fun _ _ => 0) Ws) A x y := by
  refine ⟨fun i x y => match i with
    | none => 0
    | some l => h x * h y * Mk χ Ws A l x y, fun i => ?_, fun x y => ?_, ?_⟩
  · cases i with
    | none => exact isGram_zero
    | some l => exact (isGram_Mk χ Ws hW A l).congr h
  · have e := onestep hχ Ws A (fun _ _ => 0) x y
    rw [add_zero] at e
    rw [Fintype.sum_option, zero_add, ← Finset.mul_sum, e]
  · refine hS.of_eq fun x y => ?_
    have e := onestep hχ (Ws.map swap) A (fun _ _ => 0) x y
    rw [add_zero] at e
    rw [Fintype.sum_option, mul_zero, zero_add, ← e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Mk_swap hχ]
    simp only [sgn]
    ring

end ExactUnbalanceEight
