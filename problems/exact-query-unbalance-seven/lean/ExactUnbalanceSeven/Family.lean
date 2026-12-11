import ExactUnbalanceSeven.Nested

/-! # The recursion of Ambainis, Iraids and Nagaj -/

set_option autoImplicit false

namespace ExactUnbalanceSeven

variable {X ι : Type}

/-- The function to be computed: the sum of all signs is `d` or `-d`. -/
def IsUnb [Fintype ι] (χ : X → ι → ℝ) (f : X → Bool) (d : ℕ) : Prop :=
  ∀ x, f x = true ↔ (sA χ Finset.univ x) ^ 2 = (d : ℝ) ^ 2

/-- The states of the subroutine: `s s' + γ · ½ ∑ (x_i - x_j)(y_i - y_j)`. -/
def R [Fintype ι] [DecidableEq ι] (χ : X → ι → ℝ) (f : X → Bool) (m : ℕ) (γ : ℝ) (T : ℕ) : Prop :=
  ∀ (A : Finset ι) (h : X → ℝ), A.card = m →
    (∀ x, h x ≠ 0 → sA χ Finset.univ x = sA χ A x) →
      Solv χ f T fun x y => h x * h y * Ker χ [fun s s' => s * s', fun _ _ => γ] A x y

/-- The main routine on `m` variables. -/
def U [Fintype ι] (χ : X → ι → ℝ) (f : X → Bool) (m : ℕ) (T : ℕ) : Prop :=
  ∀ (A : Finset ι) (h : X → ℝ), A.card = m →
    (∀ x, h x ≠ 0 → sA χ Finset.univ x = sA χ A x) → Solv χ f T fun x y => h x * h y

theorem Ker_append_zero [DecidableEq ι] (χ : X → ι → ℝ) (Ps : List (ℝ → ℝ → ℝ)) :
    ∀ (A : Finset ι) (x y : X), Ker χ (Ps ++ [fun _ _ => 0]) A x y = Ker χ Ps A x y := by
  induction Ps with
  | nil => intro A x y; simp [Ker]
  | cons P Ps ih =>
    intro A x y
    simp only [List.cons_append, Ker, ih]

/-- A sum over pairs of variables is solvable if every branch is. -/
theorem solv_pairs [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    {T : ℕ} (A : Finset ι) (h : X → ℝ) (hh : ∀ x, h x ≠ 0 → sA χ Finset.univ x = sA χ A x)
    (K : Finset ι → X → X → ℝ)
    (hK : ∀ (B : Finset ι) (g : X → ℝ), B.card = A.card - 2 →
      (∀ x, g x ≠ 0 → sA χ Finset.univ x = sA χ B x) → Solv χ f T fun x y => g x * g y * K B x y) :
    Solv χ f T fun x y => h x * h y * (1 / 2 * ∑ i ∈ A, ∑ j ∈ A,
      (χ x i - χ x j) * (χ y i - χ y j) * K ((A.erase i).erase j) x y) := by
  have h1 : Solv χ f T fun x y => ∑ i ∈ A, ∑ j ∈ A,
      h x * h y * ((χ x i - χ x j) * (χ y i - χ y j) * K ((A.erase i).erase j) x y) := by
    refine solv_sum A T _ fun i hi => solv_sum A T _ fun j hj => ?_
    by_cases hij : i = j
    · subst hij
      refine (solv_zero T).of_eq fun x y => ?_
      ring
    · refine (hK ((A.erase i).erase j) (fun x => h x * (χ x i - χ x j))
        (card_erase_erase hi hj hij) fun x hx => ?_).of_eq fun x y => by ring
      have hx1 := left_ne_zero_of_mul hx
      have hx2 := right_ne_zero_of_mul hx
      rw [hh x hx1, sA_erase hχ hi hj hx2]
  refine (h1.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).of_eq fun x y => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A kernel `c (s² - d²)(s'² - d²)` is decided without queries. -/
theorem solv_factor [Fintype ι] {χ : X → ι → ℝ} {f : X → Bool} {d : ℕ} (hf : IsUnb χ f d)
    (T : ℕ)
    (A : Finset ι) (h : X → ℝ) (hh : ∀ x, h x ≠ 0 → sA χ Finset.univ x = sA χ A x) {c : ℝ}
    (hc : 0 ≤ c) :
    Solv χ f T fun x y => h x * h y *
      (c * (sA χ A x ^ 2 - (d : ℝ) ^ 2) * (sA χ A y ^ 2 - (d : ℝ) ^ 2)) := by
  refine Solv.mono (Nat.zero_le T) (T := 0) ⟨?_, fun x y hxy => ?_⟩
  · have := ((isGram_rank_one fun x => sA χ A x ^ 2 - (d : ℝ) ^ 2).smul hc).congr h
    simpa only [mul_assoc] using this
  · have key : ∀ x, f x = true → h x * (sA χ A x ^ 2 - (d : ℝ) ^ 2) = 0 := by
      intro x hx
      by_cases h0 : h x = 0
      · rw [h0, zero_mul]
      · rw [← hh x h0, (hf x).1 hx, sub_self, mul_zero]
    have e : h x * h y * (c * (sA χ A x ^ 2 - (d : ℝ) ^ 2) * (sA χ A y ^ 2 - (d : ℝ) ^ 2)) =
        c * (h x * (sA χ A x ^ 2 - (d : ℝ) ^ 2)) * (h y * (sA χ A y ^ 2 - (d : ℝ) ^ 2)) := by
      ring
    beta_reduce
    rw [e]
    cases hx : f x with
    | true => rw [key x hx]; ring
    | false =>
      have hy : f y = true := by
        cases hy : f y with
        | true => rfl
        | false => exact absurd (hx.trans hy.symm) hxy
      rw [key y hy]
      ring

/-- The constant of the recursion. -/
noncomputable def next (d m γ : ℝ) : ℝ :=
  (m ^ 2 * (m - 2) ^ 2 * (γ / (1 - γ)) + d ^ 4) / (m ^ 2 - d ^ 2) ^ 2

/-- **The recursive step of the subroutine** (Lemma 4 of the source). -/
theorem R_succ [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    {d : ℕ} (hf : IsUnb χ f d) {m : ℕ} (hm : d < m) (hm2 : 2 < m) {γ : ℝ} (h0 : 0 ≤ γ)
    (h1 : γ < 1) {T : ℕ}
    (hR : R χ f (m - 2) γ T) : R χ f m (next d m γ) (T + 1) := by
  have hm2' : (2 : ℝ) < m := by exact_mod_cast hm2
  intro A h hA hh
  have hm' : (d : ℝ) < m := by exact_mod_cast hm
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hcast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hd : (m : ℝ) ^ 2 - (d : ℝ) ^ 2 ≠ 0 := by
    nlinarith [mul_pos (sub_pos.2 hm') (by linarith : (0 : ℝ) < m + d)]
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hm2 : (m : ℝ) - 2 ≠ 0 := by linarith
  have hg : 1 - γ ≠ 0 := by linarith
  set q : ℝ := (m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - (d : ℝ) ^ 2) ^ 2 with hq
  set p : ℝ := q * (γ / (1 - γ)) with hp
  have hq0 : 0 ≤ q := by positivity
  have hp0 : 0 ≤ p := mul_nonneg hq0 (div_nonneg h0 (by linarith))
  have hpq : p = (q + p) * γ := by
    rw [hp]
    field_simp
    ring
  let Ws : List Level := [[(m * q, fun s => s, fun _ => -((d : ℝ) ^ 2 / m))],
    [((m - 2) * p, fun _ => 1, fun _ => 0)]]
  have hW : Nonneg Ws := by
    intro W hW a ha
    simp only [Ws, List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl
    · rw [List.mem_singleton.1 ha]
      exact mul_nonneg (by linarith) hq0
    · rw [List.mem_singleton.1 ha]
      exact mul_nonneg (by linarith) hp0
  have e1 : ∀ x y, Ker χ (pre A.card (fun _ _ => 0) Ws) A x y =
      Ker χ [fun s s' => s * s', fun _ _ => next d m γ] A x y := by
    intro x y
    rw [hA]
    have : pre m (fun _ _ => 0) Ws =
        [fun s s' => s * s', fun _ _ => next d m γ] ++ [fun _ _ => 0] := by
      simp only [Ws, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcast,
        List.cons_append, List.nil_append, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩
      · funext s s'
        rw [hq]
        field_simp
        ring
      · funext s s'
        rw [next, hp, hq]
        field_simp
        ring
      · funext s s'
        ring
    rw [this, Ker_append_zero]
  have e2 : ∀ x y, Ker χ (pre A.card (fun _ _ => 0) (Ws.map swap)) A x y =
      q * (sA χ A x ^ 2 - (d : ℝ) ^ 2) * (sA χ A y ^ 2 - (d : ℝ) ^ 2) + 1 / 2 * ∑ i ∈ A, ∑ j ∈ A,
        (χ x i - χ x j) * (χ y i - χ y j) *
          ((q + p) * Ker χ [fun s s' => s * s', fun _ _ => γ] ((A.erase i).erase j) x y) := by
    intro x y
    rw [hA]
    have : pre m (fun _ _ => 0) (Ws.map swap) =
        [fun s s' => q * (s ^ 2 - (d : ℝ) ^ 2) * (s' ^ 2 - (d : ℝ) ^ 2),
          fun s s' => (q + p) * (s * s'),
          fun _ _ => (q + p) * γ] := by
      simp only [Ws, pre, swap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcast,
        List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩
      · funext s s'
        field_simp
        ring
      · funext s s'
        field_simp
        ring
      · funext s s'
        rw [← hpq]
        field_simp
        ring
    rw [this]
    simp only [Ker, mul_zero, Finset.sum_const_zero, add_zero]
    congr 2
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have e3 : ∑ k ∈ (A.erase i).erase j, ∑ l ∈ (A.erase i).erase j,
        (χ x k - χ x l) * (χ y k - χ y l) * ((q + p) * γ) =
        (q + p) * ∑ k ∈ (A.erase i).erase j, ∑ l ∈ (A.erase i).erase j,
          (χ x k - χ x l) * (χ y k - χ y l) * γ := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [e3]
    ring
  have hS : Solv χ f T fun x y =>
      h x * h y * Ker χ (pre A.card (fun _ _ => 0) (Ws.map swap)) A x y := by
    have s1 := solv_factor hf T A h hh hq0
    have s2 := solv_pairs hχ A h hh
      (fun B x y => (q + p) * Ker χ [fun s s' => s * s', fun _ _ => γ] B x y)
      fun B g hB hg' => by
        refine ((hR B g (by rw [hB, hA]) hg').smul (add_nonneg hq0 hp0)).of_eq fun x y => ?_
        ring
    refine (s1.add s2).of_eq fun x y => ?_
    rw [e2]
    ring
  refine (solv_step hχ A h Ws hW hS).of_eq fun x y => ?_
  rw [e1]

/-- **The step of the main routine** (Lemma 5 of the source). -/
theorem U_succ [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {m : ℕ}
    (hm : 0 < m) {γ : ℝ} (h1 : γ ≤ 1) {T : ℕ} (hR : R χ f m γ T) (hU : U χ f (m - 2) T) :
    U χ f m (T + 1) := by
  intro A h hA hh
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    linarith
  let Ws : List Level := [[(1 / m, fun _ => 1, fun _ => 0)]]
  have hW : Nonneg Ws := by
    intro W hW a ha
    rw [List.mem_singleton.1 hW] at ha
    rw [List.mem_singleton.1 ha]
    positivity
  have e1 : ∀ x y, Ker χ (pre A.card (fun _ _ => 0) Ws) A x y = 1 := by
    intro x y
    rw [hA]
    have : pre m (fun _ _ => 0) Ws = [fun _ _ => 1] ++ [fun _ _ => 0] := by
      simp only [Ws, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.cons_append, List.nil_append, List.cons.injEq, and_true]
      refine ⟨?_, ?_⟩
      · funext s s'
        field_simp
        ring
      · funext s s'
        ring
    rw [this, Ker_append_zero]
    simp [Ker]
  have e2 : ∀ x y, Ker χ (pre A.card (fun _ _ => 0) (Ws.map swap)) A x y =
      1 / (m : ℝ) ^ 2 * Ker χ [fun s s' => s * s', fun _ _ => γ] A x y +
        1 / (m : ℝ) ^ 2 * (1 - γ) * (1 / 2 * ∑ i ∈ A, ∑ j ∈ A,
          (χ x i - χ x j) * (χ y i - χ y j) * 1) := by
    intro x y
    rw [hA]
    have : pre m (fun _ _ => 0) (Ws.map swap) =
        [fun s s' => 1 / (m : ℝ) ^ 2 * (s * s'), fun _ _ => 1 / (m : ℝ) ^ 2] := by
      simp only [Ws, pre, swap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.cons.injEq, and_true]
      refine ⟨?_, ?_⟩
      · funext s s'
        field_simp
        ring
      · funext s s'
        field_simp
        ring
    rw [this]
    simp only [Ker, mul_zero, add_zero, Finset.sum_const_zero, mul_one, ← Finset.sum_mul]
    ring
  have hS : Solv χ f T fun x y =>
      h x * h y * Ker χ (pre A.card (fun _ _ => 0) (Ws.map swap)) A x y := by
    have s1 := (hR A h hA hh).smul (show (0 : ℝ) ≤ 1 / (m : ℝ) ^ 2 by positivity)
    have s2 := (solv_pairs hχ A h hh (fun _ _ _ => 1) fun B g hB hg' =>
      (hU B g (by rw [hB, hA]) hg').of_eq fun x y => by ring).smul
        (show (0 : ℝ) ≤ 1 / (m : ℝ) ^ 2 * (1 - γ) from
          mul_nonneg (by positivity) (by linarith))
    refine (s1.add s2).of_eq fun x y => ?_
    rw [e2]
    ring
  refine (solv_step hχ A h Ws hW hS).of_eq fun x y => ?_
  rw [e1, mul_one]

theorem U_mono [Fintype ι] {χ : X → ι → ℝ} {f : X → Bool} {m T T' : ℕ} (hT : T ≤ T')
    (hU : U χ f m T) : U χ f m T' := fun A h hA hh => (hU A h hA hh).mono hT

theorem abs_sA_le {χ : X → ι → ℝ} (hχ : IsSign χ) (A : Finset ι) (x : X) :
    |sA χ A x| ≤ A.card := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ A, |χ x i| = 1 := by
    intro i _
    rcases hχ x i with h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl this]
  simp

/-- With fewer than `d` variables the function is constant. -/
theorem U_zero [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {d : ℕ}
    (hf : IsUnb χ f d) {m : ℕ} (hm : m < d) : U χ f m 0 := by
  intro A h hA hh
  refine ⟨isGram_rank_one h, fun x y hxy => ?_⟩
  have key : ∀ x, f x = true → h x = 0 := by
    intro x hx
    by_contra h0
    have h1 := (hf x).1 hx
    rw [hh x h0] at h1
    have h2 := abs_sA_le hχ A x
    rw [hA] at h2
    have h3 : (m : ℝ) < d := by exact_mod_cast hm
    have h4 : |sA χ A x| < d := lt_of_le_of_lt h2 h3
    have h5 := sq_abs (sA χ A x)
    nlinarith [abs_nonneg (sA χ A x)]
  change h x * h y = 0
  cases hx : f x with
  | true => rw [key x hx, zero_mul]
  | false =>
    cases hy : f y with
    | true => rw [key y hy, mul_zero]
    | false => exact absurd (hx.trans hy.symm) hxy

end ExactUnbalanceSeven
