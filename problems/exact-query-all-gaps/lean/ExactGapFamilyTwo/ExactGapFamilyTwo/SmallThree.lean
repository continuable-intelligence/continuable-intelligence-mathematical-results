import ExactGapFamilyTwo.Small

/-!
# The gap `d = 3` for every number of variables

The base is the two-query subroutine `R(5, 1/112, 2)` of Ambainis, Iraids and Nagaj (Lemma 6 of
the source), written in the nested-level calculus of `solv_step`. A level term `(c, u, v)` is the
amplitude `u(s) + x_l v(s)` with weight `c`; the two queries use

* `lvA`: `(289/1280, s, -5/17)` at level 0 and `(3/1792, 1, 0)` at level 1, whose nested kernel
  before the query is `s s' + 1/112 · ½ ∑ (x_i - x_j)(y_i - y_j)`;
* `lvB`: `(1/320, 5/2 s² - 5/2, -4 s)` at level 0 and `(27/1792, s, -1/3)` at level 1, whose kernel
  before the query is the kernel of `lvA` after its query.

After the second query the kernel is `finB`, that is
`[s(s² - 9) s'(s'² - 9)/256, (s² - 1)(s'² - 1)/112, 9 s s'/1792]`: level 0 vanishes on accepted
inputs (`s² = 9`), level 1 on rejected pairs (`s² = 1` on the three remaining signs), and the
pairs of pairs vanish on accepted inputs, so the kernel separates.
The constants solve the coefficient equations of the two steps (unique solution with
`c11 = 2 c10 - 4`, `c10 = 5`, `c13 = 2/3`).

From the base, four exact steps of `R_succ` reach `R(13, 32967/625312, 6)`, and from `m = 15` the
envelope `γ ≤ 2/(m + 9)` is carried by `env_three` (its numerator at `m = 15 + t` is
`28 t³ + 927 t² + 7938 t + 2160`). With `U_succ` and `U(3, 2)` (`U_equality`) this gives the
column of the gap `d = 3`, for every `j`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

variable {X ι : Type}

/-- The levels of the first query of `R(5, 1/112, 2)`. -/
noncomputable def lvA : List Level :=
  [[(289 / 1280, fun s => s, fun _ => -5 / 17)], [(3 / 1792, fun _ => 1, fun _ => 0)]]

/-- The levels of the second query of `R(5, 1/112, 2)`. -/
noncomputable def lvB : List Level :=
  [[(1 / 320, fun s => 5 / 2 * s ^ 2 - 5 / 2, fun s => -4 * s)],
    [(27 / 1792, fun s => s, fun _ => -1 / 3)]]

theorem nonneg_lvA : Nonneg lvA := by
  intro W hW a ha
  simp only [lvA, List.mem_cons, List.not_mem_nil, or_false] at hW
  rcases hW with rfl | rfl <;> rw [List.mem_singleton.1 ha] <;> norm_num

theorem nonneg_lvB : Nonneg lvB := by
  intro W hW a ha
  simp only [lvB, List.mem_cons, List.not_mem_nil, or_false] at hW
  rcases hW with rfl | rfl <;> rw [List.mem_singleton.1 ha] <;> norm_num

theorem nonneg_lvB_swap : Nonneg (lvB.map swap) := by
  intro W hW a ha
  simp only [lvB, swap, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hW
  rcases hW with rfl | rfl <;> (rw [List.mem_singleton.1 ha]; norm_num)

/-- Before the first query: the kernel of `R(5, 1/112, ·)`. -/
theorem pre_lvA : pre 5 (fun _ _ => 0) lvA =
    [fun s s' => s * s', fun _ _ => 1 / 112] ++ [fun _ _ => 0] := by
  simp only [lvA, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> funext s s' <;> (norm_num; try ring)

/-- After the first query is before the second. -/
theorem pre_lvA_swap : pre 5 (fun _ _ => 0) (lvA.map swap) = pre 5 (fun _ _ => 0) lvB := by
  simp only [lvA, lvB, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> funext s s' <;> norm_num <;> ring

/-- The kernel after the second query. -/
noncomputable def finB : List (ℝ → ℝ → ℝ) :=
  [fun s s' => 1 / 256 * (s * (s ^ 2 - 9)) * (s' * (s' ^ 2 - 9)),
    fun s s' => 1 / 112 * (s ^ 2 - 1) * (s' ^ 2 - 1), fun s s' => 9 / 1792 * s * s']

theorem finB_symm : ∀ P ∈ finB, ∀ s s', P s s' = P s' s := by
  intro P hP s s'
  simp only [finB, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl <;> ring

/-- After the second query. -/
theorem pre_lvB_swap : pre 5 (fun _ _ => 0) (lvB.map swap) = finB := by
  simp only [finB, lvB, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> funext s s' <;> norm_num <;> ring

/-- A nested kernel of symmetric functions is symmetric. -/
theorem Ker_symm [DecidableEq ι] (χ : X → ι → ℝ) :
    ∀ (Ps : List (ℝ → ℝ → ℝ)), (∀ P ∈ Ps, ∀ s s', P s s' = P s' s) →
      ∀ (A : Finset ι) (x y : X), Ker χ Ps A x y = Ker χ Ps A y x
  | [], _, _, _, _ => rfl
  | P :: Ps, hP, A, x, y => by
    simp only [Ker]
    rw [hP P (by simp)]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Ker_symm χ Ps (fun Q hQ => hP Q (List.mem_cons_of_mem _ hQ))]
    ring

/-- On five signs with `s² = 9`, two disjoint differing pairs do not exist. -/
theorem acc_pairs [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {A : Finset ι}
    (hA : A.card = 5) {z : X} (hz : sA χ A z ^ 2 = 9) {i j k l : ι} (hi : i ∈ A) (hj : j ∈ A)
    (hk : k ∈ (A.erase i).erase j) (hl : l ∈ (A.erase i).erase j) :
    (χ z i - χ z j) * (χ z k - χ z l) = 0 := by
  by_contra hne
  have h1 : χ z i - χ z j ≠ 0 := left_ne_zero_of_mul hne
  have h2 : χ z k - χ z l ≠ 0 := right_ne_zero_of_mul hne
  have hij : i ≠ j := by rintro rfl; exact h1 (sub_self _)
  have hkl : k ≠ l := by rintro rfl; exact h2 (sub_self _)
  have e1 := sA_erase hχ hi hj h1
  have e2 := sA_erase hχ hk hl h2
  have hc : ((((A.erase i).erase j).erase k).erase l).card = 1 := by
    rw [card_erase_erase hk hl hkl, card_erase_erase hi hj hij, hA]
  have hb := abs_sA_le hχ ((((A.erase i).erase j).erase k).erase l) z
  rw [hc, e2, e1, Nat.cast_one] at hb
  have hsq : sA χ A z ^ 2 ≤ 1 := by
    have := sq_abs (sA χ A z)
    nlinarith [abs_nonneg (sA χ A z)]
  linarith

/-- On five signs with `s² ≠ 9`, a differing pair leaves three signs with sum `±1`. -/
theorem rej_pair [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {A : Finset ι}
    (hA : A.card = 5) {z : X} (hz : sA χ A z ^ 2 ≠ 9) {i j : ι} (hi : i ∈ A) (hj : j ∈ A) :
    (χ z i - χ z j) * (sA χ ((A.erase i).erase j) z ^ 2 - 1) = 0 := by
  by_cases h1 : χ z i - χ z j = 0
  · rw [h1, zero_mul]
  have hij : i ≠ j := by rintro rfl; exact h1 (sub_self _)
  have e1 := sA_erase hχ hi hj h1
  have h3 := sum_three_signs hχ (A := (A.erase i).erase j)
    (by rw [card_erase_erase hi hj hij, hA]) z
  rw [e1] at h3 ⊢
  have h9 : sA χ A z ^ 2 - 9 ≠ 0 := sub_ne_zero.2 hz
  rw [(mul_eq_zero.1 h3).resolve_right h9, mul_zero]

/-- The final kernel vanishes between an accepted and a rejected input. -/
theorem fin_zero [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {A : Finset ι}
    (hA : A.card = 5) {a r : X} (ha : sA χ A a ^ 2 = 9) (hr : sA χ A r ^ 2 ≠ 9) :
    Ker χ finB A a r = 0 := by
  simp only [finB, Ker, mul_zero, Finset.sum_const_zero, add_zero]
  have h0 : sA χ A a * (sA χ A a ^ 2 - 9) = 0 := by rw [ha, sub_self, mul_zero]
  rw [h0, mul_zero, zero_mul, zero_add]
  rw [Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j hj => ?_)), mul_zero]
  have hr1 := rej_pair hχ hA hr hi hj
  have hin : (χ a i - χ a j) * ∑ k ∈ (A.erase i).erase j, ∑ l ∈ (A.erase i).erase j,
      (χ a k - χ a l) * (χ r k - χ r l) *
        (9 / 1792 * sA χ ((((A.erase i).erase j).erase k).erase l) a *
          sA χ ((((A.erase i).erase j).erase k).erase l) r) = 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun l hl => ?_
    have := acc_pairs hχ hA ha hi hj hk hl
    linear_combination (χ r k - χ r l) * (9 / 1792 *
      sA χ ((((A.erase i).erase j).erase k).erase l) a *
        sA χ ((((A.erase i).erase j).erase k).erase l) r) * this
  linear_combination (χ a i - χ a j) * (1 / 112 * (sA χ ((A.erase i).erase j) a ^ 2 - 1)) *
    hr1 + (χ r i - χ r j) * (1 / 2) * hin

/-- **The base `R(5, 1/112, 2)`** at the gap `3` (Lemma 6 of the source): two queries. -/
theorem R_five_gapThree [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ)
    {f : X → Bool} (hf : IsUnb χ f 3) : R χ f 5 (1 / 112) 2 := by
  intro A h hA hh
  have hacc : ∀ x, f x = true → h x ≠ 0 → sA χ A x ^ 2 = 9 := by
    intro x hx h0
    rw [← hh x h0, (hf x).1 hx]
    norm_num
  have hrej : ∀ y, f y = false → h y ≠ 0 → sA χ A y ^ 2 ≠ 9 := by
    intro y hy h0 h9
    have h5 : f y = true := (hf y).2 (by rw [hh y h0, h9]; norm_num)
    rw [hy] at h5
    exact Bool.false_ne_true h5
  have hS0 : Solv χ f 0 fun x y =>
      h x * h y * Ker χ (pre A.card (fun _ _ => 0) (lvB.map swap)) A x y := by
    refine ⟨?_, fun x y hxy => ?_⟩
    · have e : (fun x y => h x * h y * Ker χ (pre A.card (fun _ _ => 0) (lvB.map swap)) A x y) =
          fun x y => h x * h y * ∑ l, Mk χ (lvB.map swap) A l x y := by
        funext x y
        rw [← onestep hχ (lvB.map swap) A (fun _ _ => 0) x y, add_zero]
      rw [e]
      exact (isGram_sum Finset.univ _ fun l _ => isGram_Mk χ _ nonneg_lvB_swap A l).congr h
    · beta_reduce
      by_cases hx0 : h x = 0
      · rw [hx0, zero_mul, zero_mul]
      by_cases hy0 : h y = 0
      · rw [hy0, mul_zero, zero_mul]
      rw [hA, pre_lvB_swap]
      cases hfx : f x with
      | true =>
        have hfy : f y = false := by
          cases hfy : f y with
          | true => exact absurd (hfx.trans hfy.symm) hxy
          | false => rfl
        rw [fin_zero hχ hA (hacc x hfx hx0) (hrej y hfy hy0), mul_zero]
      | false =>
        have hfy : f y = true := by
          cases hfy : f y with
          | true => rfl
          | false => exact absurd (hfx.trans hfy.symm) hxy
        rw [Ker_symm χ finB finB_symm, fin_zero hχ hA (hacc y hfy hy0) (hrej x hfx hx0), mul_zero]
  have hS1 : Solv χ f 1 fun x y =>
      h x * h y * Ker χ (pre A.card (fun _ _ => 0) (lvA.map swap)) A x y :=
    (solv_step hχ A h lvB nonneg_lvB hS0).of_eq fun x y => by rw [hA, pre_lvA_swap]
  refine (solv_step hχ A h lvA nonneg_lvA hS1).of_eq fun x y => ?_
  rw [hA, pre_lvA, Ker_append_zero]

/-- `R(7, 1277/22200, 3)` at the gap `3`. -/
theorem R_seven_gapThree [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ)
    {f : X → Bool} (hf : IsUnb χ f 3) : R χ f 7 (1277 / 22200) 3 := by
  have h := R_succ hχ hf (m := 7) (γ := 1 / 112) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (R_five_gapThree hχ hf)
  have e : next ((3 : ℕ) : ℝ) ((7 : ℕ) : ℝ) (1 / 112) = 1277 / 22200 := by norm_num [next]
  rwa [e] at h

/-- `R(9, 213/3416, 4)` at the gap `3`. -/
theorem R_nine_gapThree [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ)
    {f : X → Bool} (hf : IsUnb χ f 3) : R χ f 9 (213 / 3416) 4 := by
  have h := R_succ hχ hf (m := 9) (γ := 1277 / 22200) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (R_seven_gapThree hχ hf)
  have e : next ((3 : ℕ) : ℝ) ((9 : ℕ) : ℝ) (1277 / 22200) = 213 / 3416 := by norm_num [next]
  rwa [e] at h

/-- `R(11, 146691/2511152, 5)` at the gap `3`. -/
theorem R_eleven_gapThree [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ)
    {f : X → Bool} (hf : IsUnb χ f 3) : R χ f 11 (146691 / 2511152) 5 := by
  have h := R_succ hχ hf (m := 11) (γ := 213 / 3416) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (R_nine_gapThree hχ hf)
  have e : next ((3 : ℕ) : ℝ) ((11 : ℕ) : ℝ) (213 / 3416) = 146691 / 2511152 := by
    norm_num [next]
  rwa [e] at h

/-- `R(13, 32967/625312, 6)` at the gap `3`. -/
theorem R_thirteen_gapThree [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ)
    {f : X → Bool} (hf : IsUnb χ f 3) : R χ f 13 (32967 / 625312) 6 := by
  have h := R_succ hχ hf (m := 13) (γ := 146691 / 2511152) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (R_eleven_gapThree hχ hf)
  have e : next ((3 : ℕ) : ℝ) ((13 : ℕ) : ℝ) (146691 / 2511152) = 32967 / 625312 := by
    norm_num [next]
  rwa [e] at h

/-- The envelope step at the gap `3` from `m = 15`: `γ ≤ 2/(m - 2 + 9)` gives
`next 3 m γ ≤ 2/(m + 9)`; the numerator at `m = 15 + t` is `28 t³ + 927 t² + 7938 t + 2160`. -/
theorem env_three : ∀ m : ℕ, 15 ≤ m → ∀ γ : ℝ, 0 ≤ γ → γ ≤ 2 / ((m : ℝ) - 2 + 9) →
    next ((3 : ℕ) : ℝ) m γ ≤ 2 / ((m : ℝ) + 9) := by
  intro m hm γ h0 h1
  have hN : 0 ≤ 2 * ((m : ℝ) - 4 + 9) * ((m : ℝ) ^ 2 - 9) ^ 2 -
      2 * (m : ℝ) ^ 2 * ((m : ℝ) - 2) ^ 2 * ((m : ℝ) + 9) -
      81 * ((m : ℝ) + 9) * ((m : ℝ) - 4 + 9) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hP : (0 : ℝ) ≤ 28 * (t : ℝ) ^ 3 + 927 * (t : ℝ) ^ 2 + 7938 * (t : ℝ) + 2160 := by
      positivity
    push_cast
    linear_combination hP
  have hM : (15 : ℝ) ≤ m := by exact_mod_cast hm
  have hp2 : (0 : ℝ) < (m : ℝ) - 2 + 9 := by linarith
  have hp4 : (0 : ℝ) < (m : ℝ) - 4 + 9 := by linarith
  have hpa : (0 : ℝ) < (m : ℝ) + 9 := by linarith
  have h1' : γ * ((m : ℝ) - 2 + 9) ≤ 2 := (le_div_iff₀ hp2).1 h1
  have hγ1 : γ < 1 := by nlinarith
  have hg : γ / (1 - γ) * ((m : ℝ) - 4 + 9) ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith
  have hQ : (0 : ℝ) < ((m : ℝ) ^ 2 - ((3 : ℕ) : ℝ) ^ 2) ^ 2 := by
    have : (m : ℝ) ^ 2 - ((3 : ℕ) : ℝ) ^ 2 ≠ 0 := by norm_num; nlinarith
    positivity
  rw [next, div_le_div_iff₀ hQ hpa]
  have h3 := mul_le_mul_of_nonneg_left hg
    (show (0 : ℝ) ≤ (m : ℝ) ^ 2 * ((m : ℝ) - 2) ^ 2 * ((m : ℝ) + 9) by positivity)
  have key : ((m : ℝ) ^ 2 * ((m : ℝ) - 2) ^ 2 * (γ / (1 - γ)) + ((3 : ℕ) : ℝ) ^ 4) *
      ((m : ℝ) + 9) * ((m : ℝ) - 4 + 9) ≤
      2 * ((m : ℝ) ^ 2 - ((3 : ℕ) : ℝ) ^ 2) ^ 2 * ((m : ℝ) - 4 + 9) := by
    push_cast
    linear_combination h3 + hN
  exact le_of_mul_le_mul_right key hp4

/-- The envelope chain at the gap `3`: `R(13 + 2 j, γ, j + 6)` with `γ ≤ 2/(13 + 2 j + 9)`. -/
theorem R_gapThree_env [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ)
    {f : X → Bool} (hf : IsUnb χ f 3) (j : ℕ) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 2 / (((13 + 2 * j : ℕ) : ℝ) + 9) ∧ R χ f (13 + 2 * j) γ (j + 6) := by
  induction j with
  | zero => exact ⟨32967 / 625312, by norm_num, by norm_num, R_thirteen_gapThree hχ hf⟩
  | succ j ih =>
    obtain ⟨γ, h0, h1, hR⟩ := ih
    have hpos : (0 : ℝ) < ((13 + 2 * j : ℕ) : ℝ) + 9 := by positivity
    have hγ1 : γ < 1 := by
      refine lt_of_le_of_lt h1 ((div_lt_one hpos).2 ?_)
      push_cast
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hR' : R χ f (13 + 2 * (j + 1) - 2) γ (j + 6) := by
      rwa [show 13 + 2 * (j + 1) - 2 = 13 + 2 * j by omega]
    have hs := R_succ hχ hf (m := 13 + 2 * (j + 1)) (by omega) (by omega) h0 hγ1 hR'
    refine ⟨_, ?_, ?_, hs⟩
    · rw [next]
      exact div_nonneg (add_nonneg (mul_nonneg (by positivity) (div_nonneg h0 (by linarith)))
        (by positivity)) (by positivity)
    · have h1' : γ ≤ 2 / (((13 + 2 * (j + 1) : ℕ) : ℝ) - 2 + 9) := by
        refine h1.trans (le_of_eq ?_)
        push_cast
        ring_nf
      have h := env_three (13 + 2 * (j + 1)) (by omega) γ h0 h1'
      refine h.trans (le_of_eq ?_)
      push_cast
      ring_nf

/-- Every subroutine of the chain at the gap `3`: `R(3 + 2 j, γ, j + 1)` with `0 ≤ γ ≤ 1`. -/
theorem R_gapThree_all [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ)
    {f : X → Bool} (hf : IsUnb χ f 3) (j : ℕ) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ R χ f (3 + 2 * j) γ (j + 1) := by
  rcases j with _ | _ | _ | _ | _ | j
  · exact ⟨1 / 64, by norm_num, by norm_num, R_three hχ hf⟩
  · exact ⟨1 / 112, by norm_num, by norm_num, R_five_gapThree hχ hf⟩
  · exact ⟨1277 / 22200, by norm_num, by norm_num, R_seven_gapThree hχ hf⟩
  · exact ⟨213 / 3416, by norm_num, by norm_num, R_nine_gapThree hχ hf⟩
  · exact ⟨146691 / 2511152, by norm_num, by norm_num, R_eleven_gapThree hχ hf⟩
  · obtain ⟨γ, h0, h1, hR⟩ := R_gapThree_env hχ hf j
    refine ⟨γ, h0, h1.trans ((div_le_one (by positivity)).2 ?_), ?_⟩
    · push_cast
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    · rwa [show 3 + 2 * (j + 1 + 1 + 1 + 1 + 1) = 13 + 2 * j by omega,
        show j + 1 + 1 + 1 + 1 + 1 + 1 = j + 6 by omega]

/-- **The column `d = 3`**: the main routine `U(3 + 2 j, 3 + j - 1)` for every `j`. -/
theorem U_column_three : ∀ j : ℕ, ∀ (X ι : Type) [Fintype ι] (χ : X → ι → ℝ)
    (f : X → Bool), IsSign χ → IsUnb χ f 3 → U χ f (3 + 2 * j) (3 + j - 1) := by
  intro j X ι _ χ f hχ hf
  classical
  induction j with
  | zero => exact U_equality hχ hf (by norm_num)
  | succ j ih =>
    obtain ⟨γ, -, h1, hR⟩ := R_gapThree_all hχ hf (j + 1)
    have hU : U χ f (3 + 2 * (j + 1) - 2) (j + 1 + 1) := by
      rw [show 3 + 2 * (j + 1) - 2 = 3 + 2 * j by omega]
      rwa [show 3 + j - 1 = j + 1 + 1 by omega] at ih
    rw [show 3 + (j + 1) - 1 = j + 1 + 1 + 1 by omega]
    exact U_succ hχ (m := 3 + 2 * (j + 1)) (by omega) h1 hR hU

end ExactGapFamilyTwo
