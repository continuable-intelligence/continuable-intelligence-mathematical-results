import ExactGapFamilyTwo.UnbFour

/-! # The base objects on 4, 6 and 8 variables -/

set_option autoImplicit false

namespace ExactGapFamilyTwo.Four

variable {X ι : Type}

/-! ### Kernels that vanish between the two values of the function -/

/-- The values of a sum of `m` signs. -/
def Adm (m : ℕ) (s : ℝ) : Prop := ∃ k : ℕ, k ≤ m ∧ s = (m : ℝ) - 2 * k

theorem adm_sA {χ : X → ι → ℝ} (hχ : IsSign χ) (A : Finset ι) (x : X) :
    Adm A.card (sA χ A x) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp [sA]⟩
  | insert i A hi ih =>
    obtain ⟨k, hk, hs⟩ := ih
    have hs' : sA χ (insert i A) x = χ x i + sA χ A x := Finset.sum_insert hi
    rw [hs', hs, Finset.card_insert_of_notMem hi]
    rcases hχ x i with h | h
    · exact ⟨k, by omega, by rw [h]; push_cast; ring⟩
    · exact ⟨k + 1, by omega, by rw [h]; push_cast; ring⟩

/-- Level by level, the kernels vanish between sums with square `16` and other sums. -/
def Good : ℕ → List (ℝ → ℝ → ℝ) → Prop
  | _, [] => True
  | m, P :: Ps => (∀ s s' : ℝ, Adm m s → Adm m s' → s ^ 2 = 16 → s' ^ 2 ≠ 16 →
      P s s' = 0 ∧ P s' s = 0) ∧ Good (m - 2) Ps

theorem Ker_cross [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) (Ps : List (ℝ → ℝ → ℝ)) :
    ∀ (A : Finset ι) (x y : X), Good A.card Ps → sA χ A x ^ 2 = 16 → sA χ A y ^ 2 ≠ 16 →
      Ker χ Ps A x y = 0 ∧ Ker χ Ps A y x = 0 := by
  induction Ps with
  | nil => intro A x y _ _ _; simp [Ker]
  | cons P Ps ih =>
    intro A x y hG hx hy
    have h0 := hG.1 _ _ (adm_sA hχ A x) (adm_sA hχ A y) hx hy
    have h1 : ∀ i ∈ A, ∀ j ∈ A, (χ x i - χ x j) * (χ y i - χ y j) *
        Ker χ Ps ((A.erase i).erase j) x y = 0 ∧ (χ y i - χ y j) * (χ x i - χ x j) *
        Ker χ Ps ((A.erase i).erase j) y x = 0 := by
      intro i hi j hj
      by_cases h2 : χ x i - χ x j = 0
      · rw [h2]; constructor <;> ring
      by_cases h3 : χ y i - χ y j = 0
      · rw [h3]; constructor <;> ring
      have hij : i ≠ j := by
        rintro rfl
        exact h2 (sub_self _)
      have h4 := ih ((A.erase i).erase j) x y
        (by rw [card_erase_erase hi hj hij]; exact hG.2)
        (by rw [sA_erase hχ hi hj h2]; exact hx) (by rw [sA_erase hχ hi hj h3]; exact hy)
      rw [h4.1, h4.2]
      constructor <;> ring
    simp only [Ker]
    rw [h0.1, h0.2]
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => (h1 i hi j hj).1]
      ring
    · rw [Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => (h1 i hi j hj).2]
      ring

theorem isGram_Ker [Finite ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) (Ws : List Level)
    (hW : Nonneg Ws) (A : Finset ι) : IsGram (Ker χ (pre A.card (fun _ _ => 0) Ws) A) := by
  have := Fintype.ofFinite ι
  have h := isGram_sum Finset.univ (fun l => Mk χ Ws A l) fun l _ => isGram_Mk χ Ws hW A l
  have e : (fun x y => ∑ l, Mk χ Ws A l x y) = Ker χ (pre A.card (fun _ _ => 0) Ws) A := by
    funext x y
    rw [← onestep hχ, add_zero]
  rwa [e] at h

/-- The end of a subroutine. -/
theorem solv_end [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    (hf : IsUnb χ f) (A : Finset ι) (h : X → ℝ)
    (hh : ∀ x, h x ≠ 0 → sA χ Finset.univ x = sA χ A x) (Ws : List Level)
    (hW : Nonneg Ws) (hG : Good A.card (pre A.card (fun _ _ => 0) Ws)) :
    Solv χ f 0 fun x y => h x * h y * Ker χ (pre A.card (fun _ _ => 0) Ws) A x y := by
  refine ⟨(isGram_Ker hχ Ws hW A).congr h, fun x y hxy => ?_⟩
  beta_reduce
  by_cases hx0 : h x = 0
  · rw [hx0]; ring
  by_cases hy0 : h y = 0
  · rw [hy0]; ring
  have hx := hf x
  have hy := hf y
  rw [hh x hx0] at hx
  rw [hh y hy0] at hy
  cases hfx : f x with
  | true =>
    have hfy : f y ≠ true := fun h => hxy (hfx.trans h.symm)
    rw [(Ker_cross hχ _ A x y hG (hx.1 hfx) fun h => hfy (hy.2 h)).1, mul_zero]
  | false =>
    have hfx' : f x ≠ true := by rw [hfx]; decide
    have hfy : f y = true := by
      cases hfy : f y with
      | true => rfl
      | false => exact absurd (hfx.trans hfy.symm) hxy
    rw [(Ker_cross hχ _ A y x hG (hy.1 hfy) fun h => hfx' (hx.2 h)).2, mul_zero]

theorem nonneg_swap {Ws : List Level} (hW : Nonneg Ws) : Nonneg (Ws.map swap) := by
  intro V hV a ha
  obtain ⟨W, hW', rfl⟩ := List.mem_map.1 hV
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  exact hW W hW' b hb

/-- One step of a subroutine whose next state is described by the levels `Ws'`. -/
theorem solv_link [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    {T : ℕ} (A : Finset ι) (h : X → ℝ) (Ws Ws' : List Level) (hW : Nonneg Ws)
    (hl : pre A.card (fun _ _ => 0) Ws' =
      pre A.card (fun _ _ => 0) (Ws.map swap) ++ [fun _ _ => 0])
    (hS : Solv χ f T fun x y => h x * h y * Ker χ (pre A.card (fun _ _ => 0) Ws') A x y) :
    Solv χ f (T + 1) fun x y => h x * h y * Ker χ (pre A.card (fun _ _ => 0) Ws) A x y := by
  refine solv_step hχ A h Ws hW (hS.of_eq fun x y => ?_)
  rw [hl, Ker_append_zero]

theorem solv_start [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} {f : X → Bool} {T : ℕ}
    (A : Finset ι) (h : X → ℝ) (Ws : List Level)
    (hl : pre A.card (fun _ _ => 0) Ws = [fun s s' => s * s', fun _ _ => 0])
    (hS : Solv χ f T fun x y => h x * h y * Ker χ (pre A.card (fun _ _ => 0) Ws) A x y) :
    Solv χ f T fun x y => h x * h y * Ker χ [fun s s' => s * s', fun _ _ => 0] A x y := by
  rwa [hl] at hS

/-! ### The data -/

/-- Step 0 of the subroutine on 4 variables. -/
noncomputable def w4_0 : List Level :=
  [[(1 / 4, fun s => s, fun _ => 0)]]

/-- Step 1 of the subroutine on 4 variables. -/
noncomputable def w4_1 : List Level :=
  [[(1 / 32, fun s => s ^ 2, fun s => -(4 / 3) * s),
     (1 / 36, fun _ => 0, fun s => s)],
   [(1 / 48, fun s => s, fun _ => 0)]]

/-- Step 0 of the subroutine on 6 variables. -/
noncomputable def w6_0 : List Level :=
  [[(1 / 6, fun s => s, fun _ => 0)]]

/-- Step 1 of the subroutine on 6 variables. -/
noncomputable def w6_1 : List Level :=
  [[(13 / 1800, fun s => s ^ 2, fun s => -(18 / 13) * s),
     (1 / 78, fun _ => 0, fun s => s)],
   [(7 / 1200, fun s => s, fun _ => 0)]]

/-- Step 2 of the subroutine on 6 variables. -/
noncomputable def w6_2 : List Level :=
  [[(1 / 2400, fun s => s ^ 3 - 4 * s, fun s => -2 * s ^ 2),
     (1 / 1800, fun s => 6 * s, fun s => -s ^ 2)],
   [(19 / 14400, fun s => s ^ 2, fun s => -(28 / 19) * s),
     (17 / 22800, fun _ => 0, fun s => s)],
   [(1 / 3600, fun s => s, fun _ => 0)]]

/-- Step 0 of the subroutine on 8 variables. -/
noncomputable def w8_0 : List Level :=
  [[(1 / 8, fun s => s, fun _ => 0)]]

/-- Step 1 of the subroutine on 8 variables. -/
noncomputable def w8_1 : List Level :=
  [[(1027 / 409600, fun s => s ^ 2, fun s => -(3464 / 3081) * s),
     (11953 / 1848600, fun _ => 0, fun s => s)],
   [(443 / 184320, fun s => s, fun _ => 0)]]

/-- Step 2 of the subroutine on 8 variables. -/
noncomputable def w8_2 : List Level :=
  [[(1 / 18432, fun s => s ^ 3 - 124 / 25 * s, fun s => -(69 / 50) * s ^ 2),
     (11953 / 92160000, fun s => 8 * s, fun s => -s ^ 2)],
   [(7 / 34560, fun s => s ^ 2, fun s => -(867 / 560) * s),
     (49037 / 516096000, fun _ => 0, fun s => s)],
   [(7 / 92160, fun s => s, fun _ => 0)]]

/-- Step 3 of the subroutine on 8 variables. -/
noncomputable def w8_3 : List Level :=
  [[(1 / 1843200, fun s => s ^ 2 * (16 - s ^ 2), fun s => -6 * s * (16 - s ^ 2)),
     (1 / 19200, fun _ => 0, fun s => s * (16 - s ^ 2))],
   [(11 / 921600, fun s => s ^ 3 - 38 / 11 * s, fun s => -(23 / 11) * s ^ 2),
     (217 / 30412800, fun s => 6 * s, fun s => -s ^ 2)],
   [(11 / 460800, fun s => s ^ 2, fun s => -(31 / 22) * s),
     (227 / 20275200, fun _ => 0, fun s => s)],
   [(1 / 460800, fun s => s, fun _ => 0)]]

theorem nonneg_w4_0 : Nonneg w4_0 := by
  simp only [Nonneg, w4_0, List.forall_mem_cons]
  norm_num

theorem nonneg_w4_1 : Nonneg w4_1 := by
  simp only [Nonneg, w4_1, List.forall_mem_cons]
  norm_num

theorem nonneg_w6_0 : Nonneg w6_0 := by
  simp only [Nonneg, w6_0, List.forall_mem_cons]
  norm_num

theorem nonneg_w6_1 : Nonneg w6_1 := by
  simp only [Nonneg, w6_1, List.forall_mem_cons]
  norm_num

theorem nonneg_w6_2 : Nonneg w6_2 := by
  simp only [Nonneg, w6_2, List.forall_mem_cons]
  norm_num

theorem nonneg_w8_0 : Nonneg w8_0 := by
  simp only [Nonneg, w8_0, List.forall_mem_cons]
  norm_num

theorem nonneg_w8_1 : Nonneg w8_1 := by
  simp only [Nonneg, w8_1, List.forall_mem_cons]
  norm_num

theorem nonneg_w8_2 : Nonneg w8_2 := by
  simp only [Nonneg, w8_2, List.forall_mem_cons]
  norm_num

theorem nonneg_w8_3 : Nonneg w8_3 := by
  simp only [Nonneg, w8_3, List.forall_mem_cons]
  norm_num

theorem start4 : pre 4 (fun _ _ => 0) w4_0 = [fun s s' => s * s', fun _ _ => 0] := by
  simp only [w4_0, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_⟩ <;> · funext s s'; norm_num <;> ring

theorem start6 : pre 6 (fun _ _ => 0) w6_0 = [fun s s' => s * s', fun _ _ => 0] := by
  simp only [w6_0, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_⟩ <;> · funext s s'; norm_num <;> ring

theorem start8 : pre 8 (fun _ _ => 0) w8_0 = [fun s s' => s * s', fun _ _ => 0] := by
  simp only [w8_0, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_⟩ <;> · funext s s'; norm_num <;> ring

theorem link4_0 : pre 4 (fun _ _ => 0) w4_1 =
    pre 4 (fun _ _ => 0) (w4_0.map swap) ++ [fun _ _ => 0] := by
  simp only [w4_0, w4_1, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> · funext s s'; norm_num <;> ring

theorem link6_0 : pre 6 (fun _ _ => 0) w6_1 =
    pre 6 (fun _ _ => 0) (w6_0.map swap) ++ [fun _ _ => 0] := by
  simp only [w6_0, w6_1, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> · funext s s'; norm_num <;> ring

theorem link6_1 : pre 6 (fun _ _ => 0) w6_2 =
    pre 6 (fun _ _ => 0) (w6_1.map swap) ++ [fun _ _ => 0] := by
  simp only [w6_1, w6_2, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · funext s s'; norm_num <;> ring

theorem link8_0 : pre 8 (fun _ _ => 0) w8_1 =
    pre 8 (fun _ _ => 0) (w8_0.map swap) ++ [fun _ _ => 0] := by
  simp only [w8_0, w8_1, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> · funext s s'; norm_num <;> ring

theorem link8_1 : pre 8 (fun _ _ => 0) w8_2 =
    pre 8 (fun _ _ => 0) (w8_1.map swap) ++ [fun _ _ => 0] := by
  simp only [w8_1, w8_2, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · funext s s'; norm_num <;> ring

theorem link8_2 : pre 8 (fun _ _ => 0) w8_3 =
    pre 8 (fun _ _ => 0) (w8_2.map swap) ++ [fun _ _ => 0] := by
  simp only [w8_2, w8_3, swap, pre, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · funext s s'; norm_num <;> ring

/-- Sums of two signs are not `±4`. -/
theorem adm_two {s : ℝ} (h : Adm 2 s) : s ^ 2 ≠ 16 := by
  obtain ⟨k, hk, rfl⟩ := h
  interval_cases k <;> norm_num

theorem adm_zero {s : ℝ} (h : Adm 0 s) : s ^ 2 ≠ 16 := by
  obtain ⟨k, hk, rfl⟩ := h
  interval_cases k
  norm_num

/-- Sums of four signs. -/
theorem adm_four {s s' : ℝ} (h : Adm 4 s) (h' : Adm 4 s') (hs : s ^ 2 = 16) (hs' : s' ^ 2 ≠ 16) :
    (s = 4 ∨ s = -4) ∧ (s' = 2 ∨ s' = 0 ∨ s' = -2) := by
  obtain ⟨k, hk, rfl⟩ := h
  obtain ⟨l, hl, rfl⟩ := h'
  interval_cases k <;> interval_cases l <;>
    first
    | (exfalso; norm_num at hs; done)
    | (exfalso; norm_num at hs'; done)
    | norm_num

theorem good4 : Good 4 (pre 4 (fun _ _ => 0) (w4_1.map swap)) := by
  simp only [w4_1, swap, pre, Good, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  refine ⟨?_, ?_, ?_, trivial⟩
  · intro s s' h h' hs hs'
    obtain ⟨h1, h2⟩ := adm_four h h' hs hs'
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> norm_num
  · intro s s' h _ hs _
    exact absurd hs (adm_two h)
  · intro s s' h _ hs _
    exact absurd hs (adm_zero h)

theorem good6 : Good 6 (pre 6 (fun _ _ => 0) (w6_2.map swap)) := by
  simp only [w6_2, swap, pre, Good, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · intro s s' _ _ hs _
    have h3 : s ^ 3 = 16 * s := by rw [pow_succ, hs]
    norm_num
    rw [h3, hs]
    constructor <;> ring_nf <;> rw [hs] <;> ring
  · intro s s' h h' hs hs'
    obtain ⟨h1, h2⟩ := adm_four h h' hs hs'
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> norm_num
  · intro s s' h _ hs _
    exact absurd hs (adm_two h)
  · intro s s' h _ hs _
    exact absurd hs (adm_zero h)

theorem good8 : Good 8 (pre 8 (fun _ _ => 0) (w8_3.map swap)) := by
  simp only [w8_3, swap, pre, Good, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro s s' _ _ hs _
    rw [hs]
    norm_num
  · intro s s' _ _ hs _
    have h3 : s ^ 3 = 16 * s := by rw [pow_succ, hs]
    norm_num
    rw [h3, hs]
    constructor <;> ring_nf <;> rw [hs] <;> ring
  · intro s s' h h' hs hs'
    obtain ⟨h1, h2⟩ := adm_four h h' hs hs'
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> norm_num
  · intro s s' h _ hs _
    exact absurd hs (adm_two h)
  · intro s s' h _ hs _
    exact absurd hs (adm_zero h)

/-! ### The subroutines -/

theorem R_four [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    (hf : IsUnb χ f) :
    R χ f 4 0 2 := by
  intro A h hA hh
  refine solv_start A h w4_0 (by rw [hA, start4]) ?_
  refine solv_link hχ A h w4_0 w4_1 nonneg_w4_0 (by rw [hA, link4_0]) ?_
  refine solv_step hχ A h w4_1 nonneg_w4_1 ?_
  exact solv_end hχ hf A h hh _ (nonneg_swap nonneg_w4_1) (by rw [hA]; exact good4)

theorem R_six [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    (hf : IsUnb χ f) :
    R χ f 6 0 3 := by
  intro A h hA hh
  refine solv_start A h w6_0 (by rw [hA, start6]) ?_
  refine solv_link hχ A h w6_0 w6_1 nonneg_w6_0 (by rw [hA, link6_0]) ?_
  refine solv_link hχ A h w6_1 w6_2 nonneg_w6_1 (by rw [hA, link6_1]) ?_
  refine solv_step hχ A h w6_2 nonneg_w6_2 ?_
  exact solv_end hχ hf A h hh _ (nonneg_swap nonneg_w6_2) (by rw [hA]; exact good6)

theorem R_eight [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    (hf : IsUnb χ f) :
    R χ f 8 0 4 := by
  intro A h hA hh
  refine solv_start A h w8_0 (by rw [hA, start8]) ?_
  refine solv_link hχ A h w8_0 w8_1 nonneg_w8_0 (by rw [hA, link8_0]) ?_
  refine solv_link hχ A h w8_1 w8_2 nonneg_w8_1 (by rw [hA, link8_1]) ?_
  refine solv_link hχ A h w8_2 w8_3 nonneg_w8_2 (by rw [hA, link8_2]) ?_
  refine solv_step hχ A h w8_3 nonneg_w8_3 ?_
  exact solv_end hχ hf A h hh _ (nonneg_swap nonneg_w8_3) (by rw [hA]; exact good8)

end ExactGapFamilyTwo.Four
