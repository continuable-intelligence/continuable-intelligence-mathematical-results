import ExactUnbalanceSeven.Family

/-! # Kernels at the end of a subroutine -/

set_option autoImplicit false

namespace ExactUnbalanceSeven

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

/-- Level by level, the kernels vanish between sums with square `d²` and other sums. -/
def Good (d : ℕ) : ℕ → List (ℝ → ℝ → ℝ) → Prop
  | _, [] => True
  | m, P :: Ps => (∀ s s' : ℝ, Adm m s → Adm m s' → s ^ 2 = (d : ℝ) ^ 2 →
      s' ^ 2 ≠ (d : ℝ) ^ 2 → P s s' = 0 ∧ P s' s = 0) ∧ Good d (m - 2) Ps

theorem Ker_cross [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {d : ℕ}
    (Ps : List (ℝ → ℝ → ℝ)) :
    ∀ (A : Finset ι) (x y : X), Good d A.card Ps → sA χ A x ^ 2 = (d : ℝ) ^ 2 →
      sA χ A y ^ 2 ≠ (d : ℝ) ^ 2 → Ker χ Ps A x y = 0 ∧ Ker χ Ps A y x = 0 := by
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
    {d : ℕ} (hf : IsUnb χ f d) (A : Finset ι) (h : X → ℝ)
    (hh : ∀ x, h x ≠ 0 → sA χ Finset.univ x = sA χ A x) (Ws : List Level)
    (hW : Nonneg Ws) (hG : Good d A.card (pre A.card (fun _ _ => 0) Ws)) :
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

theorem Ker_zeros [DecidableEq ι] (χ : X → ι → ℝ) (Ps : List (ℝ → ℝ → ℝ)) (k : ℕ)
    (A : Finset ι) (x y : X) :
    Ker χ (Ps ++ List.replicate k (fun _ _ => 0)) A x y = Ker χ Ps A x y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, Ker_append_zero, ih]

/-- One step of a subroutine whose next state is described by the levels `Ws'`, up to zero
levels at the end. -/
theorem solv_link' [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    {T : ℕ} (A : Finset ι) (h : X → ℝ) (Ws Ws' : List Level) (hW : Nonneg Ws) (a b : ℕ)
    (hl : pre A.card (fun _ _ => 0) Ws' ++ List.replicate a (fun _ _ => 0) =
      pre A.card (fun _ _ => 0) (Ws.map swap) ++ List.replicate b (fun _ _ => 0))
    (hS : Solv χ f T fun x y => h x * h y * Ker χ (pre A.card (fun _ _ => 0) Ws') A x y) :
    Solv χ f (T + 1) fun x y => h x * h y * Ker χ (pre A.card (fun _ _ => 0) Ws) A x y := by
  refine solv_step hχ A h Ws hW (hS.of_eq fun x y => ?_)
  rw [← Ker_zeros χ _ b, ← hl, Ker_zeros]

theorem solv_start [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} {f : X → Bool} {T : ℕ}
    (A : Finset ι) (h : X → ℝ) (Ws : List Level) (γ : ℝ) (a : ℕ)
    (hl : pre A.card (fun _ _ => 0) Ws =
      [fun s s' => s * s', fun _ _ => γ] ++ List.replicate a (fun _ _ => 0))
    (hS : Solv χ f T fun x y => h x * h y * Ker χ (pre A.card (fun _ _ => 0) Ws) A x y) :
    Solv χ f T fun x y => h x * h y * Ker χ [fun s s' => s * s', fun _ _ => γ] A x y := by
  refine hS.of_eq fun x y => ?_
  rw [hl, Ker_zeros]

/-- Sums of fewer than `d` signs are not `±d`. -/
theorem adm_lt {m d : ℕ} (hm : m < d) {s : ℝ} (h : Adm m s) : s ^ 2 ≠ (d : ℝ) ^ 2 := by
  obtain ⟨k, hk, rfl⟩ := h
  intro h2
  have h3 : (k : ℝ) ≤ m := by exact_mod_cast hk
  have h4 : (m : ℝ) + 1 ≤ d := by exact_mod_cast hm
  have h5 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

theorem good_lt {m d : ℕ} (hm : m < d) (P : ℝ → ℝ → ℝ) :
    ∀ s s' : ℝ, Adm m s → Adm m s' → s ^ 2 = (d : ℝ) ^ 2 → s' ^ 2 ≠ (d : ℝ) ^ 2 →
      P s s' = 0 ∧ P s' s = 0 :=
  fun _ _ h _ hs _ => absurd hs (adm_lt hm h)

/-- A level is good if its kernel vanishes at the pairs `(±d, s')` and `(s', ±d)` for the
finitely many sums `s'` of `m` signs other than `±d`. -/
theorem good_level {d m : ℕ} (P : ℝ → ℝ → ℝ)
    (h : ∀ k : ℕ, k ≤ m → ((m : ℝ) - 2 * k) ^ 2 ≠ (d : ℝ) ^ 2 →
      P d (m - 2 * k) = 0 ∧ P (m - 2 * k) d = 0 ∧ P (-d) (m - 2 * k) = 0 ∧
        P (m - 2 * k) (-d) = 0) :
    ∀ s s' : ℝ, Adm m s → Adm m s' → s ^ 2 = (d : ℝ) ^ 2 → s' ^ 2 ≠ (d : ℝ) ^ 2 →
      P s s' = 0 ∧ P s' s = 0 := by
  intro s s' _ h' hs hs'
  obtain ⟨k, hk, rfl⟩ := h'
  have h1 : (s - d) * (s + d) = 0 := by linear_combination hs
  obtain ⟨e1, e2, e3, e4⟩ := h k hk hs'
  rcases mul_eq_zero.1 h1 with h2 | h2
  · rw [sub_eq_zero.1 h2]
    exact ⟨e1, e2⟩
  · rw [eq_neg_of_add_eq_zero_left h2]
    exact ⟨e3, e4⟩

end ExactUnbalanceSeven
