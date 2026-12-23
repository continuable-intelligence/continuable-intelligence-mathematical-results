import ExactGapFamilyTwo.Coef
import ExactGapFamilyTwo.Fast

/-!
# The coefficient check of a base certificate (C-check, K3)

A base certificate is checked step by step on coefficient matrices instead of pattern pairs. A
coefficient step `(d, Φ, Ws, A)` carries the degree `d`, the monomial table `Φ a u` (value of the
monomial `u` at the pattern `a`), one block of coefficient rows per queried index and the action
`A j u x` of the sign of the index `j` from degree `d` to the next degree. `chainOK_of_coef` (K3):
the action identities on the patterns, the coefficient identities
`∑ⱼ Q'ⱼ = ∑ⱼ Aⱼᵀ Qⱼ Aⱼ` between consecutive steps and the vanishing of the last form between
accepting and rejecting patterns give `chainOK` of the pattern blocks; `startOK_patStep` and
`nonnegOK_patStep` give the other two checks of `baseEAll_of_cert`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo.Coef

open ExactGapFamilyTwo.Cert

/-! ### K3: chains of coefficient steps -/

/-- A coefficient step: degree, monomial table, coefficient blocks, action into the next degree. -/
abbrev CStep := ℕ × (ℕ → ℕ → ℤ) × List Block × (ℕ → ℕ → ℕ → ℤ)

/-- The pattern blocks of a coefficient step. -/
def patStep (P : ℕ) (s : CStep) : List Block := s.2.2.1.map (toPat s.1 s.2.1 P)

/-- The coefficient matrix of the state of a step. -/
def stQ (Ws : List Block) (u v : ℕ) : ℚ := ∑ j ∈ Finset.range Ws.length, kq (Ws.getD j []) u v

/-- The pushed-forward coefficient matrix `∑ⱼ Aⱼᵀ Qⱼ Aⱼ`. -/
def pushQ (d : ℕ) (A : ℕ → ℕ → ℕ → ℤ) (Ws : List Block) (x y : ℕ) : ℚ :=
  ∑ j ∈ Finset.range Ws.length, ∑ u ∈ Finset.range d, ∑ v ∈ Finset.range d,
    (A j u x : ℚ) * (A j v y : ℚ) * kq (Ws.getD j []) u v

/-- The bilinear form of a coefficient matrix at two patterns. -/
def bil (d : ℕ) (Φ : ℕ → ℕ → ℤ) (M : ℕ → ℕ → ℚ) (a b : ℕ) : ℚ :=
  ∑ x ∈ Finset.range d, ∑ y ∈ Finset.range d, (Φ a x : ℚ) * (Φ b y : ℚ) * M x y

theorem getD_map_nil {α β : Type} (f : List α → List β) (hf : f [] = []) :
    ∀ (S : List (List α)) (j : ℕ), (S.map f).getD j [] = f (S.getD j [])
  | [], j => by simp [hf]
  | W :: S, 0 => by simp
  | W :: S, j + 1 => by simpa using getD_map_nil f hf S j

theorem stateQ_patStep (P : ℕ) (s : CStep) {a b : ℕ} (ha : a < P) (hb : b < P) :
    stateQ (patStep P s) a b = bil s.1 s.2.1 (stQ s.2.2.1) a b := by
  rw [stateQ, sumR_eq, patStep, List.length_map, bil]
  simp_rw [getD_map_nil (toPat s.1 s.2.1 P) rfl, kq_toPat _ _ _ _ ha hb, stQ, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun x _ => Finset.sum_comm)

theorem afterQ_patStep (P : ℕ) (sig : ℕ → ℕ → ℚ) (sgz : ℕ → ℕ → ℤ)
    (hsig : ∀ a j, sig a j = (sgz a j : ℚ)) (s : CStep) (d' : ℕ) (Φ' : ℕ → ℕ → ℤ)
    (hA : ∀ j < s.2.2.1.length, ∀ c < P, ∀ u < s.1,
      sgz c j * s.2.1 c u = ∑ x ∈ Finset.range d', s.2.2.2 j u x * Φ' c x)
    {a b : ℕ} (ha : a < P) (hb : b < P) :
    afterQ sig (patStep P s) a b = bil d' Φ' (pushQ s.1 s.2.2.2 s.2.2.1) a b := by
  rw [afterQ, sumR_eq, patStep, List.length_map, bil]
  simp_rw [getD_map_nil (toPat s.1 s.2.1 P) rfl, kq_toPat _ _ _ _ ha hb, hsig]
  have key : ∀ j ∈ Finset.range s.2.2.1.length, (sgz a j : ℚ) * (sgz b j : ℚ) *
      ∑ u ∈ Finset.range s.1, ∑ v ∈ Finset.range s.1,
        (s.2.1 a u : ℚ) * (s.2.1 b v : ℚ) * kq (s.2.2.1.getD j []) u v =
      ∑ x ∈ Finset.range d', ∑ y ∈ Finset.range d', (Φ' a x : ℚ) * (Φ' b y : ℚ) *
        ∑ u ∈ Finset.range s.1, ∑ v ∈ Finset.range s.1,
          (s.2.2.2 j u x : ℚ) * (s.2.2.2 j v y : ℚ) * kq (s.2.2.1.getD j []) u v :=
    fun j hj => sum_sign_coef s.1 d' s.2.1 Φ' (s.2.2.2 j) (fun c => sgz c j) _ (by
      intro c hc u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with h | h <;> subst h
      · exact hA j (Finset.mem_range.1 hj) _ ha u hu
      · exact hA j (Finset.mem_range.1 hj) _ hb u hu)
  rw [Finset.sum_congr rfl key]
  unfold pushQ
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun x _ => Finset.sum_comm)

theorem kq_comm (W : Block) (a b : ℕ) : kq W a b = kq W b a := by
  induction W with
  | nil => simp [kq]
  | cons w W ih => rw [kq_cons, kq_cons, ih]; ring

theorem afterQ_comm (sig : ℕ → ℕ → ℚ) (S : List Block) (a b : ℕ) :
    afterQ sig S a b = afterQ sig S b a := by
  unfold afterQ
  rw [sumR_eq, sumR_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [kq_comm]
  ring

section Chain

variable (sgz : ℕ → ℕ → ℤ) (n P : ℕ) (acc : ℕ → Bool) (dT : ℕ) (ΦT : ℕ → ℕ → ℤ)

/-- The action identities of a step on the patterns below `P`. -/
def ActOK (s : CStep) (d' : ℕ) (Φ' : ℕ → ℕ → ℤ) : Prop :=
  ∀ j < s.2.2.1.length, ∀ c < P, ∀ u < s.1,
    sgz c j * s.2.1 c u = ∑ x ∈ Finset.range d', s.2.2.2 j u x * Φ' c x

/-- The coefficient checks of a chain of steps; the last step acts into `(dT, ΦT)`. -/
def CoefOK : List CStep → Prop
  | [] => False
  | [s] => s.2.2.1.length = n ∧ ActOK sgz P s dT ΦT ∧
      ∀ a < P, ∀ b < P, acc a = false → acc b = true →
        bil dT ΦT (pushQ s.1 s.2.2.2 s.2.2.1) a b = 0
  | s :: s' :: rest => s.2.2.1.length = n ∧ ActOK sgz P s s'.1 s'.2.1 ∧
      (∀ x < s'.1, ∀ y < s'.1, stQ s'.2.2.1 x y = pushQ s.1 s.2.2.2 s.2.2.1 x y) ∧
      CoefOK (s' :: rest)

variable {sgz n P acc dT ΦT}

/-- **K3: the coefficient checks give `chainOK` of the pattern blocks.** -/
theorem chainOK_of_coef (sig : ℕ → ℕ → ℚ) (hsig : ∀ a j, sig a j = (sgz a j : ℚ)) :
    ∀ cs : List CStep, CoefOK sgz n P acc dT ΦT cs →
      chainOK sig n P acc (cs.map (patStep P)) = true
  | [], h => h.elim
  | [s], h => by
    obtain ⟨hn, hA, hD⟩ := h
    simp only [List.map_cons, List.map_nil, chainOK, Bool.and_eq_true, beq_iff_eq]
    refine ⟨by simp [patStep, hn], allPairs_of fun a ha b hb => ?_⟩
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
    by_cases hab : acc a = acc b
    · exact Or.inl hab
    right
    cases hxa : acc a <;> cases hxb : acc b
    · exact absurd (hxa.trans hxb.symm) hab
    · rw [afterQ_patStep P sig sgz hsig s dT ΦT hA ha hb]
      exact hD a ha b hb hxa hxb
    · rw [afterQ_comm, afterQ_patStep P sig sgz hsig s dT ΦT hA hb ha]
      exact hD b hb a ha hxb hxa
    · exact absurd (hxa.trans hxb.symm) hab
  | s :: s' :: rest, h => by
    obtain ⟨hn, hA, hC, hrest⟩ := h
    have ih := chainOK_of_coef sig hsig (s' :: rest) hrest
    simp only [List.map_cons] at ih ⊢
    simp only [chainOK, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨by simp [patStep, hn], allPairs_of fun a ha b hb => ?_⟩, ih⟩
    rw [beq_iff_eq, stateQ_patStep P s' ha hb,
      afterQ_patStep P sig sgz hsig s s'.1 s'.2.1 hA ha hb]
    unfold bil
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    rw [hC x (Finset.mem_range.1 hx) y (Finset.mem_range.1 hy)]

end Chain

/-- The start check from the coefficient matrix of the first step. -/
theorem startOK_patStep (P : ℕ) (s : CStep) (hd : s.1 = 1) (hΦ : ∀ a < P, s.2.1 a 0 = 1)
    (hQ : stQ s.2.2.1 0 0 = 1) : startOK P (patStep P s) = true := by
  unfold startOK
  refine allPairs_of fun a ha b hb => ?_
  rw [beq_iff_eq, stateQ_patStep P s ha hb, bil, hd]
  simp [hΦ a ha, hΦ b hb, hQ]

/-- The weights of the pattern blocks are the weights of the coefficient rows. -/
theorem nonnegOK_patStep (P : ℕ) (cs : List CStep)
    (h : ∀ s ∈ cs, ∀ W ∈ s.2.2.1, ∀ w ∈ W, 0 ≤ w.1) : nonnegOK (cs.map (patStep P)) = true := by
  unfold nonnegOK
  simp only [List.all_eq_true, decide_eq_true_eq]
  intro S hS W hW w hw
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hS
  obtain ⟨W0, hW0, rfl⟩ := List.mem_map.1 hW
  obtain ⟨w0, hw0, rfl⟩ := List.mem_map.1 hw
  exact h s hs W0 hW0 w0 hw0

/-! ### Regression guard: satisfiability witness of `CoefOK` (one fixed instance, not evidence) -/

/-- A fixed one-monomial coefficient step: degree 1, constant monomial, one block with the row
`(1, [1])`, identity action. -/
def witStep : CStep := (1, fun _ _ => 1, [[(1, [1])]], fun _ _ _ => 1)

/-- **Regression guard.** The hypothesis `CoefOK` of `chainOK_of_coef` holds on a fixed chain of
two steps (both list cases of `CoefOK` are exercised), so the hypothesis is satisfiable. -/
theorem coefOK_witness :
    CoefOK (fun _ _ => 1) 1 1 (fun _ => true) 1 (fun _ _ => 1) [witStep, witStep] := by
  refine ⟨rfl, ?_, ?_, rfl, ?_, ?_⟩
  · intro j hj c hc u hu
    simp [witStep]
  · intro x hx y hy
    obtain rfl : x = 0 := by simpa [witStep] using hx
    obtain rfl : y = 0 := by simpa [witStep] using hy
    simp [witStep, stQ, pushQ, kq]
  · intro j hj c hc u hu
    simp [witStep]
  · intro a ha b hb hfa _
    simp at hfa

/-- **Regression guard.** The hypotheses of `startOK_patStep` hold on the fixed step `witStep`. -/
theorem startOK_patStep_witness : startOK 1 (patStep 1 witStep) = true :=
  startOK_patStep 1 witStep rfl (fun _ _ => rfl) (by simp [witStep, stQ, kq])

end ExactGapFamilyTwo.Coef
