import DivisibleIntrinsicTime.Statement

/-!
# Part A: the intrinsic time

The intrinsic time is the variation `V u v = sup ∑ ‖Φ tᵢ₋₁ tᵢ - 1‖` over chains
`u = t₀ ≤ t₁ ≤ … ≤ tₙ = v`. Contractivity and divisibility make `u, v ↦ ‖Φ u v - 1‖`
subadditive along chains, so inserting a point raises a chain sum, and `V` is additive;
superadditivity of `ℓ` bounds every chain sum by `ℓ u v`. The time is `τ u = ± V` from a base
point; continuity of `τ` comes from `|τ y - τ x| ≤ ℓ (min x y) (max x y)` and `ℓ x x = 0`.
-/

set_option autoImplicit false

open Filter Topology

namespace DivisibleIntrinsicTime

section Chains

variable {Ω : Type} [LinearOrder Ω]

/-- The sum of `f` along the chain `u, x₁, …, xₙ, v`. -/
def chainSum (f : Ω → Ω → ℝ) : Ω → List Ω → Ω → ℝ
  | u, [], v => f u v
  | u, x :: l, v => f u x + chainSum f x l v

/-- The list `x₁, …, xₙ` makes a chain `u ≤ x₁ ≤ … ≤ xₙ ≤ v`. -/
def IsChain : Ω → List Ω → Ω → Prop
  | u, [], v => u ≤ v
  | u, x :: l, v => u ≤ x ∧ IsChain x l v

theorem IsChain.le {u v : Ω} {l : List Ω} (h : IsChain u l v) : u ≤ v := by
  induction l generalizing u with
  | nil => simpa only [IsChain] using h
  | cons x l ih =>
    simp only [IsChain] at h
    exact h.1.trans (ih h.2)

/-- A chain sum of a function dominated by a superadditive `ℓ` is at most `ℓ` of the ends. -/
theorem chainSum_le {f ℓ : Ω → Ω → ℝ} (hfl : ∀ a b, a ≤ b → f a b ≤ ℓ a b)
    (hsup : ∀ a b c, a ≤ b → b ≤ c → ℓ a b + ℓ b c ≤ ℓ a c) {u v : Ω} {l : List Ω}
    (h : IsChain u l v) : chainSum f u l v ≤ ℓ u v := by
  induction l generalizing u with
  | nil =>
    simp only [IsChain] at h
    simpa only [chainSum] using hfl u v h
  | cons x l ih =>
    simp only [IsChain] at h
    simp only [chainSum]
    linarith [hfl u x h.1, ih h.2, hsup u x v h.1 h.2.le]

/-- Inserting a point into a chain of a subadditive function does not lower its sum. -/
theorem exists_split {f : Ω → Ω → ℝ} (hsub : ∀ a b c, a ≤ b → b ≤ c → f a c ≤ f a b + f b c)
    {u v w : Ω} {l : List Ω} (h : IsChain u l w) (huv : u ≤ v) (hvw : v ≤ w) :
    ∃ l₁ l₂, IsChain u l₁ v ∧ IsChain v l₂ w ∧
      chainSum f u l w ≤ chainSum f u l₁ v + chainSum f v l₂ w := by
  induction l generalizing u with
  | nil =>
    refine ⟨[], [], ?_, ?_, ?_⟩
    · simpa only [IsChain] using huv
    · simpa only [IsChain] using hvw
    · simpa only [chainSum] using hsub u v w huv hvw
  | cons x l ih =>
    simp only [IsChain] at h
    obtain ⟨hux, hxw⟩ := h
    rcases le_total x v with hxv | hvx
    · obtain ⟨l₁, l₂, h₁, h₂, hs⟩ := ih hxw hxv
      refine ⟨x :: l₁, l₂, ?_, h₂, ?_⟩
      · simp only [IsChain]; exact ⟨hux, h₁⟩
      · simp only [chainSum]; linarith
    · refine ⟨[], x :: l, ?_, ?_, ?_⟩
      · simpa only [IsChain] using huv
      · simp only [IsChain]; exact ⟨hvx, hxw⟩
      · simp only [chainSum]; linarith [hsub u v x huv hvx]

/-- Concatenation of chains at a common point adds the sums. -/
theorem chain_append (f : Ω → Ω → ℝ) {u v w : Ω} {l₁ l₂ : List Ω} (h₁ : IsChain u l₁ v)
    (h₂ : IsChain v l₂ w) :
    IsChain u (l₁ ++ v :: l₂) w ∧
      chainSum f u (l₁ ++ v :: l₂) w = chainSum f u l₁ v + chainSum f v l₂ w := by
  induction l₁ generalizing u with
  | nil =>
    simp only [IsChain] at h₁
    refine ⟨?_, rfl⟩
    simp only [List.nil_append, IsChain]
    exact ⟨h₁, h₂⟩
  | cons x l ih =>
    simp only [IsChain] at h₁
    obtain ⟨i1, i2⟩ := ih h₁.2
    simp only [List.cons_append, IsChain, chainSum]
    exact ⟨⟨h₁.1, i1⟩, by rw [i2]; ring⟩

/-- The variation of `f` over chains from `u` to `v`. -/
noncomputable def variation (f : Ω → Ω → ℝ) (u v : Ω) : ℝ :=
  sSup ((fun l => chainSum f u l v) '' {l | IsChain u l v})

variable {f ℓ : Ω → Ω → ℝ} (hfl : ∀ a b, a ≤ b → f a b ≤ ℓ a b)
  (hsup : ∀ a b c, a ≤ b → b ≤ c → ℓ a b + ℓ b c ≤ ℓ a c)
  (hsub : ∀ a b c, a ≤ b → b ≤ c → f a c ≤ f a b + f b c)
include hfl hsup

theorem bddAbove_chainSums (u v : Ω) :
    BddAbove ((fun l => chainSum f u l v) '' {l | IsChain u l v}) := by
  refine ⟨ℓ u v, ?_⟩
  rintro _ ⟨l, hl, rfl⟩
  exact chainSum_le hfl hsup hl

omit hfl hsup in
theorem nonempty_chainSums {u v : Ω} (huv : u ≤ v) :
    ((fun l => chainSum f u l v) '' {l | IsChain u l v}).Nonempty :=
  ⟨_, [], by simpa only [Set.mem_ofPred_eq, IsChain] using huv, rfl⟩

theorem le_variation {u v : Ω} (huv : u ≤ v) : f u v ≤ variation f u v :=
  le_csSup (bddAbove_chainSums hfl hsup u v)
    ⟨[], by simpa only [Set.mem_ofPred_eq, IsChain] using huv, rfl⟩

theorem variation_le {u v : Ω} (huv : u ≤ v) : variation f u v ≤ ℓ u v := by
  refine csSup_le (nonempty_chainSums huv) ?_
  rintro _ ⟨l, hl, rfl⟩
  exact chainSum_le hfl hsup hl

include hsub in
theorem variation_add {u v w : Ω} (huv : u ≤ v) (hvw : v ≤ w) :
    variation f u w = variation f u v + variation f v w := by
  apply le_antisymm
  · refine csSup_le (nonempty_chainSums (huv.trans hvw)) ?_
    rintro _ ⟨l, hl, rfl⟩
    obtain ⟨l₁, l₂, h₁, h₂, hs⟩ := exists_split hsub hl huv hvw
    have a₁ := le_csSup (bddAbove_chainSums hfl hsup u v) ⟨l₁, h₁, rfl⟩
    have a₂ := le_csSup (bddAbove_chainSums hfl hsup v w) ⟨l₂, h₂, rfl⟩
    simp only at a₁ a₂ ⊢
    unfold variation
    linarith
  · have key : ∀ a ∈ (fun l => chainSum f u l v) '' {l | IsChain u l v},
        a + variation f v w ≤ variation f u w := by
      rintro _ ⟨l₁, h₁, rfl⟩
      have : variation f v w ≤ variation f u w - chainSum f u l₁ v := by
        refine csSup_le (nonempty_chainSums hvw) ?_
        rintro _ ⟨l₂, h₂, rfl⟩
        obtain ⟨hc, he⟩ := chain_append f h₁ h₂
        have := le_csSup (bddAbove_chainSums hfl hsup u w) ⟨_, hc, rfl⟩
        simp only at this
        unfold variation
        linarith
      linarith
    have : variation f u v ≤ variation f u w - variation f v w :=
      csSup_le (nonempty_chainSums huv) fun a ha => by linarith [key a ha]
    linarith

end Chains

theorem intrinsicTime : IntrinsicTime := by
  intro Ω X _ _ _ _ _ Φ ℓ hdiv hcon hsup hcont hgrowth
  have hsub : ∀ a b c, a ≤ b → b ≤ c → ‖Φ a c - 1‖ ≤ ‖Φ a b - 1‖ + ‖Φ b c - 1‖ := by
    intro a b c hab hbc
    have e : Φ a c - 1 = Φ a b * (Φ b c - 1) + (Φ a b - 1) := by
      rw [hdiv a b c hab hbc]; noncomm_ring
    calc ‖Φ a c - 1‖ = ‖Φ a b * (Φ b c - 1) + (Φ a b - 1)‖ := by rw [e]
      _ ≤ ‖Φ a b * (Φ b c - 1)‖ + ‖Φ a b - 1‖ := norm_add_le _ _
      _ ≤ ‖Φ a b‖ * ‖Φ b c - 1‖ + ‖Φ a b - 1‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ 1 * ‖Φ b c - 1‖ + ‖Φ a b - 1‖ := by gcongr; exact hcon a b hab
      _ = ‖Φ a b - 1‖ + ‖Φ b c - 1‖ := by ring
  set f : Ω → Ω → ℝ := fun u v => ‖Φ u v - 1‖ with hf
  have hfl : ∀ a b, a ≤ b → f a b ≤ ℓ a b := hgrowth
  have hsub' : ∀ a b c, a ≤ b → b ≤ c → f a c ≤ f a b + f b c := hsub
  set V := variation f with hV
  have hVadd : ∀ u v w, u ≤ v → v ≤ w → V u w = V u v + V v w := fun u v w huv hvw =>
    variation_add hfl hsup hsub' huv hvw
  have hVle : ∀ u v, u ≤ v → V u v ≤ ℓ u v := fun u v huv => variation_le hfl hsup huv
  have hleV : ∀ u v, u ≤ v → f u v ≤ V u v := fun u v huv => le_variation hfl hsup huv
  have hV0 : ∀ u v, u ≤ v → 0 ≤ V u v := fun u v huv => (norm_nonneg _).trans (hleV u v huv)
  have hℓ0 : ∀ x, ℓ x x = 0 := by
    intro x
    have h1 := hsup x x x le_rfl le_rfl
    have h2 := (norm_nonneg _).trans (hgrowth x x le_rfl)
    linarith
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨o⟩⟩
  · exact ⟨fun _ => 0, fun u => isEmptyElim u, continuous_const, fun u => isEmptyElim u,
      fun u => isEmptyElim u⟩
  classical
  let τ : Ω → ℝ := fun u => if o ≤ u then V o u else -V u o
  have hinc : ∀ u v, u ≤ v → τ v - τ u = V u v := by
    intro u v huv
    by_cases hu : o ≤ u
    · have hv : o ≤ v := hu.trans huv
      simp only [τ, if_pos hu, if_pos hv]
      linarith [hVadd o u v hu huv]
    · by_cases hv : o ≤ v
      · simp only [τ, if_neg hu, if_pos hv]
        linarith [hVadd u o v (le_of_not_ge hu) hv]
      · simp only [τ, if_neg hu, if_neg hv]
        linarith [hVadd u v o huv (le_of_not_ge hv)]
  have hdist : ∀ x y, ‖τ y - τ x‖ ≤ ℓ (min x y) (max x y) := by
    intro x y
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy, hinc x y hxy, Real.norm_eq_abs,
        abs_of_nonneg (hV0 x y hxy)]
      exact hVle x y hxy
    · rw [min_eq_right hyx, max_eq_left hyx, norm_sub_rev, hinc y x hyx, Real.norm_eq_abs,
        abs_of_nonneg (hV0 y x hyx)]
      exact hVle y x hyx
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    linarith [hinc u v huv, hV0 u v huv]
  · refine continuous_iff_continuousAt.2 fun x => ?_
    have hg : Continuous fun y => ℓ (min x y) (max x y) := by
      have hc : Continuous fun y : Ω => (min x y, max x y) :=
        (continuous_const.min continuous_id).prodMk (continuous_const.max continuous_id)
      exact hcont.comp_continuous hc fun y => min_le_max
    have hlim : Tendsto (fun y => ℓ (min x y) (max x y)) (𝓝 x) (𝓝 0) := by
      have := hg.tendsto x
      simpa only [min_self, max_self, hℓ0] using this
    exact tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun y => hdist x y) hlim)
  · intro u v huv
    rw [hinc u v huv]; exact hVle u v huv
  · intro u v huv
    rw [hinc u v huv]; exact hleV u v huv

end DivisibleIntrinsicTime
