import ZarembaSeven.OddSideSizeLawDepth

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The ratio of the odd halves against the cofactor bound on the odd reach.

* `size_prod_le` (SIZE): at every production `13 s X s Y ≤ 42 7 ^ β s U` (the q-entry of the
  junction, the end windows of the halves, the letter `x ≥ 1`).
* `reach_le_of_ratio`: a ratio bound `ρ` of the odd halves at every name of the odd reach gives
  `s U ≤ 23 ρ` on the odd reach (induction from `s star = 1`; `13 (23 ρ + 1) ^ 2 > 294 · 23 ρ ^ 2`).
  So finiteness of the ratio `ρ (U, 1) = ε (X 1 U) s (Y 1 U) / s (X 1 U)` on the odd reach is the
  cofactor bound itself, not a weaker condition.
* `rhoSet`, `rhoSet_finite_of_bound`, `ratio_of_rhoSet_finite`, `rhoSet_finite_iff`: the same
  stated literally: the set of values of `ρ (U, 1)` on the odd reach is finite iff `s` is bounded
  on the odd reach (with `s star = 1`).
* `pathRho`, `a_frac_path` (regression form, every depth at once): along an `X`-path
  the forward fraction `a V (m) / (s V 7 ^ m)` is the fraction of the descendant at the bottom
  plus one ratio term `ρ / (s 7 ^ m)` per depth (DigitA divided by `s X s V 7 ^ m`).

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). -/

/-- (SIZE) At every production the cofactors of the two halves and of the name obey
`13 s X s Y ≤ 42 7 ^ β s U`: the q-entry of the junction, the end windows of the halves and the
letter `x ≥ 1`. -/
theorem size_prod_le {ι : Type*} (N₀ : ℕ) (s : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hs : ∀ U, 0 < s U) (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
    (U : ι) (β : ℕ) (hβ : β < 2) :
    13 * (s (X β U) * s (Y β U)) ≤ 42 * 7 ^ β * s U := by
  have hqU := hq (2 * N₀ + β) (by omega) U
  rw [hW N₀ le_rfl β hβ U, junctionMat_q, hq N₀ le_rfl, hq N₀ le_rfl] at hqU
  obtain ⟨hX1, -⟩ := hends N₀ le_rfl (X β U)
  obtain ⟨-, hY2⟩ := hends N₀ le_rfl (Y β U)
  rw [hq N₀ le_rfl] at hX1 hY2
  have h7 : (7 : ℤ) ^ (2 * N₀ + β) = 7 ^ β * (7 ^ N₀ * 7 ^ N₀) := by ring
  rw [h7] at hqU
  set R : ℤ := 7 ^ N₀ with hR
  have hRpos : 0 < R := by positivity
  have hsX := hs (X β U)
  have hsY := hs (Y β U)
  have hx1 := (hx β U).1
  have hqX : 0 ≤ s (X β U) * R := by positivity
  have hqY : 0 ≤ s (Y β U) * R := by positivity
  have t1 := mul_nonneg (mul_nonneg (sub_nonneg.2 hx1) hqX) hqY
  have t2 := mul_nonneg (sub_nonneg.2 hX1) hqY
  have t3 := mul_nonneg (sub_nonneg.2 hY2) hqX
  have key : 13 * (s (X β U) * s (Y β U)) * (R * R) ≤ 42 * 7 ^ β * s U * (R * R) := by
    nlinarith
  exact le_of_mul_le_mul_right key (by positivity)

/-- (Ratio bound gives the cofactor bound) If at every name reached by odd moves the two odd
halves have cofactor ratio at most `ρ` both ways, every reached name has `s U ≤ 23 ρ`. -/
theorem reach_le_of_ratio {ι : Type*} (N₀ : ℕ) (s : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat) (star : ι)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hs : ∀ U, 0 < s U) (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
    (h1 : s star = 1) (ρ : ℤ) (hρ : 1 ≤ ρ)
    (hrat : ∀ U, OddReach X Y star U →
      s (X 1 U) ≤ ρ * s (Y 1 U) ∧ s (Y 1 U) ≤ ρ * s (X 1 U)) :
    ∀ U, OddReach X Y star U → s U ≤ 23 * ρ := by
  intro U hU
  induction hU with
  | base => rw [h1]; linarith
  | @left V hV ih =>
    have hS := size_prod_le N₀ s x X Y W hW hq hs hx hends V 1 (by norm_num)
    norm_num at hS
    have hr := (hrat V hV).1
    have hsX := hs (X 1 V)
    have hsY := hs (Y 1 V)
    by_contra hc
    rw [not_le] at hc
    have e1 := mul_le_mul_of_nonneg_left hr hsX.le
    have e2 := mul_le_mul_of_nonneg_left hS (by linarith : (0 : ℤ) ≤ ρ)
    have e3 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℤ) ≤ ρ)
    nlinarith
  | @right V hV ih =>
    have hS := size_prod_le N₀ s x X Y W hW hq hs hx hends V 1 (by norm_num)
    norm_num at hS
    have hr := (hrat V hV).2
    have hsX := hs (X 1 V)
    have hsY := hs (Y 1 V)
    by_contra hc
    rw [not_le] at hc
    have e1 := mul_le_mul_of_nonneg_left hr hsY.le
    have e2 := mul_le_mul_of_nonneg_left hS (by linarith : (0 : ℤ) ≤ ρ)
    have e3 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℤ) ≤ ρ)
    nlinarith

/-- The values `ρ (U, 1) = ε (X 1 U) s (Y 1 U) / s (X 1 U)` of the ratio of the odd halves on
the odd reach. -/
def rhoSet {ι : Type*} (s ε : ι → ℤ) (X Y : ℕ → ι → ι) (star : ι) : Set ℚ :=
  {r | ∃ U, OddReach X Y star U ∧ r = (ε (X 1 U) * s (Y 1 U) : ℚ) / s (X 1 U)}

/-- A cofactor bound on the odd reach leaves finitely many ratio values. -/
theorem rhoSet_finite_of_bound {ι : Type*} (s ε : ι → ℤ) (X Y : ℕ → ι → ι) (star : ι)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1)
    (B : ℤ) (hB : ∀ U, OddReach X Y star U → s U ≤ B) : (rhoSet s ε X Y star).Finite := by
  have hfin : (((Finset.Icc (-B) B ×ˢ Finset.Icc 1 B).image
      (fun p : ℤ × ℤ => (p.1 : ℚ) / p.2) : Finset ℚ) : Set ℚ).Finite := Finset.finite_toSet _
  refine hfin.subset ?_
  rintro r ⟨U, hU, rfl⟩
  have hX := hB _ (OddReach.left hU)
  have hY := hB _ (OddReach.right hU)
  have hsX := hs (X 1 U)
  have hsY := hs (Y 1 U)
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
    Finset.mem_Icc]
  refine ⟨(ε (X 1 U) * s (Y 1 U), s (X 1 U)), ⟨⟨?_, ?_⟩, by omega, hX⟩, by push_cast; ring⟩ <;>
    rcases hε (X 1 U) with h | h <;> rw [h] <;> linarith

/-- Finitely many ratio values give a two-sided ratio bound of the odd halves on the odd reach. -/
theorem ratio_of_rhoSet_finite {ι : Type*} (s ε : ι → ℤ) (X Y : ℕ → ι → ι) (star : ι)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1)
    (hfin : (rhoSet s ε X Y star).Finite) :
    ∃ ρ : ℤ, 1 ≤ ρ ∧ ∀ U, OddReach X Y star U →
      s (X 1 U) ≤ ρ * s (Y 1 U) ∧ s (Y 1 U) ≤ ρ * s (X 1 U) := by
  obtain ⟨M, hM⟩ := (hfin.image (fun r : ℚ => |r| + |r|⁻¹)).bddAbove
  refine ⟨max 1 ⌈M⌉, le_max_left _ _, fun U hU => ?_⟩
  have hmem := hM ⟨_, ⟨U, hU, rfl⟩, rfl⟩
  have ha : (0 : ℚ) < s (Y 1 U) := by exact_mod_cast hs (Y 1 U)
  have hb : (0 : ℚ) < s (X 1 U) := by exact_mod_cast hs (X 1 U)
  have habs : |(ε (X 1 U) * s (Y 1 U) : ℚ) / s (X 1 U)| = (s (Y 1 U) : ℚ) / s (X 1 U) := by
    rcases hε (X 1 U) with h | h <;> rw [h] <;> push_cast <;>
      simp only [one_mul, neg_one_mul, neg_div, abs_neg] <;> exact abs_of_pos (div_pos ha hb)
  simp only [habs, inv_div] at hmem
  have hρ : M ≤ ((max 1 ⌈M⌉ : ℤ) : ℚ) :=
    le_trans (Int.le_ceil M) (by exact_mod_cast le_max_right _ _)
  have h1 : (s (Y 1 U) : ℚ) / s (X 1 U) ≤ ((max 1 ⌈M⌉ : ℤ) : ℚ) := by
    have := div_pos hb ha
    linarith
  have h2 : (s (X 1 U) : ℚ) / s (Y 1 U) ≤ ((max 1 ⌈M⌉ : ℤ) : ℚ) := by
    have := div_pos ha hb
    linarith
  rw [div_le_iff₀ hb] at h1
  rw [div_le_iff₀ ha] at h2
  constructor
  · have : (s (X 1 U) : ℚ) ≤ ((max 1 ⌈M⌉ : ℤ) : ℚ) * s (Y 1 U) := by linarith
    exact_mod_cast this
  · have : (s (Y 1 U) : ℚ) ≤ ((max 1 ⌈M⌉ : ℤ) : ℚ) * s (X 1 U) := by linarith
    exact_mod_cast this

/-- (The ratio law ⇔ the cofactor bound) In a system with `s star = 1`, the ratio of the odd halves takes finitely many
values on the odd reach if and only if the cofactors are bounded on the odd reach. -/
theorem rhoSet_finite_iff {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat) (star : ι)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
    (h1 : s star = 1) :
    (rhoSet s ε X Y star).Finite ↔ ∃ B : ℤ, ∀ U, OddReach X Y star U → s U ≤ B := by
  constructor
  · intro hfin
    obtain ⟨ρ, hρ, hrat⟩ := ratio_of_rhoSet_finite s ε X Y star hs hε hfin
    exact ⟨23 * ρ, reach_le_of_ratio N₀ s x X Y W star hW hq hs hx hends h1 ρ hρ hrat⟩
  · rintro ⟨B, hB⟩
    exact rhoSet_finite_of_bound s ε X Y star hs hε B hB

/-- The ratio sum along an `X`-path: one term `ρ (V, γ) / (s V 7 ^ m)` per depth, `m` the level of
the name on the path. -/
def pathRho {ι : Type*} (s ε : ι → ℤ) (X Y : ℕ → ι → ι) : List ℕ → ι → ℕ → ℚ
  | [], _, _ => 0
  | γ :: π, V, j =>
    (ε (X γ V) * s (Y γ V) : ℚ) / s (X γ V) / (s V * 7 ^ pathLevel (γ :: π) j) +
      pathRho s ε X Y π (X γ V) j

/-- (Regression form, every depth) Along an `X`-path `π` of any length the forward fraction of a
name at the top level is the forward fraction of the descendant at the bottom level plus one ratio
term per depth: `a V (m) / (s V 7 ^ m) = a (xDesc π V) (j) / (s 7 ^ j) + pathRho π V j`. -/
theorem a_frac_path {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (j : ℕ) (hj : N₀ ≤ j) :
    ∀ (π : List ℕ), (∀ γ ∈ π, γ < 2) → ∀ V,
      ((W (pathLevel π j) V).a : ℚ) / (s V * 7 ^ pathLevel π j) =
        ((W j (xDesc X π V)).a : ℚ) / (s (xDesc X π V) * 7 ^ j) + pathRho s ε X Y π V j := by
  intro π
  induction π with
  | nil => intro _ V; simp [pathLevel, xDesc, pathRho]
  | cons γ π ih =>
    intro hπ V
    have hγ : γ < 2 := hπ γ (by simp)
    have ih' := ih (fun g hg => hπ g (by simp [hg])) (X γ V)
    set n := pathLevel π j with hn
    have hnN : N₀ ≤ n := le_trans hj (le_pathLevel π j)
    have hF := fold_a_digit N₀ s ε x X Y W hW hq hdet V γ hγ n hnN
    have hQ : ((s (X γ V)) : ℚ) * (W (2 * n + γ) V).a =
        s V * 7 ^ (n + γ) * (W n (X γ V)).a + ε (X γ V) * s (Y γ V) := by exact_mod_cast hF
    have hsX : ((s (X γ V)) : ℚ) ≠ 0 := by exact_mod_cast (hs (X γ V)).ne'
    have hsV : ((s V) : ℚ) ≠ 0 := by exact_mod_cast (hs V).ne'
    have haV : ((W (2 * n + γ) V).a : ℚ) =
        (s V * 7 ^ (n + γ) * (W n (X γ V)).a + ε (X γ V) * s (Y γ V)) / s (X γ V) := by
      rw [eq_div_iff hsX]; linarith
    have hlev : pathLevel (γ :: π) j = 2 * n + γ := by simp only [pathLevel, hn]
    simp only [xDesc, pathRho, hlev]
    have key : ((W (2 * n + γ) V).a : ℚ) / (s V * 7 ^ (2 * n + γ)) =
        ((W n (X γ V)).a : ℚ) / (s (X γ V) * 7 ^ n) +
          (ε (X γ V) * s (Y γ V) : ℚ) / s (X γ V) / (s V * 7 ^ (2 * n + γ)) := by
      rw [haV]
      field_simp
      ring
    rw [key, ih']
    ring

end ZarembaSeven
