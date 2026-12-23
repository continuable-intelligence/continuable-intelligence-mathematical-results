import ZarembaSeven.Carried
import ZarembaSeven.OddLaws

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The level assembly of a binary carried fold system.

A binary carried fold system has names `ι` with a cofactor `s U`, a determinant `ε U` and, for
each digit `β < 2`, a connector `x β U` and a production `U = F(X β U, x β U, Y β U)`. Its words
`W n U` (`n ≥ 1`) are produced by the binary digits of the level:
`W (2 n + β) U = W n (X β U) [[x β U, -1], [1, 0]] (W n (Y β U))ᵀ`, so every level `n ≥ 2` is
reached from the level one. A link `(A, B, n, m) ∈ Λ` at the level `k` says
`m (s_B a_A - s_A a_B) = n s_A s_B 7 ^ k`.

* `fold_b_gen`, `fold_a_gen`: the end values of a fold of two words of the level `R` with the
  denominator `s g R²` (`g = 1` for the even production, `g = 7` for the odd one).
* `fold_rel_lift_gen`, `link_lift_gen`: `fold_rel_lift` and `link_lift` for both productions.
* `carried_levels_bits`: if the determinants multiply, the halves of every production carry the
  same `λ` for every digit of the level below, the Y-parents of the halves are linked with the
  difference `7 ^ β s_U / (s_X s_Y) - x`, every link carries the same `κ` and is closed under both
  X-parents, and the denominators of the levels one, two and three, the determinants and the links
  hold at the level one, then every level `n ≥ 1` has the denominators `s U 7 ^ n`, the
  determinants and the links (strong induction on `n` over its binary digits);
  `carried_levels_bits_witness` shows that its hypotheses are satisfiable. -/

/-- The reversed end of a fold of two words of the level `R` with the denominator `s g R²`. -/
theorem fold_b_gen (X Y : Mat) (x R g s sX sY : ℤ) (hR : R ≠ 0) (hX : X.q = sX * R)
    (hY : Y.q = sY * R) (hF : (junctionMat X x (-1) Y).q = s * (g * R ^ 2)) :
    (junctionMat X x (-1) Y).b * sY = g * s * R * Y.a - det Y * sX := by
  have h := (fold_ends X Y x).2
  rw [hY, hF, hX] at h
  have : R * ((junctionMat X x (-1) Y).b * sY - (g * s * R * Y.a - det Y * sX)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hR
  · linear_combination h0

/-- The forward end of a fold of two words of the level `R` with the denominator `s g R²`. -/
theorem fold_a_gen (X Y : Mat) (x R g s sX sY : ℤ) (hR : R ≠ 0) (hX : X.q = sX * R)
    (hY : Y.q = sY * R) (hF : (junctionMat X x (-1) Y).q = s * (g * R ^ 2)) :
    (junctionMat X x (-1) Y).a * sX = g * s * R * X.a + det X * sY := by
  have h := (fold_ends X Y x).1
  rw [hY, hF, hX] at h
  have : R * ((junctionMat X x (-1) Y).a * sX - (g * s * R * X.a + det X * sY)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hR
  · linear_combination h0

/-- `fold_rel_lift` for both productions: halves `τ₁ = F(X₁, x₁, Y₁)`, `τ₂ = F(X₂, x₂, Y₂)` of the
denominators `s₁ g R²`, `s₂ g R²` with the same `λ` and Y-parents whose forward values differ by
exactly `h s_σ / (s₁ s₂) - x` fold into the denominator `s_σ h (g R²)²`. -/
theorem fold_rel_lift_gen (X₁ Y₁ X₂ Y₂ : Mat) (x₁ x₂ x R g h s₁ s₂ sσ sX₁ sY₁ sX₂ sY₂ : ℤ)
    (hR : R ≠ 0) (hX₁ : X₁.q = sX₁ * R) (hY₁ : Y₁.q = sY₁ * R) (hX₂ : X₂.q = sX₂ * R)
    (hY₂ : Y₂.q = sY₂ * R) (h₁ : (junctionMat X₁ x₁ (-1) Y₁).q = s₁ * (g * R ^ 2))
    (h₂ : (junctionMat X₂ x₂ (-1) Y₂).q = s₂ * (g * R ^ 2)) (hsY : sY₁ * sY₂ ≠ 0)
    (hC : s₂ * det Y₁ * sX₁ * sY₂ = s₁ * det Y₂ * sX₂ * sY₁)
    (hrel : s₁ * s₂ * (sY₂ * Y₁.a - sY₁ * Y₂.a) = (h * sσ - x * s₁ * s₂) * R * sY₁ * sY₂) :
    (junctionMat (junctionMat X₁ x₁ (-1) Y₁) x (-1) (junctionMat X₂ x₂ (-1) Y₂)).q =
      sσ * (h * (g * R ^ 2) ^ 2) := by
  have b₁ := fold_b_gen X₁ Y₁ x₁ R g s₁ sX₁ sY₁ hR hX₁ hY₁ h₁
  have b₂ := fold_b_gen X₂ Y₂ x₂ R g s₂ sX₂ sY₂ hR hX₂ hY₂ h₂
  set τ₁ := junctionMat X₁ x₁ (-1) Y₁ with hτ₁
  set τ₂ := junctionMat X₂ x₂ (-1) Y₂ with hτ₂
  have key : (sY₁ * sY₂) * (x * s₁ * s₂ * (g * R ^ 2) + s₂ * τ₁.b - s₁ * τ₂.b -
      h * sσ * (g * R ^ 2)) = 0 := by
    linear_combination s₂ * sY₂ * b₁ - s₁ * sY₁ * b₂ + g * R * hrel - hC
  have hbr : x * s₁ * s₂ * (g * R ^ 2) + s₂ * τ₁.b - s₁ * τ₂.b = h * sσ * (g * R ^ 2) := by
    rcases mul_eq_zero.1 key with h0 | h0
    · exact absurd h0 hsY
    · linear_combination h0
  rw [junctionMat_q, h₁, h₂]
  linear_combination (g * R ^ 2) * hbr

/-- `link_lift` for both productions: equal `κ` and a link of the X-parents give the link of the
folds of the denominators `s_U g R²`, `s_V g R²`. -/
theorem link_lift_gen (XU YU XV YV : Mat) (xU xV R g sU sV sXU sYU sXV sYV c₁ c₂ : ℤ)
    (hR : R ≠ 0) (hXU : XU.q = sXU * R) (hYU : YU.q = sYU * R) (hXV : XV.q = sXV * R)
    (hYV : YV.q = sYV * R) (hU : (junctionMat XU xU (-1) YU).q = sU * (g * R ^ 2))
    (hV : (junctionMat XV xV (-1) YV).q = sV * (g * R ^ 2)) (hs : sXU * sXV ≠ 0)
    (hκ : c₁ * (sV * sXV * det XU * sYU - sU * sXU * det XV * sYV) = 0)
    (hX : c₁ * sU * sV * (sXV * XU.a - sXU * XV.a) = c₂ * R * sXU * sXV) :
    c₁ * (sV * (junctionMat XU xU (-1) YU).a - sU * (junctionMat XV xV (-1) YV).a) =
      c₂ * (g * R ^ 2) := by
  have aU := fold_a_gen XU YU xU R g sU sXU sYU hR hXU hYU hU
  have aV := fold_a_gen XV YV xV R g sV sXV sYV hR hXV hYV hV
  have h : (sXU * sXV) * (c₁ * (sV * (junctionMat XU xU (-1) YU).a -
      sU * (junctionMat XV xV (-1) YV).a) - c₂ * (g * R ^ 2)) = 0 := by
    linear_combination c₁ * sV * sXV * aU - c₁ * sU * sXU * aV + g * R * hX + hκ
  rcases mul_eq_zero.1 h with h0 | h0
  · exact absurd h0 hs
  · linear_combination h0

/-- The level of a production: `7 ^ (2 k + β) = 7 ^ β (7 ^ k) ²`. -/
theorem pow_seven_bits (k β : ℕ) : (7 : ℤ) ^ (2 * k + β) = 7 ^ β * (7 ^ k) ^ 2 := by
  rw [← pow_mul, ← pow_add]
  congr 1
  ring

/-- The level assembly of a binary carried fold system (statement in the module docstring). -/
theorem carried_levels_bits {ι : Type*} (s ε : ι → ℤ) (x : ℕ → ι → ℤ) (X Y : ℕ → ι → ι)
    (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat)
    (hW : ∀ n, 1 ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hs : ∀ U, 0 < s U) (hε : ∀ β, β < 2 → ∀ U, ε U = ε (X β U) * ε (Y β U))
    (hlam : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
        s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U)))
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hkap : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) - s A * s (X γ A) * ε (X γ B) * s (Y γ B)) = 0)
    (hclosed : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ → (X γ A, X γ B, n, m) ∈ Λ)
    (h1q : ∀ U, (W 1 U).q = s U * 7 ^ 1) (h2q : ∀ U, (W 2 U).q = s U * 7 ^ 2)
    (h3q : ∀ U, (W 3 U).q = s U * 7 ^ 3) (h1det : ∀ U, det (W 1 U) = ε U)
    (h1link : ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * (W 1 A).a - s A * (W 1 B).a) = n * s A * s B * 7 ^ 1) :
    ∀ n, 1 ≤ n → (∀ U, (W n U).q = s U * 7 ^ n) ∧ (∀ U, det (W n U) = ε U) ∧
      (∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
        c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · obtain rfl : n = 1 := by omega
      exact ⟨h1q, h1det, fun A B c₁ c₂ hl => h1link A B c₂ c₁ hl⟩
    obtain ⟨k, β, hβ, rfl⟩ : ∃ k β, β < 2 ∧ n = 2 * k + β :=
      ⟨n / 2, n % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 2).symm⟩
    have hk : 1 ≤ k := by omega
    obtain ⟨kq, kdet, klink⟩ := ih k (by omega) hk
    have h7k : (7 : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    -- denominators at the level `2 k + β`
    have nq : ∀ U, (W (2 * k + β) U).q = s U * 7 ^ (2 * k + β) := by
      intro U
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · obtain rfl : k = 1 := by omega
        interval_cases β
        · simpa using h2q U
        · simpa using h3q U
      obtain ⟨j, γ, hγ, rfl⟩ : ∃ j γ, γ < 2 ∧ k = 2 * j + γ :=
        ⟨k / 2, k % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 2).symm⟩
      have hj : 1 ≤ j := by omega
      obtain ⟨jq, jdet, jlink⟩ := ih j (by omega) hj
      have h7j : (7 : ℤ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [hW _ hk β hβ U, hW j hj γ hγ (X β U), hW j hj γ hγ (Y β U)]
      have e₁ := kq (X β U)
      have e₂ := kq (Y β U)
      rw [hW j hj γ hγ, pow_seven_bits j γ] at e₁ e₂
      rw [pow_seven_bits (2 * j + γ) β, pow_seven_bits j γ]
      refine fold_rel_lift_gen _ _ _ _ (x γ (X β U)) (x γ (Y β U)) (x β U) (7 ^ j) (7 ^ γ) (7 ^ β)
        (s (X β U)) (s (Y β U)) (s U) (s (X γ (X β U))) (s (Y γ (X β U))) (s (X γ (Y β U)))
        (s (Y γ (Y β U))) h7j (jq _) (jq _) (jq _) (jq _) e₁ e₂
        (mul_ne_zero (hs _).ne' (hs _).ne') ?_ ?_
      · rw [jdet, jdet]
        linear_combination hlam β hβ γ hγ U
      · have hl := jlink _ _ _ _ (hprod β hβ γ hγ U)
        linear_combination hl
    refine ⟨nq, fun U => ?_, fun A B c₁ c₂ hl => ?_⟩
    · rw [hW k hk β hβ U, det_junctionMat, kdet, kdet]
      exact (hε β hβ U).symm
    · have hA := nq A
      have hB := nq B
      rw [hW k hk β hβ, pow_seven_bits k β] at hA hB
      have hXl := klink _ _ _ _ (hclosed β hβ A B c₂ c₁ hl)
      have hκ := hkap β hβ A B c₂ c₁ hl
      rw [hW k hk β hβ A, hW k hk β hβ B, pow_seven_bits k β]
      refine link_lift_gen _ _ _ _ (x β A) (x β B) (7 ^ k) (7 ^ β) (s A) (s B) (s (X β A))
        (s (Y β A)) (s (X β B)) (s (Y β B)) c₁ (c₂ * s A * s B) h7k (kq _) (kq _) (kq _) (kq _)
        hA hB (mul_ne_zero (hs _).ne' (hs _).ne') ?_ ?_
      · rw [kdet, kdet]
        linear_combination hκ
      · linear_combination s A * s B * hXl

/-- The hypotheses of `carried_levels_bits` are satisfiable: one name, the cofactor one, the
self-folds with the connectors `1` (`β = 0`) and `7` (`β = 1`), `W n = [[7 ^ n, 0], [0, 0]]`,
`Λ = {(U, U, 0, 1)}`. The matrices of this witness have the determinant zero; a system of words
with the determinants `± 1` and letters at most five is the object asked for by the odd step. -/
theorem carried_levels_bits_witness :
    ∃ (s ε : Unit → ℤ) (x : ℕ → Unit → ℤ) (X Y : ℕ → Unit → Unit)
      (Λ : Set (Unit × Unit × ℤ × ℤ)) (W : ℕ → Unit → Mat),
      (∀ n, 1 ≤ n → ∀ β, β < 2 → ∀ U,
        W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U))) ∧
      (∀ U, 0 < s U) ∧ (∀ β, β < 2 → ∀ U, ε U = ε (X β U) * ε (Y β U)) ∧
      (∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
        s (Y β U) * ε (Y γ (X β U)) * s (X γ (X β U)) * s (Y γ (Y β U)) =
          s (X β U) * ε (Y γ (Y β U)) * s (X γ (Y β U)) * s (Y γ (X β U))) ∧
      (∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
        (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
          s (X β U) * s (Y β U)) ∈ Λ) ∧
      (∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ →
        m * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) -
          s A * s (X γ A) * ε (X γ B) * s (Y γ B)) = 0) ∧
      (∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ → (X γ A, X γ B, n, m) ∈ Λ) ∧
      (∀ U, (W 1 U).q = s U * 7 ^ 1) ∧ (∀ U, (W 2 U).q = s U * 7 ^ 2) ∧
      (∀ U, (W 3 U).q = s U * 7 ^ 3) ∧ (∀ U, det (W 1 U) = ε U) ∧
      (∀ A B n m, (A, B, n, m) ∈ Λ →
        m * (s B * (W 1 A).a - s A * (W 1 B).a) = n * s A * s B * 7 ^ 1) := by
  refine ⟨fun _ => 1, fun _ => 0, fun β _ => 7 ^ β, fun _ => id, fun _ => id, {((), (), 0, 1)},
    fun n _ => ⟨7 ^ n, 0, 0, 0⟩, ?_, fun _ => one_pos, fun _ _ _ => by norm_num,
    fun _ _ _ _ _ => rfl, ?_, ?_, ?_, fun _ => by simp, fun _ => by simp, fun _ => by simp,
    fun _ => by simp [det], ?_⟩
  · intro n _ β _ U
    simp only [junctionMat, junction, mul, tr]
    congr 1 <;> ring
  · intro β _ γ _ U
    simp
  · intro γ _ A B n m h
    simp
  · intro γ _ A B n m h
    simpa using h
  · intro A B n m h
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl, rfl⟩ := h
    simp

end ZarembaSeven
