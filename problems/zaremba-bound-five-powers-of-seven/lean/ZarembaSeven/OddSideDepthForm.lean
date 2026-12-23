import ZarembaSeven.OddSideDepthThree

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The form of the gap package uniform in the depth `d`.

* `xDesc`, `pathLevel`: the descendant of a name through the `X` halves along a bit path, and the
  level at the top of the path from the level `j` at its bottom.
* `link_child` (LP, one step): a link `c₁ (s B a_A - s A a_B) = c₂ s A s B 7 ^ n` held at every
  level `n ≥ N₀` gives the equal `κ` of the `X`-children (`K = 0`, since `7 ^ (m + γ) ∣ K` at every
  level `m`) and the same link on `(X γ A, X γ B)` at every level.
* `link_path`, `kappa_path` (LP, every depth): the link and the `κ` law on every pair of common
  `X`-descendants `(xDesc X π A, xDesc X π B)`, by induction on the path `π`.
* `link_path_cofactor`: the cofactor laws of the link at every depth.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). -/

/-- The descendant of `V` through the `X` halves along the bit path `π` (first bit at the top). -/
def xDesc {ι : Type*} (X : ℕ → ι → ι) : List ℕ → ι → ι
  | [], V => V
  | γ :: π, V => xDesc X π (X γ V)

/-- The level at the top of the bit path `π` when its bottom is at the level `j`. -/
def pathLevel : List ℕ → ℕ → ℕ
  | [], j => j
  | γ :: π, j => 2 * pathLevel π j + γ

/-- The level at the top of a path is at least the level at its bottom. -/
theorem le_pathLevel (π : List ℕ) (j : ℕ) : j ≤ pathLevel π j := by
  induction π with
  | nil => simp [pathLevel]
  | cons γ π ih => simp only [pathLevel]; omega

/-- `k < 7 ^ k` as integers. -/
theorem natCast_lt_seven_pow (k : ℕ) : (k : ℤ) < 7 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; push_cast; nlinarith

/-- (LP, one step) A link held at every level `n ≥ N₀` passes to the `X`-children: their `κ` are
equal (`K = 0`, since `7 ^ (m + γ)` divides the constant `K` at every level `m`) and they carry the
same link `(c₂, c₁)` at every level `m ≥ N₀`. -/
theorem link_child {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (A B : ι) (c₁ c₂ : ℤ)
    (hl : ∀ n, N₀ ≤ n →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (γ : ℕ) (hγ : γ < 2) :
    c₁ * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) -
        s A * s (X γ A) * ε (X γ B) * s (Y γ B)) = 0 ∧
      ∀ m, N₀ ≤ m → c₁ * (s (X γ B) * (W m (X γ A)).a - s (X γ A) * (W m (X γ B)).a) =
        c₂ * s (X γ A) * s (X γ B) * 7 ^ m := by
  set K := c₁ * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) -
    s A * s (X γ A) * ε (X γ B) * s (Y γ B)) with hK
  have key : ∀ m, N₀ ≤ m → 7 ^ γ * 7 ^ m * (c₁ * s A * s B *
      (s (X γ B) * (W m (X γ A)).a - s (X γ A) * (W m (X γ B)).a) -
      c₂ * s A * s B * s (X γ A) * s (X γ B) * 7 ^ m) + K = 0 := by
    intro m hm
    obtain ⟨hA, -, -⟩ := tree_ends N₀ s ε x X Y W hW hq hdet A m γ hγ hm
    obtain ⟨hB, -, -⟩ := tree_ends N₀ s ε x X Y W hW hq hdet B m γ hγ hm
    have hL := hl (2 * m + γ) (by omega)
    have e : (7 : ℤ) ^ (2 * m + γ) = 7 ^ γ * 7 ^ m * 7 ^ m := by ring
    rw [e] at hL
    rw [hK]
    linear_combination s (X γ A) * s (X γ B) * hL - c₁ * s B * s (X γ B) * hA +
      c₁ * s A * s (X γ A) * hB
  have hK0 : K = 0 := by
    have m0 := key (N₀ + K.natAbs) (by omega)
    have hdvd : (7 : ℤ) ^ γ * 7 ^ (N₀ + K.natAbs) ∣ K :=
      ⟨-(c₁ * s A * s B * (s (X γ B) * (W (N₀ + K.natAbs) (X γ A)).a -
        s (X γ A) * (W (N₀ + K.natAbs) (X γ B)).a) -
        c₂ * s A * s B * s (X γ A) * s (X γ B) * 7 ^ (N₀ + K.natAbs)),
        by linear_combination m0⟩
    have hlt : |K| < 7 ^ γ * 7 ^ (N₀ + K.natAbs) := by
      have h1 : (K.natAbs : ℤ) < 7 ^ K.natAbs := natCast_lt_seven_pow _
      have h2 : (7 : ℤ) ^ K.natAbs ≤ 7 ^ (N₀ + K.natAbs) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (1 : ℤ) ≤ 7 ^ γ := one_le_pow₀ (by norm_num)
      have h4 : (0 : ℤ) ≤ 7 ^ (N₀ + K.natAbs) := by positivity
      rw [Int.abs_eq_natAbs]
      nlinarith
    exact Int.eq_zero_of_abs_lt_dvd hdvd hlt
  refine ⟨hK0, fun m hm => ?_⟩
  have km := key m hm
  rw [hK0, add_zero] at km
  have h7 : (7 : ℤ) ^ γ * 7 ^ m ≠ 0 := by positivity
  have hAB : s A * s B ≠ 0 := (mul_pos (hs A) (hs B)).ne'
  have h1 := (mul_eq_zero.1 km).resolve_left h7
  apply mul_left_cancel₀ hAB
  linear_combination h1

/-- (LP, every depth) The link of a pair held at every level passes to every pair of common
`X`-descendants, by induction on the path. -/
theorem link_path {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (c₁ c₂ : ℤ) (π : List ℕ) (hπ : ∀ γ ∈ π, γ < 2) :
    ∀ A B : ι, (∀ n, N₀ ≤ n →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n) →
      ∀ m, N₀ ≤ m →
        c₁ * (s (xDesc X π B) * (W m (xDesc X π A)).a -
          s (xDesc X π A) * (W m (xDesc X π B)).a) =
          c₂ * s (xDesc X π A) * s (xDesc X π B) * 7 ^ m := by
  induction π with
  | nil => intro A B hl m hm; exact hl m hm
  | cons γ π ih =>
    intro A B hl m hm
    have hγ : γ < 2 := hπ γ (by simp)
    have hπ' : ∀ g ∈ π, g < 2 := fun g hg => hπ g (by simp [hg])
    exact ih hπ' (X γ A) (X γ B)
      (link_child N₀ s ε x X Y W hW hq hdet hs A B c₁ c₂ hl γ hγ).2 m hm

/-- (LP, the `κ` law at every depth) The `X`-children of every pair of common `X`-descendants of a
linked pair carry equal `κ`. -/
theorem kappa_path {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (c₁ c₂ : ℤ) (π : List ℕ) (hπ : ∀ γ ∈ π, γ < 2) (A B : ι)
    (hl : ∀ n, N₀ ≤ n →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (γ : ℕ) (hγ : γ < 2) :
    c₁ * (s (xDesc X π B) * s (X γ (xDesc X π B)) * ε (X γ (xDesc X π A)) *
        s (Y γ (xDesc X π A)) -
      s (xDesc X π A) * s (X γ (xDesc X π A)) * ε (X γ (xDesc X π B)) *
        s (Y γ (xDesc X π B))) = 0 :=
  (link_child N₀ s ε x X Y W hW hq hdet hs (xDesc X π A) (xDesc X π B) c₁ c₂
    (link_path N₀ s ε x X Y W hW hq hdet hs c₁ c₂ π hπ A B hl) γ hγ).1

/-- The cofactor laws of a link at every depth: along every common path the two cofactors divide
`c₁` times each other, and `c₁` divides their product when it is prime to `c₂ 7 ^ N₀`. -/
theorem link_path_cofactor {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (c₁ c₂ : ℤ) (π : List ℕ)
    (hπ : ∀ γ ∈ π, γ < 2) (A B : ι)
    (hl : ∀ n, N₀ ≤ n →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n) :
    s (xDesc X π A) ∣ c₁ * s (xDesc X π B) ∧ s (xDesc X π B) ∣ c₁ * s (xDesc X π A) ∧
      (IsCoprime c₁ (c₂ * 7 ^ N₀) → c₁ ∣ s (xDesc X π A) * s (xDesc X π B)) := by
  have h := link_path N₀ s ε x X Y W hW hq hdet hs c₁ c₂ π hπ A B hl N₀ le_rfl
  have cA := isCoprime_a_cofactor (W N₀ (xDesc X π A)) _ N₀
    (by rw [hdet N₀ le_rfl]; exact hε _) (hq N₀ le_rfl (xDesc X π A))
  have cB := isCoprime_a_cofactor (W N₀ (xDesc X π B)) _ N₀
    (by rw [hdet N₀ le_rfl]; exact hε _) (hq N₀ le_rfl (xDesc X π B))
  obtain ⟨d1, d2⟩ := link_cofactor_law _ _ _ _ _ _ _ h cA cB
  exact ⟨d1, d2, fun hc => link_den_dvd _ _ _ _ _ _ _ h hc⟩

end ZarembaSeven
