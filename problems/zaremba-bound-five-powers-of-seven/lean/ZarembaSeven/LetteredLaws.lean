import ZarembaSeven.CarriedBits

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Laws of lettered binary carried systems.

* `fold_cofactor_dvd_right`, `fold_cofactor_dvd_left`, `fold_cofactor_dvd_parent` (G): the cofactor
  triple `(s, s_X, s_Y)` of a fold of determinant `± 1` halves is gcd-closed: every common
  divisor of two of them divides the third (for the parent: a divisor prime to `g R`).
* `fold_left_residue`, `dvd_period_two`, `cofactor_period_law`, `fold_right_residue`,
  `cofactor_period_law_right` (P): a half `Z` of a production of a binary carried system has
  `s_Z ∣ 48 s_U ε s_(Y π Z)` when `s_Z` is prime to seven (`48 = 7 ^ 2 - 1`).
* `link_cofactor_law`, `link_den_dvd` (L): a link `m (s_B a_A - s_A a_B) = n s_A s_B R` forces
  `s_A ∣ m s_B`, `s_B ∣ m s_A`, and `m ∣ s_A s_B` when `m` is prime to `n R`.
* `fold_height_lower`, `fold_height_upper`, `link_height_bound`, `pure_link_height`: a
  lettered fold has the height `7 ^ β s / (s_X s_Y)` in `[13 / 42, (42 x + 29) / 42]`; with the
  equal `κ` of a link this gives `13 s_XZ ^ 2 s_YA ≤ 42 g s_A s_XA`.
* `W7`, `W7_step`, `carried_levels_bits_seven`: the hypotheses of `carried_levels_bits` hold
  with determinant one (one name, connectors one and seven): every law that refutes a lettered
  system must use the connector bound `x ≤ 5`.
* `pure_prefix_exclusion` (obstruction): no lettered binary carried system has a pure name
  `*` with `X 0 * = Y 0 * = X 1 * = *`.

Decide sites: one `interval_cases β` on `β < 2` in `carried_levels_bits_seven` (a fixed domain of
two values, independent of the level; no `decide`, no `native_decide`). -/

/-- (G) A common divisor of the cofactors of a fold and of its left half divides the cofactor of
its right half. -/
theorem fold_cofactor_dvd_right (X Y : Mat) (x R g s sX sY d : ℤ) (hR : R ≠ 0)
    (hX : X.q = sX * R) (hY : Y.q = sY * R) (hF : (junctionMat X x (-1) Y).q = s * (g * R ^ 2))
    (hdX : det X = 1 ∨ det X = -1) (hds : d ∣ s) (hdX' : d ∣ sX) : d ∣ sY := by
  have h := fold_a_gen X Y x R g s sX sY hR hX hY hF
  have h1 : d ∣ det X * sY := by
    have e : det X * sY = (junctionMat X x (-1) Y).a * sX - g * s * R * X.a := by
      linear_combination -h
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right hdX' _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hds g) R) X.a)
  rcases hdX with h2 | h2 <;> rw [h2] at h1
  · simpa using h1
  · simpa using h1

/-- (G) A common divisor of the cofactors of a fold and of its right half divides the cofactor of
its left half. -/
theorem fold_cofactor_dvd_left (X Y : Mat) (x R g s sX sY d : ℤ) (hR : R ≠ 0)
    (hX : X.q = sX * R) (hY : Y.q = sY * R) (hF : (junctionMat X x (-1) Y).q = s * (g * R ^ 2))
    (hdY : det Y = 1 ∨ det Y = -1) (hds : d ∣ s) (hdY' : d ∣ sY) : d ∣ sX := by
  have h := fold_b_gen X Y x R g s sX sY hR hX hY hF
  have h1 : d ∣ det Y * sX := by
    have e : det Y * sX = g * s * R * Y.a - (junctionMat X x (-1) Y).b * sY := by
      linear_combination h
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hds g) R) Y.a)
      (dvd_mul_of_dvd_right hdY' _)
  rcases hdY with h2 | h2 <;> rw [h2] at h1
  · simpa using h1
  · simpa using h1

/-- (G) A common divisor of the cofactors of the two halves, prime to `g R`, divides the cofactor
of the fold. -/
theorem fold_cofactor_dvd_parent (X Y : Mat) (x R g s sX sY d : ℤ) (hR : R ≠ 0)
    (hX : X.q = sX * R) (hY : Y.q = sY * R) (hF : (junctionMat X x (-1) Y).q = s * (g * R ^ 2))
    (hcop : IsCoprime d (g * R)) (hdX : d ∣ sX) (hdY : d ∣ sY) : d ∣ s := by
  have hq := junctionMat_q X Y x (-1)
  rw [hF, hX, hY] at hq
  have key : R * (s * (g * R)) = R * (x * sX * sY * R + X.b * sY - sX * Y.b) := by
    linear_combination hq
  have key2 : s * (g * R) = x * sX * sY * R + X.b * sY - sX * Y.b := mul_left_cancel₀ hR key
  have h1 : d ∣ s * (g * R) := by
    rw [key2]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right hdX x) sY) R) (dvd_mul_of_dvd_right hdY _)) (dvd_mul_of_dvd_left hdX _)
  exact hcop.dvd_of_dvd_mul_right h1

/-- (P) The residue identity of a left half: from the left-end laws of the parent
(`a_F s_X = g s_U R a_X + ε_X s_Y`) and of the left half itself
(`a_X s_X' = g' s_X R' a_X' + ε_X' s_Y'`), `s_X` divides `g s_U R ε_X' s_Y' + ε_X s_Y s_X'`. -/
theorem fold_left_residue (aF aX aX' sU sX sY sX' sY' εX εX' g R g' R' : ℤ)
    (hU : aF * sX = g * sU * R * aX + εX * sY)
    (hX : aX * sX' = g' * sX * R' * aX' + εX' * sY') :
    sX ∣ g * sU * R * εX' * sY' + εX * sY * sX' :=
  ⟨aF * sX' - g * sU * R * g' * R' * aX', by linear_combination (-(g * sU * R)) * hX - sX' * hU⟩

/-- (P) A divisor of `A 7 ^ k + B` and of `A 7 ^ (k + 2) + B` divides `48 A 7 ^ k`. -/
theorem dvd_period_two (s A B : ℤ) (k : ℕ) (h1 : s ∣ A * 7 ^ k + B)
    (h2 : s ∣ A * 7 ^ (k + 2) + B) : s ∣ 48 * A * 7 ^ k := by
  have h := dvd_sub h2 h1
  have e : A * 7 ^ (k + 2) + B - (A * 7 ^ k + B) = 48 * A * 7 ^ k := by ring
  rwa [e] at h

/-- (P) The period law of a left half of a binary carried system: if the productions hold from the
level `N₀` on, then for every name `U`, digits `β, π` and a cofactor `s (X β U)` prime to seven,
`s (X β U) ∣ 48 s_U ε (X π (X β U)) s (Y π (X β U))`. -/
theorem cofactor_period_law {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (U : ι) (β π : ℕ) (hβ : β < 2) (hπ : π < 2) (h7 : IsCoprime (s (X β U)) 7) :
    s (X β U) ∣ 48 * s U * ε (X π (X β U)) * s (Y π (X β U)) := by
  have res : ∀ j, N₀ ≤ j → s (X β U) ∣
      (7 ^ β * s U * ε (X π (X β U)) * s (Y π (X β U))) * 7 ^ (2 * j + π) +
        ε (X β U) * s (Y β U) * s (X π (X β U)) := by
    intro j hj
    have hk : N₀ ≤ 2 * j + π := by omega
    have hF := hq (2 * (2 * j + π) + β) (by omega) U
    rw [hW _ hk β hβ U, pow_seven_bits] at hF
    have hU := fold_a_gen _ _ (x β U) (7 ^ (2 * j + π)) (7 ^ β) (s U) (s (X β U)) (s (Y β U))
      (pow_ne_zero _ (by norm_num)) (hq _ hk _) (hq _ hk _) (by rw [hF])
    have hXq := hq (2 * j + π) hk (X β U)
    rw [hW j hj π hπ (X β U), pow_seven_bits] at hXq
    have hXX := fold_a_gen _ _ (x π (X β U)) (7 ^ j) (7 ^ π) (s (X β U)) (s (X π (X β U)))
      (s (Y π (X β U))) (pow_ne_zero _ (by norm_num)) (hq _ hj _) (hq _ hj _) (by rw [hXq])
    rw [← hW j hj π hπ (X β U), hdet _ hj] at hXX
    rw [hdet _ hk] at hU
    have r := fold_left_residue _ _ _ (s U) (s (X β U)) (s (Y β U)) (s (X π (X β U)))
      (s (Y π (X β U))) (ε (X β U)) (ε (X π (X β U))) (7 ^ β) (7 ^ (2 * j + π)) (7 ^ π) (7 ^ j)
      hU hXX
    have e : 7 ^ β * s U * 7 ^ (2 * j + π) * ε (X π (X β U)) * s (Y π (X β U)) +
        ε (X β U) * s (Y β U) * s (X π (X β U)) =
        (7 ^ β * s U * ε (X π (X β U)) * s (Y π (X β U))) * 7 ^ (2 * j + π) +
        ε (X β U) * s (Y β U) * s (X π (X β U)) := by ring
    rwa [e] at r
  have h1 := res N₀ le_rfl
  have h2 := res (N₀ + 1) (by omega)
  rw [show 2 * (N₀ + 1) + π = (2 * N₀ + π) + 2 by ring] at h2
  have h3 := dvd_period_two _ _ _ _ h1 h2
  have e : 48 * (7 ^ β * s U * ε (X π (X β U)) * s (Y π (X β U))) * 7 ^ (2 * N₀ + π) =
      (48 * s U * ε (X π (X β U)) * s (Y π (X β U))) * 7 ^ (β + (2 * N₀ + π)) := by
    rw [pow_add]
    ring
  rw [e] at h3
  exact (h7.pow_right).dvd_of_dvd_mul_right h3

/-- (P) The residue identity of a right half: from the right-end law of the parent
(`b_F s_Y = g s_U R a_Y - ε_Y s_X`) and the left-end law of the right half itself
(`a_Y s_Y1 = g' s_Y R' a_Y1 + ε_Y1 s_Y2`), `s_Y` divides `g s_U R ε_Y1 s_Y2 - ε_Y s_X s_Y1`. -/
theorem fold_right_residue (bF aY aY1 sU sX sY sY1 sY2 εY εY1 g R g' R' : ℤ)
    (hU : bF * sY = g * sU * R * aY - εY * sX)
    (hY : aY * sY1 = g' * sY * R' * aY1 + εY1 * sY2) :
    sY ∣ g * sU * R * εY1 * sY2 - εY * sX * sY1 :=
  ⟨bF * sY1 - g * sU * R * g' * R' * aY1, by linear_combination (-(g * sU * R)) * hY - sY1 * hU⟩

/-- (P) The period law of a right half of a binary carried system: for every name `U`, digits
`β, π` and a cofactor `s (Y β U)` prime to seven,
`s (Y β U) ∣ 48 s_U ε (X π (Y β U)) s (Y π (Y β U))`. -/
theorem cofactor_period_law_right {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U)
    (U : ι) (β π : ℕ) (hβ : β < 2) (hπ : π < 2) (h7 : IsCoprime (s (Y β U)) 7) :
    s (Y β U) ∣ 48 * s U * ε (X π (Y β U)) * s (Y π (Y β U)) := by
  have res : ∀ j, N₀ ≤ j → s (Y β U) ∣
      (7 ^ β * s U * ε (X π (Y β U)) * s (Y π (Y β U))) * 7 ^ (2 * j + π) +
        (-(ε (Y β U) * s (X β U) * s (X π (Y β U)))) := by
    intro j hj
    have hk : N₀ ≤ 2 * j + π := by omega
    have hF := hq (2 * (2 * j + π) + β) (by omega) U
    rw [hW _ hk β hβ U, pow_seven_bits] at hF
    have hU := fold_b_gen _ _ (x β U) (7 ^ (2 * j + π)) (7 ^ β) (s U) (s (X β U)) (s (Y β U))
      (pow_ne_zero _ (by norm_num)) (hq _ hk _) (hq _ hk _) (by rw [hF])
    have hYq := hq (2 * j + π) hk (Y β U)
    rw [hW j hj π hπ (Y β U), pow_seven_bits] at hYq
    have hYY := fold_a_gen _ _ (x π (Y β U)) (7 ^ j) (7 ^ π) (s (Y β U)) (s (X π (Y β U)))
      (s (Y π (Y β U))) (pow_ne_zero _ (by norm_num)) (hq _ hj _) (hq _ hj _) (by rw [hYq])
    rw [← hW j hj π hπ (Y β U), hdet _ hj] at hYY
    rw [hdet _ hk] at hU
    have r := fold_right_residue _ _ _ (s U) (s (X β U)) (s (Y β U)) (s (X π (Y β U)))
      (s (Y π (Y β U))) (ε (Y β U)) (ε (X π (Y β U))) (7 ^ β) (7 ^ (2 * j + π)) (7 ^ π) (7 ^ j)
      hU hYY
    have e : 7 ^ β * s U * 7 ^ (2 * j + π) * ε (X π (Y β U)) * s (Y π (Y β U)) -
        ε (Y β U) * s (X β U) * s (X π (Y β U)) =
        (7 ^ β * s U * ε (X π (Y β U)) * s (Y π (Y β U))) * 7 ^ (2 * j + π) +
        (-(ε (Y β U) * s (X β U) * s (X π (Y β U)))) := by ring
    rwa [e] at r
  have h1 := res N₀ le_rfl
  have h2 := res (N₀ + 1) (by omega)
  rw [show 2 * (N₀ + 1) + π = (2 * N₀ + π) + 2 by ring] at h2
  have h3 := dvd_period_two _ _ _ _ h1 h2
  have e : 48 * (7 ^ β * s U * ε (X π (Y β U)) * s (Y π (Y β U))) * 7 ^ (2 * N₀ + π) =
      (48 * s U * ε (X π (Y β U)) * s (Y π (Y β U))) * 7 ^ (β + (2 * N₀ + π)) := by
    rw [pow_add]
    ring
  rw [e] at h3
  exact (h7.pow_right).dvd_of_dvd_mul_right h3

/-- (L) The cofactor law of a link `m (s_B a_A - s_A a_B) = n s_A s_B R` with numerators prime to
the cofactors: `s_A ∣ m s_B` and `s_B ∣ m s_A`. -/
theorem link_cofactor_law (sA sB aA aB n m R : ℤ) (h : m * (sB * aA - sA * aB) = n * sA * sB * R)
    (hA : IsCoprime aA sA) (hB : IsCoprime aB sB) : sA ∣ m * sB ∧ sB ∣ m * sA := by
  constructor
  · have h1 : sA ∣ m * sB * aA := ⟨m * aB + n * sB * R, by linear_combination h⟩
    exact hA.symm.dvd_of_dvd_mul_right h1
  · have h1 : sB ∣ m * sA * aB := ⟨m * aA - n * sA * R, by linear_combination -h⟩
    exact hB.symm.dvd_of_dvd_mul_right h1

/-- (L) The denominator of a link divides the product of the cofactors when it is prime to
`n R`. -/
theorem link_den_dvd (sA sB aA aB n m R : ℤ) (h : m * (sB * aA - sA * aB) = n * sA * sB * R)
    (hm : IsCoprime m (n * R)) : m ∣ sA * sB := by
  have h1 : m ∣ sA * sB * (n * R) := ⟨sB * aA - sA * aB, by linear_combination -h⟩
  exact hm.dvd_of_dvd_mul_right h1

/-- The height of a lettered fold: halves with the ends `q ≤ 6 b` (left) and `7 b ≤ 6 q`
(right) and a connector `x ≥ 1` give `13 s_X s_Y ≤ 42 g s`. -/
theorem fold_height_lower (X Y : Mat) (x R g s sX sY : ℤ) (hR : 0 < R) (hsX : 0 < sX)
    (hsY : 0 < sY) (hX : X.q = sX * R) (hY : Y.q = sY * R)
    (hF : (junctionMat X x (-1) Y).q = s * (g * R ^ 2)) (hx : 1 ≤ x)
    (hbX : X.q ≤ 6 * X.b) (hbY : 7 * Y.b ≤ 6 * Y.q) :
    13 * sX * sY ≤ 42 * g * s := by
  have hq := junctionMat_q X Y x (-1)
  rw [hF, hX, hY] at hq
  rw [hX] at hbX
  rw [hY] at hbY
  have key : s * (g * R) = x * sX * sY * R + X.b * sY - sX * Y.b :=
    mul_left_cancel₀ hR.ne' (by linear_combination hq)
  have e : 42 * g * s * R - 13 * sX * sY * R = 42 * ((x - 1) * (sX * sY * R)) +
      7 * sY * (6 * X.b - sX * R) + 6 * sX * (6 * (sY * R) - 7 * Y.b) := by
    linear_combination 42 * key
  have t1 : 0 ≤ (x - 1) * (sX * sY * R) :=
    mul_nonneg (sub_nonneg.2 hx) (mul_pos (mul_pos hsX hsY) hR).le
  have t2 : 0 ≤ 7 * sY * (6 * X.b - sX * R) := mul_nonneg (by positivity) (by linarith)
  have t3 : 0 ≤ 6 * sX * (6 * (sY * R) - 7 * Y.b) := mul_nonneg (by positivity) (by linarith)
  have h : 13 * sX * sY * R ≤ 42 * g * s * R := by linarith
  exact le_of_mul_le_mul_right h hR

/-- The height bound of a link: let `Z = F(X_Z, x, Y_Z)` be a lettered fold of the level `R`
with the denominator `s_Z g R ^ 2`, and let `(A, Z)` carry the same `κ` on this digit
(`s_Z s_XZ s_YA = s_A s_XA s_YZ`). Then `13 s_XZ ^ 2 s_YA ≤ 42 g s_A s_XA`. -/
theorem link_height_bound (XZ YZ : Mat) (x R g sZ sXZ sYZ sA sXA sYA : ℤ) (hR : 0 < R)
    (hsZ : 0 < sZ) (hsXZ : 0 < sXZ) (hsYZ : 0 < sYZ) (hsA : 0 < sA) (hsXA : 0 < sXA)
    (hX : XZ.q = sXZ * R) (hY : YZ.q = sYZ * R)
    (hF : (junctionMat XZ x (-1) YZ).q = sZ * (g * R ^ 2)) (hx : 1 ≤ x)
    (hbX : XZ.q ≤ 6 * XZ.b) (hbY : 7 * YZ.b ≤ 6 * YZ.q)
    (hk : sZ * sXZ * sYA = sA * sXA * sYZ) :
    13 * sXZ ^ 2 * sYA ≤ 42 * g * sA * sXA := by
  have h := fold_height_lower XZ YZ x R g sZ sXZ sYZ hR hsXZ hsYZ hX hY hF hx hbX hbY
  have e : sZ * (42 * g * sA * sXA - 13 * sXZ ^ 2 * sYA) =
      sA * sXA * (42 * g * sZ - 13 * sXZ * sYZ) := by
    linear_combination (-13 * sXZ) * hk
  have hD : 0 ≤ sZ * (42 * g * sA * sXA - 13 * sXZ ^ 2 * sYA) := by
    rw [e]
    exact mul_nonneg (mul_pos hsA hsXA).le (by linarith)
  have h2 : 0 ≤ 42 * g * sA * sXA - 13 * sXZ ^ 2 * sYA := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg hsZ (not_le.mp hneg)
    linarith
  linarith

/-- A link whose side `A` has a pure even production (`s_A = s_XA = s_YA = 1`, `g = 1`) has a
pure left half on the other side: `s_XZ ≤ 1`. -/
theorem pure_link_height (XZ YZ : Mat) (x R sZ sXZ sYZ : ℤ) (hR : 0 < R) (hsZ : 0 < sZ)
    (hsXZ : 0 < sXZ) (hsYZ : 0 < sYZ) (hX : XZ.q = sXZ * R) (hY : YZ.q = sYZ * R)
    (hF : (junctionMat XZ x (-1) YZ).q = sZ * (1 * R ^ 2)) (hx : 1 ≤ x)
    (hbX : XZ.q ≤ 6 * XZ.b) (hbY : 7 * YZ.b ≤ 6 * YZ.q)
    (hk : sZ * sXZ * 1 = 1 * 1 * sYZ) : sXZ ≤ 1 := by
  have h := link_height_bound XZ YZ x R 1 sZ sXZ sYZ 1 1 1 hR hsZ hsXZ hsYZ one_pos one_pos hX hY
    hF hx hbX hbY hk
  nlinarith

/-- The words of the classical one-name system with the connectors one (even levels) and seven
(odd levels): `W7 1 = M([3, 2])`, `W7 (2 n + β) = F(W7 n, 1 + 6 β, W7 n)`. -/
def W7 : ℕ → Mat
  | 0 => ⟨1, 0, 0, 1⟩
  | 1 => mat [3, 2]
  | n + 2 => junctionMat (W7 ((n + 2) / 2)) (1 + 6 * (((n + 2) % 2 : ℕ) : ℤ)) (-1)
      (W7 ((n + 2) / 2))
decreasing_by all_goals omega

theorem W7_step (n : ℕ) (hn : 1 ≤ n) (β : ℕ) (hβ : β < 2) :
    W7 (2 * n + β) = junctionMat (W7 n) (1 + 6 * (β : ℤ)) (-1) (W7 n) := by
  rw [show 2 * n + β = (2 * n + β - 2) + 2 by omega, W7]
  have h1 : (2 * n + β - 2 + 2) / 2 = n := by omega
  have h2 : (2 * n + β - 2 + 2) % 2 = β := by omega
  rw [h1, h2]

/-- Calibration object: the hypotheses of `carried_levels_bits` hold with
determinant one (one name, `s = ε = 1`, connectors `1 + 6 β`, `Λ = {(*, *, 0, 1)}`), so every
level has `q = 7 ^ n` and `det = 1`. Its odd connector seven is a middle letter six: a law that
excludes a lettered system (letters at most five) must use the connector bound. -/
theorem carried_levels_bits_seven : ∀ n, 1 ≤ n → (W7 n).q = 7 ^ n ∧ det (W7 n) = 1 := by
  have hw1 : W7 1 = mat [3, 2] := by rw [W7]
  have hw2 : W7 2 = junctionMat (W7 1) 1 (-1) (W7 1) := by
    simpa using W7_step 1 le_rfl 0 (by norm_num)
  have hw3 : W7 3 = junctionMat (W7 1) 7 (-1) (W7 1) := by
    have := W7_step 1 le_rfl 1 (by norm_num)
    norm_num at this
    exact this
  have h := carried_levels_bits (ι := Unit) (fun _ => 1) (fun _ => 1)
    (fun β _ => 1 + 6 * (β : ℤ)) (fun _ => id) (fun _ => id) {((), (), 0, 1)}
    (fun n _ => W7 n) (fun n hn β hβ _ => W7_step n hn β hβ) (fun _ => one_pos)
    (fun _ _ _ => by norm_num) (fun _ _ _ _ _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hq, hd, -⟩ := h n hn
    exact ⟨by simpa using hq (), by simpa using hd ()⟩
  · intro β hβ γ _ U
    interval_cases β <;> simp
  · intro γ _ A B n m _
    ring
  · intro γ _ A B n m hl
    simpa using hl
  · intro U
    rw [hw1]
    simp [mat]
  · intro U
    rw [hw2, hw1]
    norm_num [junctionMat, junction, mul, tr, mat]
  · intro U
    rw [hw3, hw1]
    norm_num [junctionMat, junction, mul, tr, mat]
  · intro U
    rw [hw1]
    simp [mat, det]
  · intro A B n m hl
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hl
    obtain ⟨-, -, rfl, rfl⟩ := hl
    ring

/-- The upper height of a lettered fold: halves with the ends `7 b ≤ 6 q` (left) and
`q ≤ 6 b` (right) give `42 g s ≤ (42 x + 29) s_X s_Y`. -/
theorem fold_height_upper (X Y : Mat) (x R g s sX sY : ℤ) (hR : 0 < R) (hsX : 0 < sX)
    (hsY : 0 < sY) (hX : X.q = sX * R) (hY : Y.q = sY * R)
    (hF : (junctionMat X x (-1) Y).q = s * (g * R ^ 2))
    (hbX : 7 * X.b ≤ 6 * X.q) (hbY : Y.q ≤ 6 * Y.b) :
    42 * g * s ≤ (42 * x + 29) * sX * sY := by
  have hq := junctionMat_q X Y x (-1)
  rw [hF, hX, hY] at hq
  rw [hX] at hbX
  rw [hY] at hbY
  have key : s * (g * R) = x * sX * sY * R + X.b * sY - sX * Y.b :=
    mul_left_cancel₀ hR.ne' (by linear_combination hq)
  have e : (42 * x + 29) * sX * sY * R - 42 * g * s * R =
      6 * sY * (6 * (sX * R) - 7 * X.b) + 7 * sX * (6 * Y.b - sY * R) := by
    linear_combination (-42) * key
  have t1 : 0 ≤ 6 * sY * (6 * (sX * R) - 7 * X.b) := mul_nonneg (by positivity) (by linarith)
  have t2 : 0 ≤ 7 * sX * (6 * Y.b - sY * R) := mul_nonneg (by positivity) (by linarith)
  have h : 42 * g * s * R ≤ (42 * x + 29) * sX * sY * R := by linarith
  exact le_of_mul_le_mul_right h hR

/-- (Obstruction for the pure prefix) No lettered binary carried system has a pure name whose odd
production keeps the name itself as its left half (`X 1 * = *`, the pure prefix of the twisted
witnesses as a closed system). The link `(*, Y 0 (Y 1 *))` demanded by the odd production carries
the `κ` of the doubling, so the even production of `Y 0 (Y 1 *)` has a pure left half
(`pure_link_height`); the X-parent link then has two pure sides and forces `s (Y 1 *) = 1`, and
the odd production of `*` would need the height seven (`fold_height_upper` with `x ≤ 5`). -/
theorem pure_prefix_exclusion {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (Λ : Set (ι × ι × ℤ × ℤ)) (W : ℕ → ι → Mat) (star : ι)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = 1 ∨ ε U = -1) (h7 : ∀ U, IsCoprime (s U) 7)
    (hx : ∀ β U, 1 ≤ x β U ∧ x β U ≤ 5)
    (hends : ∀ n, N₀ ≤ n → ∀ U,
      (W n U).q ≤ 6 * (W n U).b ∧ 7 * (W n U).b ≤ 6 * (W n U).q)
    (hprod : ∀ β, β < 2 → ∀ γ, γ < 2 → ∀ U,
      (Y γ (X β U), Y γ (Y β U), 7 ^ β * s U - x β U * s (X β U) * s (Y β U),
        s (X β U) * s (Y β U)) ∈ Λ)
    (hkap : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X γ B) * ε (X γ A) * s (Y γ A) - s A * s (X γ A) * ε (X γ B) * s (Y γ B)) = 0)
    (hclosed : ∀ γ, γ < 2 → ∀ A B n m, (A, B, n, m) ∈ Λ → (X γ A, X γ B, n, m) ∈ Λ)
    (hlink : ∀ n, N₀ ≤ n → ∀ A B c₁ c₂, (A, B, c₂, c₁) ∈ Λ →
      c₁ * (s B * (W n A).a - s A * (W n B).a) = c₂ * s A * s B * 7 ^ n)
    (h1 : s star = 1) (hε1 : ε star = 1) (hX0 : X 0 star = star) (hY0 : Y 0 star = star)
    (hX1 : X 1 star = star) : False := by
  set Q := Y 1 star with hQ
  set B := Y 0 Q with hB
  have hl : (star, B, 7 - x 1 star * s Q, s Q) ∈ Λ := by
    have := hprod 1 (by norm_num) 0 (by norm_num) star
    rw [hX1, hY0, h1] at this
    simpa only [one_mul, mul_one, pow_one] using this
  -- the kappa of the doubling on the link (star, B)
  have hk := hkap 0 (by norm_num) _ _ _ _ hl
  rw [hX0, hY0, h1, hε1] at hk
  have hk2 : s B * s (X 0 B) = ε (X 0 B) * s (Y 0 B) := by
    have hQ0 : s Q ≠ 0 := (hs Q).ne'
    have := mul_eq_zero.1 hk
    rcases this with h0 | h0
    · exact absurd h0 hQ0
    · linear_combination h0
  have hεB : ε (X 0 B) = 1 := by
    rcases hε (X 0 B) with h0 | h0
    · exact h0
    · exfalso
      rw [h0] at hk2
      have := mul_pos (hs B) (hs (X 0 B))
      linarith [hs (Y 0 B)]
  rw [hεB] at hk2
  -- the even production of B has a pure left half
  have hBq := hq (2 * N₀ + 0) (by omega) B
  rw [hW N₀ le_rfl 0 (by norm_num) B, pow_seven_bits, pow_zero] at hBq
  have hXB : s (X 0 B) ≤ 1 :=
    pure_link_height _ _ (x 0 B) (7 ^ N₀) (s B) (s (X 0 B)) (s (Y 0 B)) (by positivity) (hs _)
      (hs _) (hs _) (hq _ le_rfl _) (hq _ le_rfl _) hBq (hx 0 B).1 (hends N₀ le_rfl _).1
      (hends N₀ le_rfl _).2 (by linear_combination hk2)
  have hXB1 : s (X 0 B) = 1 := le_antisymm hXB (hs _)
  -- the X-parent link has two pure sides
  have hl' := hclosed 0 (by norm_num) _ _ _ _ hl
  rw [hX0] at hl'
  have hL := hlink N₀ le_rfl _ _ _ _ hl'
  have hcop : IsCoprime (s Q) ((7 - x 1 star * s Q) * 7 ^ N₀) := by
    have e : (7 : ℤ) - x 1 star * s Q = 7 + s Q * (-x 1 star) := by ring
    rw [e]
    exact ((h7 Q).add_mul_left_right _).mul_right ((h7 Q).pow_right)
  have hdvd := link_den_dvd _ _ _ _ _ _ _ hL hcop
  rw [h1, hXB1, mul_one] at hdvd
  have hQ1 : s Q = 1 := le_antisymm (Int.le_of_dvd one_pos hdvd) (hs Q)
  -- the odd production of star would need the height seven
  have hSq := hq (2 * N₀ + 1) (by omega) star
  rw [hW N₀ le_rfl 1 (by norm_num) star, pow_seven_bits, pow_one, h1, hX1] at hSq
  have hS0 : (W N₀ star).q = 1 * 7 ^ N₀ := by rw [hq _ le_rfl, h1]
  have hup := fold_height_upper _ _ (x 1 star) (7 ^ N₀) 7 1 1 (s Q) (by positivity) one_pos
    (hs Q) hS0 (hq _ le_rfl Q) (by rw [hSq]) (hends N₀ le_rfl star).2 (hends N₀ le_rfl Q).1
  rw [hQ1] at hup
  linarith [(hx 1 star).2]

end ZarembaSeven
