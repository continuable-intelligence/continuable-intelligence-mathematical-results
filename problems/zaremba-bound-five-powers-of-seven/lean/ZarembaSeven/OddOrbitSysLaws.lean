import ZarembaSeven.OddOrbitTower
import ZarembaSeven.Junction

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Necessary laws of a finite orbit system.

A finite tower system has names with cofactors `s`,
determinants `ε`, connectors `x` from two to five, productions `X`, `Y` and a set of links
`Λ` closed under `X`, with base words of the level `R 0 = 7 ^ c₀` that satisfy the hypotheses
of `carried_levels`. Two laws hold in every such system; both are read from the denominators of
the level one and from the links of the level zero.

* `oddOrb_sys_link_iter`: a link stays a link along every iterate of `X` (`hclosed`).
* `oddOrb_sys_link_sep` (S): if the `X`-iterates of the two ends of a link meet, the link
  difference `n` is zero (`h0link` at the common name).
* `oddOrb_sys_star_n_ne`, `oddOrb_sys_star_sep`: at a name of cofactor one the production link
  has `n = 7 - x s_X s_Y ≠ 0` (seven is prime, `2 ≤ x ≤ 5`), so the `X`-orbits of
  `Y (X star)` and `Y (Y star)` never meet.
* `oddOrb_sys_window` (W): the denominator of the level one of a production of two words with
  letters at most five gives `7 |7 s_U - x s_X s_Y| ≤ 6 s_X s_Y` (`seven_b_le`, `b_le_q`).
* `oddOrb_sys_children`: hence `s_U < s_X s_Y` and `8 s_X s_Y ≤ 49 s_U`.
* `oddOrb_sys_window_at`, `oddOrb_sys_star_children`: the window at every name of a system with
  the hypotheses of `oddOrb_tower_of_sys` and `1 ≤ c₀`; at a name of cofactor one
  `2 ≤ s_X s_Y ≤ 6`.

Use: an invariant that refutes such systems runs on the cofactor sets closed under (W) and on
the names separated by (S), and a construction of such a system chooses its cofactors and names
inside (W) and (S).

Decide sites: none (no `decide`, `native_decide`, `interval_cases` or `fin_cases`). -/

/-- A link of a set closed under `X` stays a link along every iterate of `X`. -/
theorem oddOrb_sys_link_iter {ι : Type*} (X : ι → ι) (Λ : Set (ι × ι × ℤ × ℤ))
    (hclosed : ∀ A B n m, (A, B, n, m) ∈ Λ → (X A, X B, n, m) ∈ Λ)
    {A B : ι} {n m : ℤ} (h : (A, B, n, m) ∈ Λ) :
    ∀ k : ℕ, (X^[k] A, X^[k] B, n, m) ∈ Λ := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hclosed _ _ _ _ ih

/-- (S) If the `X`-iterates of the two ends of a link meet, the link difference is zero. -/
theorem oddOrb_sys_link_sep {ι : Type*} (s : ι → ℤ) (X : ι → ι) (Λ : Set (ι × ι × ℤ × ℤ))
    (R₀ : ℤ) (W₀ : ι → Mat) (hR₀ : 0 < R₀) (hs : ∀ U, 0 < s U)
    (hclosed : ∀ A B n m, (A, B, n, m) ∈ Λ → (X A, X B, n, m) ∈ Λ)
    (h0link : ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * (W₀ A).a - s A * (W₀ B).a) = n * s A * s B * R₀)
    {A B : ι} {n m : ℤ} (h : (A, B, n, m) ∈ Λ) (k : ℕ) (hk : X^[k] A = X^[k] B) : n = 0 := by
  have hl := h0link _ _ _ _ (oddOrb_sys_link_iter X Λ hclosed h k)
  rw [hk] at hl
  have hV := hs (X^[k] B)
  have hpos : 0 < s (X^[k] B) * s (X^[k] B) * R₀ := by positivity
  have h0 : n * (s (X^[k] B) * s (X^[k] B) * R₀) = 0 := by linear_combination -hl
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact h1
  · exact absurd h1 hpos.ne'

/-- Seven is prime: a connector from two to five times an integer is never seven. -/
theorem oddOrb_sys_star_n_ne (x p : ℤ) (hx2 : 2 ≤ x) (hx5 : x ≤ 5) : 7 * 1 - x * p ≠ 0 := by
  intro h
  have hd : x ∣ (7 : ℤ) := ⟨p, by linarith⟩
  have h7 : x.natAbs ∣ 7 := by
    have h' := Int.natAbs_dvd_natAbs.mpr hd
    simpa using h'
  have hp : Nat.Prime 7 := by norm_num
  have hx : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg (by omega)
  rcases hp.eq_one_or_self_of_dvd _ h7 with h1 | h1
  · rw [h1] at hx
    push_cast at hx
    omega
  · rw [h1] at hx
    push_cast at hx
    omega

/-- (S) at a name of cofactor one: the `X`-orbits of `Y (X star)` and `Y (Y star)` never
meet. -/
theorem oddOrb_sys_star_sep {ι : Type*} (s x : ι → ℤ) (X Y : ι → ι)
    (Λ : Set (ι × ι × ℤ × ℤ)) (R₀ : ℤ) (W₀ : ι → Mat) (hR₀ : 0 < R₀) (hs : ∀ U, 0 < s U)
    (hprod : ∀ U, (Y (X U), Y (Y U), 7 * s U - x U * s (X U) * s (Y U), s (X U) * s (Y U)) ∈ Λ)
    (hclosed : ∀ A B n m, (A, B, n, m) ∈ Λ → (X A, X B, n, m) ∈ Λ)
    (h0link : ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * (W₀ A).a - s A * (W₀ B).a) = n * s A * s B * R₀)
    (hx : ∀ U, 2 ≤ x U ∧ x U ≤ 5) (star : ι) (hstar : s star = 1) (k : ℕ) :
    X^[k] (Y (X star)) ≠ X^[k] (Y (Y star)) := by
  intro hk
  have h0 := oddOrb_sys_link_sep s X Λ R₀ W₀ hR₀ hs hclosed h0link (hprod star) k hk
  rw [hstar] at h0
  exact oddOrb_sys_star_n_ne (x star) (s (X star) * s (Y star)) (hx star).1 (hx star).2
    (by linear_combination h0)

/-- (W) The window of a production: two words with letters at most five whose denominators are
`s_X R` and `s_Y R` (at least six) and whose fold with the connector `x` has the denominator
`s_U 7 R ^ 2` satisfy `7 |7 s_U - x s_X s_Y| ≤ 6 s_X s_Y`. -/
theorem oddOrb_sys_window (sU sX sY x R : ℤ) (wX wY : List ℕ) (hR : 0 < R) (hsX : 0 < sX)
    (hsY : 0 < sY) (lX : Letters wX) (lY : Letters wY) (hqX : (mat wX).q = sX * R)
    (hqY : (mat wY).q = sY * R) (h6X : 6 ≤ sX * R) (h6Y : 6 ≤ sY * R)
    (h1 : (junctionMat (mat wX) x (-1) (mat wY)).q = sU * (7 * R ^ 2)) :
    7 * (7 * sU - x * sX * sY) ≤ 6 * sX * sY ∧
      -(6 * sX * sY) ≤ 7 * (7 * sU - x * sX * sY) := by
  have hbX := seven_b_le wX lX (by rw [hqX]; exact h6X)
  have hbY := seven_b_le wY lY (by rw [hqY]; exact h6Y)
  have pX := (b_le_q wX (fun z hz => (lX z hz).1)).1
  have pY := (b_le_q wY (fun z hz => (lY z hz).1)).1
  rw [hqX] at hbX
  rw [hqY] at hbY
  rw [junctionMat_q, hqX, hqY] at h1
  have key : R * (x * sX * sY * R + (mat wX).b * sY - sX * (mat wY).b - 7 * sU * R) = 0 := by
    linear_combination h1
  have hlin : x * sX * sY * R + (mat wX).b * sY - sX * (mat wY).b = 7 * sU * R := by
    rcases mul_eq_zero.1 key with h | h
    · exact absurd h hR.ne'
    · linear_combination h
  have u1 : 7 * (mat wX).b * sY ≤ 6 * (sX * R) * sY := mul_le_mul_of_nonneg_right hbX hsY.le
  have u2 : 0 ≤ sX * (mat wY).b := mul_nonneg hsX.le pY
  have u3 : 7 * (mat wY).b * sX ≤ 6 * (sY * R) * sX := mul_le_mul_of_nonneg_right hbY hsX.le
  have u4 : 0 ≤ (mat wX).b * sY := mul_nonneg pX hsY.le
  have e7 : 7 * (7 * sU - x * sX * sY) * R = 7 * ((mat wX).b * sY) - 7 * (sX * (mat wY).b) := by
    linear_combination -7 * hlin
  constructor
  · have hle : 7 * (7 * sU - x * sX * sY) * R ≤ 6 * sX * sY * R := by
      rw [e7]
      linarith
    exact le_of_mul_le_mul_right hle hR
  · have hle : -(6 * sX * sY) * R ≤ 7 * (7 * sU - x * sX * sY) * R := by
      rw [e7]
      linarith
    exact le_of_mul_le_mul_right hle hR

/-- The window bounds the product of the cofactors of the two halves: `s_U < s_X s_Y` and
`8 s_X s_Y ≤ 49 s_U`. -/
theorem oddOrb_sys_children (sU sX sY x : ℤ) (hx2 : 2 ≤ x) (hx5 : x ≤ 5) (hsU : 0 < sU)
    (hsX : 0 < sX) (hsY : 0 < sY)
    (hw : 7 * (7 * sU - x * sX * sY) ≤ 6 * sX * sY ∧
      -(6 * sX * sY) ≤ 7 * (7 * sU - x * sX * sY)) :
    sU < sX * sY ∧ 8 * (sX * sY) ≤ 49 * sU := by
  have hp : 0 < sX * sY := mul_pos hsX hsY
  have h5 : 0 ≤ (5 - x) * (sX * sY) := mul_nonneg (by omega) hp.le
  have h2 : 0 ≤ (x - 2) * (sX * sY) := mul_nonneg (by omega) hp.le
  obtain ⟨hw1, hw2⟩ := hw
  constructor
  · nlinarith
  · nlinarith

/-- (W) at every name of a system with the hypotheses of `oddOrb_tower_of_sys` and `1 ≤ c₀`. -/
theorem oddOrb_sys_window_at {ι : Type*} (c₀ : ℕ) (hc₀ : 1 ≤ c₀) (s x : ι → ℤ) (X Y : ι → ι)
    (R : ℕ → ℤ) (W : ℕ → ι → Mat) (hR0 : R 0 = 7 ^ c₀) (hRs : ∀ t, R (t + 1) = 7 * R t ^ 2)
    (hW : ∀ t U, W (t + 1) U = junctionMat (W t (X U)) (x U) (-1) (W t (Y U)))
    (hs : ∀ U, 0 < s U) (h0q : ∀ U, (W 0 U).q = s U * R 0)
    (h1q : ∀ U, (W 1 U).q = s U * R 1) (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W 0 U)
    (U : ι) :
    7 * (7 * s U - x U * s (X U) * s (Y U)) ≤ 6 * s (X U) * s (Y U) ∧
      -(6 * s (X U) * s (Y U)) ≤ 7 * (7 * s U - x U * s (X U) * s (Y U)) := by
  obtain ⟨d, rfl⟩ : ∃ d, c₀ = d + 1 := ⟨c₀ - 1, by omega⟩
  have hd : 0 < (7 : ℤ) ^ d := pow_pos (by norm_num) d
  have hR7 : 7 ≤ R 0 := by rw [hR0, pow_succ]; linarith
  obtain ⟨wX, ⟨-, -, -, lX⟩, eX⟩ := h0 (X U)
  obtain ⟨wY, ⟨-, -, -, lY⟩, eY⟩ := h0 (Y U)
  have hsX := hs (X U)
  have hsY := hs (Y U)
  have h6X : 6 ≤ s (X U) * R 0 := by nlinarith
  have h6Y : 6 ≤ s (Y U) * R 0 := by nlinarith
  have hqX : (mat wX).q = s (X U) * R 0 := by rw [eX]; exact h0q _
  have hqY : (mat wY).q = s (Y U) * R 0 := by rw [eY]; exact h0q _
  have h1 : (junctionMat (mat wX) (x U) (-1) (mat wY)).q = s U * (7 * R 0 ^ 2) := by
    rw [eX, eY, ← hW 0 U, h1q U, hRs 0]
  exact oddOrb_sys_window (s U) (s (X U)) (s (Y U)) (x U) (R 0) wX wY (by linarith) hsX hsY lX lY
    hqX hqY h6X h6Y h1

/-- At a name of cofactor one the two halves have `2 ≤ s_X s_Y ≤ 6`. -/
theorem oddOrb_sys_star_children {ι : Type*} (c₀ : ℕ) (hc₀ : 1 ≤ c₀) (s x : ι → ℤ)
    (X Y : ι → ι) (R : ℕ → ℤ) (W : ℕ → ι → Mat) (hR0 : R 0 = 7 ^ c₀)
    (hRs : ∀ t, R (t + 1) = 7 * R t ^ 2)
    (hW : ∀ t U, W (t + 1) U = junctionMat (W t (X U)) (x U) (-1) (W t (Y U)))
    (hs : ∀ U, 0 < s U) (h0q : ∀ U, (W 0 U).q = s U * R 0)
    (h1q : ∀ U, (W 1 U).q = s U * R 1) (h0 : ∀ U, ∃ w, oddOrb_shapedList w ∧ mat w = W 0 U)
    (hx : ∀ U, 2 ≤ x U ∧ x U ≤ 5) (star : ι) (hstar : s star = 1) :
    2 ≤ s (X star) * s (Y star) ∧ s (X star) * s (Y star) ≤ 6 := by
  have hw := oddOrb_sys_window_at c₀ hc₀ s x X Y R W hR0 hRs hW hs h0q h1q h0 star
  have hc := oddOrb_sys_children (s star) (s (X star)) (s (Y star)) (x star) (hx star).1
    (hx star).2 (hs star) (hs _) (hs _) hw
  rw [hstar] at hc
  omega

end ZarembaSeven
