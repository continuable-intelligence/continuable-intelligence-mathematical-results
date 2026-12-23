import ZarembaSeven.OddSideThreeAdicNo

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The class theorem of the approach "residues of one production".

* `ta3_zmod`: in `ZMod 3`, the end laws of one fold (`fold_a_gen`, `fold_b_gen` divided by `3`),
  the determinant residues at the fold and at its halves and `t ^ 2 = 1` give
  `t = b_X w - u b_Y`.
* `ta3_of_end_laws`: the same over `ℤ`: if a fold has cofactor `3 t` (`3 ∤ t`) and halves
  `3 u`, `3 w`, the residue of the three-adic law (TA3) follows from the end laws of the same
  fold and the determinant residues.
* `ta3_of_end_laws_at`: the same at every production and every level `n ≥ N₀` of a lettered
  binary carried system, derived from `fold_a_gen`, `fold_b_gen`, `det_junctionMat` and
  `numerator_residue` alone (not from `three_adic_child`).

Reading: (TA3) lies in the closure of the end laws and the determinant residues of its own
production, so every assignment of residues meeting those laws meets (TA3); the class of
approaches "residues of one production" adds nothing beyond the end laws and is closed by this
lemma.

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`). -/

/-- (In `ZMod 3`) The residue of (TA3) from the end laws and the determinant residues. -/
theorem ta3_zmod (aF bF aX bX aY bY t u w eX eY G : ZMod 3)
    (ha : aF * u = G * t * aX + eX * w) (hb : bF * w = G * t * aY - eY * u)
    (hF : aF * bF + eX * eY = 0) (hX : aX * bX + eX = 0) (hY : aY * bY + eY = 0)
    (heX : eX ^ 2 = 1) (heY : eY ^ 2 = 1) (hG : G = 1) (ht : t ^ 2 = 1) :
    t - (bX * w - u * bY) = 0 := by
  subst hG
  have h1 : (t * aX + eX * w) * (t * aY - eY * u) + u * w * eX * eY = 0 := by
    linear_combination u * w * hF - bF * w * ha - (t * aX + eX * w) * hb
  have hS : aX * aY - t * eY * u * aX + t * eX * w * aY = 0 := by
    linear_combination h1 - aX * aY * ht
  have hα : eX * aX * bX = -1 := by linear_combination eX * hX - heX
  have hβ : eY * aY * bY = -1 := by linear_combination eY * hY - heY
  have hM : 1 + t * u * bY - t * w * bX = 0 := by
    linear_combination (eX * eY * bX * bY) * hS - (eY * aY * bY) * hα + hβ +
      t * u * bY * (eY ^ 2 * hα - heY) - t * w * bX * (eX ^ 2 * hβ - heX)
  linear_combination t * hM + (w * bX - u * bY) * ht

/-- (CT3) The class theorem over `ℤ`: the end laws of one fold with cofactor `3 t` (`3 ∤ t`) and
halves `3 u`, `3 w`, and the determinant residues at the fold and its halves, give the residue
`t = b_X w - u b_Y (mod 3)` of (TA3). -/
theorem ta3_of_end_laws (aF bF aX bX aY bY t u w eX eY g R : ℤ)
    (ha : aF * (3 * u) = g * (3 * t) * R * aX + eX * (3 * w))
    (hb : bF * (3 * w) = g * (3 * t) * R * aY - eY * (3 * u))
    (hF : (3 : ℤ) ∣ aF * bF + eX * eY) (hX : (3 : ℤ) ∣ aX * bX + eX)
    (hY : (3 : ℤ) ∣ aY * bY + eY) (heX : eX = 1 ∨ eX = -1) (heY : eY = 1 ∨ eY = -1)
    (hgR : (3 : ℤ) ∣ g * R - 1) (ht : ¬ (3 : ℤ) ∣ t) :
    (3 : ℤ) ∣ t - (bX * w - u * bY) := by
  have z : ∀ c : ℤ, (3 : ℤ) ∣ c → ((c : ℤ) : ZMod 3) = 0 := fun c h =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mpr (by exact_mod_cast h)
  have ha' : aF * u = g * R * t * aX + eX * w := by
    have h3 : (3 : ℤ) * (aF * u) = 3 * (g * R * t * aX + eX * w) := by linear_combination ha
    exact mul_left_cancel₀ (by norm_num) h3
  have hb' : bF * w = g * R * t * aY - eY * u := by
    have h3 : (3 : ℤ) * (bF * w) = 3 * (g * R * t * aY - eY * u) := by linear_combination hb
    exact mul_left_cancel₀ (by norm_num) h3
  have ca := congrArg (Int.cast : ℤ → ZMod 3) ha'
  have cb := congrArg (Int.cast : ℤ → ZMod 3) hb'
  have cF := z _ hF
  have cX := z _ hX
  have cY := z _ hY
  have cG := z _ hgR
  push_cast at ca cb cF cX cY cG
  have hG : ((g : ZMod 3) * (R : ZMod 3)) = 1 := by linear_combination cG
  have ht0 : (t : ZMod 3) ≠ 0 := by
    intro h0
    exact ht (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd t 3).mp h0)
  have hT : (t : ZMod 3) ^ 2 = 1 := ZMod.pow_card_sub_one_eq_one ht0
  have hsq : ∀ e : ℤ, (e = 1 ∨ e = -1) → ((e : ZMod 3)) ^ 2 = 1 := by
    rintro e (rfl | rfl) <;> norm_num
  have key := ta3_zmod _ _ _ _ _ _ _ _ _ _ _ _ ca cb cF cX cY (hsq _ heX) (hsq _ heY) hG hT
  have hk : (((t - (bX * w - u * bY) : ℤ)) : ZMod 3) = 0 := by
    push_cast
    exact key
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hk

/-- (CT3 at a production) In a lettered binary carried system, if `s P = 3 t` with `3 ∤ t` and the
halves of the production `β` of `P` have cofactors `3 u`, `3 w`, then at every level `n ≥ N₀`
the residue `t = b_X w - u b_Y (mod 3)` of (TA3) follows from `fold_a_gen`, `fold_b_gen`,
`det_junctionMat` and `numerator_residue` at the same production. -/
theorem ta3_of_end_laws_at {ι : Type*} (N₀ : ℕ) (s ε : ι → ℤ) (x : ℕ → ι → ℤ)
    (X Y : ℕ → ι → ι) (W : ℕ → ι → Mat)
    (hW : ∀ n, N₀ ≤ n → ∀ β, β < 2 → ∀ U,
      W (2 * n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U)))
    (hq : ∀ n, N₀ ≤ n → ∀ U, (W n U).q = s U * 7 ^ n)
    (hdet : ∀ n, N₀ ≤ n → ∀ U, det (W n U) = ε U) (hε : ∀ U, ε U = 1 ∨ ε U = -1)
    (P : ι) (β : ℕ) (hβ : β < 2) (t u w : ℤ) (n : ℕ) (hn : N₀ ≤ n)
    (hP : s P = 3 * t) (hXP : s (X β P) = 3 * u) (hYP : s (Y β P) = 3 * w)
    (ht : ¬ (3 : ℤ) ∣ t) :
    (3 : ℤ) ∣ t - ((W n (X β P)).b * w - u * (W n (Y β P)).b) := by
  have hF := hq (2 * n + β) (by omega) P
  rw [hW n hn β hβ P, pow_seven_bits] at hF
  have hX := hq n hn (X β P)
  have hY := hq n hn (Y β P)
  have hR : (7 : ℤ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have ha := fold_a_gen (W n (X β P)) (W n (Y β P)) (x β P) (7 ^ n) (7 ^ β) (s P)
    (s (X β P)) (s (Y β P)) hR hX hY hF
  have hb := fold_b_gen (W n (X β P)) (W n (Y β P)) (x β P) (7 ^ n) (7 ^ β) (s P)
    (s (X β P)) (s (Y β P)) hR hX hY hF
  have hdF := hdet (2 * n + β) (by omega) P
  rw [hW n hn β hβ P, det_junctionMat, hdet n hn (X β P), hdet n hn (Y β P)] at hdF
  have rF := numerator_residue N₀ s ε W hq hdet P (2 * n + β) (by omega) ⟨t, hP⟩
  rw [hW n hn β hβ P, ← hdF] at rF
  have rX := numerator_residue N₀ s ε W hq hdet (X β P) n hn ⟨u, hXP⟩
  have rY := numerator_residue N₀ s ε W hq hdet (Y β P) n hn ⟨w, hYP⟩
  rw [hP, hXP, hYP, hdet n hn (X β P)] at ha
  rw [hP, hXP, hYP, hdet n hn (Y β P)] at hb
  obtain ⟨-, hm⟩ := three_pow_seven β n
  exact ta3_of_end_laws _ _ _ _ _ _ t u w (ε (X β P)) (ε (Y β P)) (7 ^ β) (7 ^ n) ha hb rF rX rY
    (hε _) (hε _) hm ht

end ZarembaSeven
