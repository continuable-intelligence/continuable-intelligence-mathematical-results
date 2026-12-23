import ZarembaSeven.Lineage
import ZarembaSeven.Barriers

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Lift laws of carried fold systems and the overlap identity.

* `overlap_identity`: Euler's continuant identity in denominator form,
  `den v · den (u [x₁] v [x₂] rev w)`
  `= den (u [x₁] v) · den (v [x₂] rev w) + det (mat v) den u den w`;
  `overlap_den` is its use for three pieces of one denominator `Q`.
* `full_coset_barrier`: no `p` unimodular matrices with a common denominator
  divisible by the prime `p` have lower left entries `a₀ + j g` (`j < p`, `p ∤ g`); the barriers
  `pair_parity_barrier` (`p = 2`) and `three_offset_barrier` (`p = 3`) are its instances.
* `link_lift`: the constructive direction of `lineage_forward`.
* `fold_rel_lift`: the constructive direction of `production_rigidity`. -/

/-- Euler's continuant identity for a word with a middle piece `v`:
`den v * den (u ++ [x₁] ++ v ++ [x₂] ++ reverse w)
  = den (u ++ [x₁] ++ v) * den (v ++ [x₂] ++ reverse w) + det (mat v) * den u * den w`. -/
theorem overlap_identity (u v w : List ℕ) (x₁ x₂ : ℕ) :
    ((den v : ℕ) : ℤ) * ((den (u ++ [x₁] ++ v ++ [x₂] ++ w.reverse) : ℕ) : ℤ) =
      ((den (u ++ [x₁] ++ v) : ℕ) : ℤ) * ((den (v ++ [x₂] ++ w.reverse) : ℕ) : ℤ) +
        det (mat v) * ((den u : ℕ) : ℤ) * ((den w : ℕ) : ℤ) := by
  simp only [← (mat_den _).1, mat_append, mat_reverse]
  simp only [mat, mul, tr, det]
  ring

/-- The overlap step: three words of one denominator `Q` whose two overlapping
concatenations have denominators `Q t₁`, `Q t₂` with `t₁ t₂ = Q' - det (mat v)` give a word of
denominator `Q Q'`. -/
theorem overlap_den (u v w : List ℕ) (x₁ x₂ : ℕ) (Q Q' t₁ t₂ : ℤ) (hQ : 0 < Q)
    (hu : ((den u : ℕ) : ℤ) = Q) (hv : ((den v : ℕ) : ℤ) = Q) (hw : ((den w : ℕ) : ℤ) = Q)
    (h₁ : ((den (u ++ [x₁] ++ v) : ℕ) : ℤ) = Q * t₁)
    (h₂ : ((den (v ++ [x₂] ++ w.reverse) : ℕ) : ℤ) = Q * t₂)
    (ht : t₁ * t₂ = Q' - det (mat v)) :
    ((den (u ++ [x₁] ++ v ++ [x₂] ++ w.reverse) : ℕ) : ℤ) = Q * Q' := by
  have h := overlap_identity u v w x₁ x₂
  rw [hu, hv, hw, h₁, h₂] at h
  have : Q * (((den (u ++ [x₁] ++ v ++ [x₂] ++ w.reverse) : ℕ) : ℤ) - Q * Q') = 0 := by
    linear_combination h + Q ^ 2 * ht
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hQ.ne'
  · linear_combination h0

/-- The full-coset barrier: no `p` unimodular matrices with a common denominator divisible by the
prime `p` have lower left entries `a₀ + j g` (`j < p`) with `p ∤ g`. For `p = 2, 3` and
`g = R` this is the content of `pair_parity_barrier` and `three_offset_barrier`. -/
theorem full_coset_barrier (p : ℕ) [hp : Fact p.Prime] (X : ℕ → Mat) (q a₀ g : ℤ)
    (hq : ∀ j < p, (X j).q = q) (hpq : (p : ℤ) ∣ q) (hg : ¬ (p : ℤ) ∣ g)
    (hdet : ∀ j < p, det (X j) = 1 ∨ det (X j) = -1)
    (ha : ∀ j < p, (X j).a = a₀ + j * g) : False := by
  have hg' : ((g : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  set j : ℕ := ((-(a₀ : ZMod p)) * ((g : ZMod p))⁻¹).val with hj
  have hjp : j < p := ZMod.val_lt _
  have hz : (((a₀ + j * g : ℤ)) : ZMod p) = 0 := by
    push_cast
    rw [hj, ZMod.natCast_zmod_val]
    field_simp
    ring
  have hdvd : (p : ℤ) ∣ (X j).a := by
    rw [ha j hjp]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hz
  have hd : (p : ℤ) ∣ det (X j) := by
    simp only [det]
    rw [hq j hjp]
    exact dvd_sub (dvd_mul_of_dvd_left hpq _) (dvd_mul_of_dvd_left hdvd _)
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.out.one_lt
  rcases hdet j hjp with h | h <;> rw [h] at hd
  · exact absurd (Int.le_of_dvd one_pos hd) (by omega)
  · have : (p : ℤ) ∣ 1 := by simpa using hd.neg_right
    exact absurd (Int.le_of_dvd one_pos this) (by omega)

/-- The constructive direction of `lineage_forward`: equal `κ` and a link of the X-parents give
the link of the folds one level up. -/
theorem link_lift (XU YU XV YV : Mat) (xU xV R' sU sV sXU sYU sXV sYV c₁ c₂ : ℤ)
    (hR : 0 < R') (hXU : XU.q = sXU * R') (hYU : YU.q = sYU * R') (hXV : XV.q = sXV * R')
    (hYV : YV.q = sYV * R') (hU : (junctionMat XU xU (-1) YU).q = sU * (7 * R' ^ 2))
    (hV : (junctionMat XV xV (-1) YV).q = sV * (7 * R' ^ 2)) (hs : sXU * sXV ≠ 0)
    (hκ : c₁ * (sV * sXV * det XU * sYU - sU * sXU * det XV * sYV) = 0)
    (hX : c₁ * sU * sV * (sXV * XU.a - sXU * XV.a) = c₂ * R' * sXU * sXV) :
    c₁ * (sV * (junctionMat XU xU (-1) YU).a - sU * (junctionMat XV xV (-1) YV).a) =
      c₂ * (7 * R' ^ 2) := by
  have aU := fold_a_level XU YU xU R' sU sXU sYU hR.ne' hXU hYU hU
  have aV := fold_a_level XV YV xV R' sV sXV sYV hR.ne' hXV hYV hV
  have h : (sXU * sXV) * (c₁ * (sV * (junctionMat XU xU (-1) YU).a -
      sU * (junctionMat XV xV (-1) YV).a) - c₂ * (7 * R' ^ 2)) = 0 := by
    linear_combination c₁ * sV * sXV * aU - c₁ * sU * sXU * aV + 7 * R' * hX + hκ
  rcases mul_eq_zero.1 h with h0 | h0
  · exact absurd h0 hs
  · linear_combination h0

/-- The constructive direction of `production_rigidity`: if the two halves `τ₁ = F(X₁, x₁, Y₁)`,
`τ₂ = F(X₂, x₂, Y₂)` (denominators `s₁ 7 R²`, `s₂ 7 R²`, halves of the level `R`) carry the same
`λ` (`C = 0`) and the forward values of their Y-parents differ by exactly
`7 s_σ / (s₁ s₂) - x`, then the fold `F(τ₁, x, τ₂)` has the denominator `s_σ 7 (7 R²)²`. -/
theorem fold_rel_lift (X₁ Y₁ X₂ Y₂ : Mat) (x₁ x₂ x R s₁ s₂ sσ sX₁ sY₁ sX₂ sY₂ : ℤ)
    (hR : 0 < R) (hX₁ : X₁.q = sX₁ * R) (hY₁ : Y₁.q = sY₁ * R) (hX₂ : X₂.q = sX₂ * R)
    (hY₂ : Y₂.q = sY₂ * R) (h₁ : (junctionMat X₁ x₁ (-1) Y₁).q = s₁ * (7 * R ^ 2))
    (h₂ : (junctionMat X₂ x₂ (-1) Y₂).q = s₂ * (7 * R ^ 2)) (hsY : sY₁ * sY₂ ≠ 0)
    (hC : s₂ * det Y₁ * sX₁ * sY₂ = s₁ * det Y₂ * sX₂ * sY₁)
    (hrel : s₁ * s₂ * (sY₂ * Y₁.a - sY₁ * Y₂.a) = (7 * sσ - x * s₁ * s₂) * R * sY₁ * sY₂) :
    (junctionMat (junctionMat X₁ x₁ (-1) Y₁) x (-1) (junctionMat X₂ x₂ (-1) Y₂)).q =
      sσ * (7 * (7 * R ^ 2) ^ 2) := by
  have b₁ := fold_b_level X₁ Y₁ x₁ R s₁ sX₁ sY₁ hR.ne' hX₁ hY₁ h₁
  have b₂ := fold_b_level X₂ Y₂ x₂ R s₂ sX₂ sY₂ hR.ne' hX₂ hY₂ h₂
  set τ₁ := junctionMat X₁ x₁ (-1) Y₁ with hτ₁
  set τ₂ := junctionMat X₂ x₂ (-1) Y₂ with hτ₂
  have key : (sY₁ * sY₂) * (x * s₁ * s₂ * (7 * R ^ 2) + s₂ * τ₁.b - s₁ * τ₂.b -
      7 * sσ * (7 * R ^ 2)) = 0 := by
    linear_combination s₂ * sY₂ * b₁ - s₁ * sY₁ * b₂ + 7 * R * hrel - hC
  have hbr : x * s₁ * s₂ * (7 * R ^ 2) + s₂ * τ₁.b - s₁ * τ₂.b = 7 * sσ * (7 * R ^ 2) := by
    rcases mul_eq_zero.1 key with h0 | h0
    · exact absurd h0 hsY
    · linear_combination h0
  rw [junctionMat_q, h₁, h₂]
  linear_combination (7 * R ^ 2) * hbr

end ZarembaSeven
