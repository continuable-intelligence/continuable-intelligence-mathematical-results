import ZarembaSeven.DualWindowCells
import ZarembaSeven.MixedLeftRow

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The Hecke link of the open cells of the convergent descent beyond the first letter.

* `junction_second_column`: at a junction `r = X [[x, e], [1, 0]] Yᵀ`,
  `a_X b_r - q_X s_r = -a_Y det X`.
* `left_factor_det`: on a left cell the column of `W = W₁ ++ k :: W₃`, the descent row and the
  left cut identity force `det W₁ = η d_W`.
* `left_hecke_link`: on a left cell `7 ^ 4 ∣ S' (g p' - η d_U d_W s ^ 2 a_U)`; with `S' = 1`,
  `g t = s ^ 2` and `g` prime to `7` this is `p' ≡ η d_U d_W t a_U (mod 7 ^ 4)`
  (`left_hecke_link_unit`), that is `a_{W₁} / q_{W₁} = {η d_U d_W s ^ 2 a_U / q_U}`.
* `right_link_translate`: on a right cell `g p' = s a_V - ε σ_v 7 ^ 4` with `s σ_v = g S'` is the
  translation `p' / (S' 7 ^ 4) = a_V / (σ_v 7 ^ 4) - ε / s`.
* `left_hecke_letters`: a point of `LeftWindowPoint` in the open left cell `(2, 4)` whose
  matrices `U`, `W₁`, `W₃` and `W = W₁ ++ 2 :: W₃` are continuant matrices of words with letters
  at most five. -/

/-- At a junction `r = X [[x, e], [1, 0]] Yᵀ`: `a_X b_r - q_X s_r = -a_Y det X`. -/
theorem junction_second_column (X Y : Mat) (x e : ℤ) :
    X.a * (junctionMat X x e Y).b - X.q * (junctionMat X x e Y).s = -Y.a * det X := by
  simp only [junctionMat, junction, Mat.mul, Mat.tr, Mat.det]
  ring

/-- On a left cell the column `a_W = p' q_{k :: W₃} + s_{W₁} a_{k :: W₃}`, the descent row
`7 ^ 5 = S' (k K' 7 ^ 4 + a_{W₃}) + K' b_{W₁}` and the left cut identity
`g S' a_W - g p' 7 ^ 5 = det r d_U d_W (d_W g K')` with `det r = -e d_U d_V` and
`e d_V d_W = -η` give `det W₁ = η d_W`. -/
theorem left_factor_det (g S' K' η e dU dV dW aW p' k aW3 bW1 sW1 dr : ℤ) (hg : g ≠ 0)
    (hK : K' ≠ 0) (hdU : dU = 1 ∨ dU = -1) (hdW : dW = 1 ∨ dW = -1) (hη : e * dV * dW = -η)
    (hdr : dr = -e * dU * dV)
    (hcut : g * S' * aW - g * p' * 7 ^ 5 = dr * dU * dW * (dW * (g * K')))
    (hrow : 7 ^ 5 = S' * (k * (K' * 7 ^ 4) + aW3) + K' * bW1)
    (hcol : aW = p' * (k * (K' * 7 ^ 4) + aW3) + sW1 * (K' * 7 ^ 4)) :
    det ⟨S' * 7 ^ 4, bW1, p', sW1⟩ = η * dW := by
  have hU2 : dU ^ 2 = 1 := by rcases hdU with rfl | rfl <;> norm_num
  have hW2 : dW ^ 2 = 1 := by rcases hdW with rfl | rfl <;> norm_num
  have key : g * K' * (S' * 7 ^ 4 * sW1 - p' * bW1) = g * K' * (η * dW) := by
    linear_combination hcut - g * S' * hcol + g * p' * hrow +
      (dr * dU * g * K' + e * dV * g * K') * hW2 + dU * g * K' * hdr - e * dV * g * K' * hU2 -
      dW * g * K' * hη
  have h := mul_left_cancel₀ (mul_ne_zero hg hK) key
  change S' * 7 ^ 4 * sW1 - p' * bW1 = η * dW
  exact h

/-- The Hecke link of a left cell: `7 ^ 4 ∣ S' (g p' - η d_U d_W s ^ 2 a_U)`. -/
theorem left_hecke_link (s g S' K' η sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v : ℤ)
    (h : LeftCutPoint s g S' K' η sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v)
    (hdU : dU = 1 ∨ dU = -1) (hη : η = 1 ∨ η = -1) :
    (7 : ℤ) ^ 4 ∣ S' * (g * p' - η * dU * dW * s ^ 2 * aU) := by
  simp only [LeftCutPoint] at h
  obtain ⟨h1, hU, hV, -, -, -, h7, -, h9, h10, h11, h12, -, h14, -⟩ := h
  have hU2 : dU ^ 2 = 1 := by rcases hdU with rfl | rfl <;> norm_num
  have hη2 : η ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
  have hg : g ≠ 0 := by
    rintro rfl
    simp at h14
  have hI1 := junction_second_column ⟨g * S' * 7 ^ 4, bU, aU, sU⟩ ⟨sv * 7 ^ 4, bV, aV, sV⟩ x e
  have hdr := det_junction_connector ⟨g * S' * 7 ^ 4, bU, aU, sU⟩ ⟨sv * 7 ^ 4, bV, aV, sV⟩ x e
  rw [hdr, hU, hV] at h11
  rw [hU, h7] at hI1
  simp only at hI1
  set rs := (junctionMat ⟨g * S' * 7 ^ 4, bU, aU, sU⟩ x e ⟨sv * 7 ^ 4, bV, aV, sV⟩).s
  have hB : η * S' * g * p' - S' * s * aV =
      7 ^ 4 * (-(g * p' * 7 ^ 5 * K') - ε * S' * sv - η * dW * g * K' ^ 2) := by
    apply mul_left_cancel₀ (mul_ne_zero (show (7 : ℤ) ^ 5 ≠ 0 by norm_num) hg)
    linear_combination -(s * sv) * h11 + s * sv * 7 ^ 5 * h12 +
      s * sv * e * dV * dW * (s * aW * sv + ε * 7 ^ 9 * sv - s * aV * 7 ^ 5) * hU2 +
      s * sv * (s * aW * sv + ε * 7 ^ 9 * sv - s * aV * 7 ^ 5) * h10 -
      g * (s * aW * sv + ε * 7 ^ 9 * sv - s * aV * 7 ^ 5) * S' * hη2 - η * 7 ^ 9 * K' * g * h9 -
      7 ^ 5 * g * p' * h1 - η * (s * aW * sv + ε * 7 ^ 9 * sv - s * aV * 7 ^ 5) * h1
  refine ⟨η * S' * s * (-(dU * aU * s * 7 ^ 5 * aW) - dU * aU * ε * 7 ^ 14 + dU * g * S' * rs) +
    η * (-(g * p' * 7 ^ 5 * K') - ε * S' * sv - η * dW * g * K' ^ 2), ?_⟩
  linear_combination η * hB + η * S' * s * dU * hI1 - η * S' * s * aV * hU2 - S' * g * p' * hη2

/-- The Hecke link of a left cell with `S' = 1`, `g t = s ^ 2` and `g` prime to `7 ^ 4`:
`p' ≡ η d_U d_W t a_U (mod 7 ^ 4)`. -/
theorem left_hecke_link_unit (s g K' η sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v t : ℤ)
    (h : LeftCutPoint s g 1 K' η sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v)
    (hdU : dU = 1 ∨ dU = -1) (hη : η = 1 ∨ η = -1) (ht : g * t = s ^ 2)
    (hg : IsCoprime ((7 : ℤ) ^ 4) g) :
    (7 : ℤ) ^ 4 ∣ p' - η * dU * dW * t * aU := by
  have hL := left_hecke_link s g 1 K' η sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v h hdU
    hη
  rw [← ht] at hL
  apply hg.dvd_of_dvd_mul_left
  have he : g * (p' - η * dU * dW * t * aU) = 1 * (g * p' - η * dU * dW * (g * t) * aU) := by ring
  rw [he]
  exact hL

/-- On a right cell `g p' = s a_V - ε σ_v 7 ^ 4` with `s σ_v = g S'` is the translation
`p' / (S' 7 ^ 4) = a_V / (σ_v 7 ^ 4) - ε / s`. -/
theorem right_link_translate (s g S' sv aV ε p' : ℤ) (hs : s ≠ 0) (hS : S' ≠ 0) (hsv0 : sv ≠ 0)
    (hsv : s * sv = g * S') (hp : g * p' = s * aV - ε * sv * 7 ^ 4) :
    (p' : ℚ) / (S' * 7 ^ 4) = aV / (sv * 7 ^ 4) - ε / s := by
  have hsv' : (s : ℚ) * sv = g * S' := by exact_mod_cast hsv
  have hp' : (g : ℚ) * p' = s * aV - ε * sv * 7 ^ 4 := by exact_mod_cast hp
  have hs' : (s : ℚ) ≠ 0 := by exact_mod_cast hs
  have hS' : (S' : ℚ) ≠ 0 := by exact_mod_cast hS
  have hsv0' : (sv : ℚ) ≠ 0 := by exact_mod_cast hsv0
  have h1 : (sv : ℚ) * 7 ^ 4 ≠ 0 := mul_ne_zero hsv0' (by norm_num)
  have h2 : (S' : ℚ) * 7 ^ 4 ≠ 0 := mul_ne_zero hS' (by norm_num)
  rw [div_sub_div _ _ h1 hs', div_eq_div_iff h2 (mul_ne_zero h1 hs')]
  linear_combination ((p' : ℚ) * 7 ^ 4) * hsv' + ((S' : ℚ) * 7 ^ 4) * hp'

/-- A point of `LeftWindowPoint` in the open left cell `(2, 4)` (`η = 1`, `k = 2`,
`(x, e) = (1, -1)`, `ε = 1`, `d_U = d_V = d_W = d_{W₁} = 1`) whose matrices
`U = ⟨9604, 4245, 5371, 2374⟩`, `W₁ = ⟨2401, 1844, 569, 437⟩`, `W₃ = ⟨4802, 1485, 3515, 1087⟩` and
`W = W₁ ++ 2 :: W₃` are continuant matrices of words with letters at most five. -/
theorem left_hecke_letters :
    LeftWindowPoint 2 4 1 2 1 161414430 1 (-1) 1 1 1 1 4245 5371 2374 219745573843 285622853093
      161949112480 9563185 12479197 2957378 2276 569 (-132) 557 2 3515 1844 437 1 ∧
    mat [1, 1, 3, 1, 2, 1, 1, 3, 4, 1, 3, 2] = ⟨9604, 4245, 5371, 2374⟩ ∧
    mat [4, 4, 1, 1, 4, 3, 3, 1] = ⟨2401, 1844, 569, 437⟩ ∧
    mat [1, 2, 1, 2, 1, 2, 1, 1, 3, 4, 3] = ⟨4802, 1485, 3515, 1087⟩ ∧
    mat ([4, 4, 1, 1, 4, 3, 3, 1] ++ 2 :: [1, 2, 1, 2, 1, 2, 1, 1, 3, 4, 3]) =
      ⟨7 ^ 9, 12479197, 9563185, 2957378⟩ ∧
    Letters [1, 1, 3, 1, 2, 1, 1, 3, 4, 1, 3, 2] ∧ Letters [4, 4, 1, 1, 4, 3, 3, 1] ∧
    Letters [1, 2, 1, 2, 1, 2, 1, 1, 3, 4, 3] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [LeftWindowPoint, LeftCutPoint, DualWindow, junctionMat, junction, Mat.mul, Mat.tr,
      Mat.det]
  · norm_num [mat]
  · norm_num [mat]
  · norm_num [mat]
  · norm_num [mat]
  · unfold Letters; decide
  · unfold Letters; decide
  · unfold Letters; decide

end ZarembaSeven
