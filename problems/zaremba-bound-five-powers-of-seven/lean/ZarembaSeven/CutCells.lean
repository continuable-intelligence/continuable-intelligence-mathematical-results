import ZarembaSeven.HeckeCells

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The translate condition, the cut identity and their residues in the open cells of the
convergent descent of a letter pair.

* `translate_iff_cut`: at a junction `r = X [[x, e], [1, 0]] Yᵀ` with `q_Y ≠ 0` the condition
  `b_r = B` is the identity `q_Y B - q_r a_Y = e det Y q_X`.
* `translate_iff_cut_value`: with `q_U = σ_u 7 ^ 4`, `q_V = σ_v 7 ^ 4`, `q_r = s 7 ^ 18` the
  translate `b_r = s (7 ^ 9 a_W - det W) + ε 7 ^ 18` is the cut identity
  `e σ_u det V + s σ_v det W = 7 ^ 9 (s a_W σ_v + ε 7 ^ 9 σ_v - s a_V 7 ^ 5)`; the two are one.
* `cut_value_sign`: `e σ_u d_V + (7 ^ 9 L + η σ_u) d_W = 7 ^ 9 K` with `0 < 2 σ_u < 7 ^ 9` gives
  `K = d_W L` and `e d_V d_W = -η`.
* `left_sign_three`, `left_sign_eight`, `right_sign_three`: the residues of the cut identity, of
  `det V` and of the junction row at the primes `3` and `2` fix the sign `ε` of the translate.
* `LeftCutPoint`, `RightCutPoint`, `left_cut_points`, `right_cut_points`: one integer point in
  each open cell meeting the junction row, the translate condition, the cut identity, the three
  determinants, the left cut identity with its coprime factor or the right reduced form, the bound
  of the cut value and the windows; these identities hold in every open cell. -/

/-- At a junction `r = X [[x, e], [1, 0]] Yᵀ` with `q_Y ≠ 0`, `b_r = B` is the identity
`q_Y B - q_r a_Y = e det Y q_X`. -/
theorem translate_iff_cut (X Y : Mat) (x e B : ℤ) (hY : Y.q ≠ 0) :
    (junctionMat X x e Y).b = B ↔
      Y.q * B - (junctionMat X x e Y).q * Y.a = e * det Y * X.q := by
  have h := junctionMat_end_right X Y x e
  constructor
  · rintro rfl
    linear_combination h
  · intro hc
    apply mul_right_cancel₀ hY
    linear_combination h - hc

/-- The translate of a junction `r = U [[x, e], [1, 0]] Vᵀ` of the level `18` with
`q_U = σ_u 7 ^ 4`, `q_V = σ_v 7 ^ 4`, `q_r = s 7 ^ 18` is the cut identity. -/
theorem translate_iff_cut_value (U V W : Mat) (x e s su sv ε : ℤ) (hU : U.q = su * 7 ^ 4)
    (hV : V.q = sv * 7 ^ 4) (hr : (junctionMat U x e V).q = s * 7 ^ 18) (hsv : sv ≠ 0) :
    (junctionMat U x e V).b = s * (7 ^ 9 * W.a - det W) + ε * 7 ^ 18 ↔
      e * su * det V + s * sv * det W =
        7 ^ 9 * (s * W.a * sv + ε * 7 ^ 9 * sv - s * V.a * 7 ^ 5) := by
  have hVq : V.q ≠ 0 := by
    rw [hV]
    exact mul_ne_zero hsv (by norm_num)
  rw [translate_iff_cut U V x e _ hVq, hr, hU, hV]
  constructor
  · intro h
    apply mul_left_cancel₀ (show (7 : ℤ) ^ 4 ≠ 0 by norm_num)
    linear_combination (-1 : ℤ) * h
  · intro h
    linear_combination (-(7 : ℤ) ^ 4) * h

/-- The value of the cut: `e σ_u d_V + (7 ^ 9 L + η σ_u) d_W = 7 ^ 9 K` with `0 < 2 σ_u < 7 ^ 9`
and unit signs gives `K = d_W L` and `e d_V d_W = -η`. In a left cell `L = g K'`, `σ_u = g S'`. -/
theorem cut_value_sign (su L K η e dV dW : ℤ) (hsu0 : 0 < su) (hsu : 2 * su < 7 ^ 9)
    (he : e = 1 ∨ e = -1) (hdV : dV = 1 ∨ dV = -1) (hdW : dW = 1 ∨ dW = -1)
    (hη : η = 1 ∨ η = -1)
    (hcut : e * su * dV + (7 ^ 9 * L + η * su) * dW = 7 ^ 9 * K) :
    K = dW * L ∧ e * dV * dW = -η := by
  have key : su * (e * dV + η * dW) = 7 ^ 9 * (K - dW * L) := by linear_combination hcut
  have h79 : (7 : ℤ) ^ 9 = 40353607 := by norm_num
  rw [h79] at hsu key
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = K - dW * L := ⟨_, rfl⟩
  rw [← hM] at key
  have hD : e * dV + η * dW = 0 ∨ e * dV + η * dW = 2 ∨ e * dV + η * dW = -2 := by
    rcases he with rfl | rfl <;> rcases hdV with rfl | rfl <;> rcases hdW with rfl | rfl <;>
      rcases hη with rfl | rfl <;> norm_num
  have hM0 : M = 0 := by
    rcases hD with hD | hD | hD <;> rw [hD] at key
    · linarith
    · rcases le_or_gt M 0 with h | h
      · linarith
      · have h1 : 0 + 1 ≤ M := Int.add_one_le_iff.mpr h
        linarith
    · rcases le_or_gt 0 M with h | h
      · linarith
      · have h1 : M + 1 ≤ 0 := Int.add_one_le_iff.mpr h
        linarith
  have hD0 : e * dV + η * dW = 0 := by
    rw [hM0, mul_zero] at key
    rcases mul_eq_zero.mp key with h | h
    · linarith
    · exact h
  refine ⟨by linarith, ?_⟩
  rcases hdW with rfl | rfl <;> linarith

/-- The sign of the translate in the left cell `(3, 3)`: from `3 ∣ a_V - ε + d_W K'` (the cut
identity), `3 ∣ a_V b_V + d_V` (`det V` with `3 ∣ q_V`), `3 ∣ b_U + e S' b_V - 1` (the junction row
divided by `9`), `b_U`, `b_V`, `S'` prime to `3` and `e d_V d_W = -1`:
`ε ≡ d_W (K' - S') (mod 3)`; with `S' K' = 2` this is `ε ≡ d_W S'`. -/
theorem left_sign_three (S' K' e ε dV dW aV bV bU : ℤ) (he : e = 1 ∨ e = -1)
    (hε : ε = 1 ∨ ε = -1) (hdV : dV = 1 ∨ dV = -1) (hdW : dW = 1 ∨ dW = -1)
    (hη : e * dV * dW = -1) (hcut : (3 : ℤ) ∣ aV - ε + dW * K') (hdet : (3 : ℤ) ∣ aV * bV + dV)
    (hJ : (3 : ℤ) ∣ bU + e * (S' * bV) - 1) (hU : ¬ (3 : ℤ) ∣ bU) (hV : ¬ (3 : ℤ) ∣ bV)
    (hS : ¬ (3 : ℤ) ∣ S') : (3 : ℤ) ∣ ε - dW * (K' - S') := by
  have h3 : (3 : ℤ) ∣ bV - bV % 3 := by omega
  have hdet' : (3 : ℤ) ∣ aV * (bV % 3) + dV := by
    have h := dvd_sub hdet (Dvd.dvd.mul_left h3 aV)
    rwa [show aV * bV + dV - aV * (bV - bV % 3) = aV * (bV % 3) + dV by ring] at h
  have hJ' : (3 : ℤ) ∣ bU + e * (S' * (bV % 3)) - 1 := by
    have h := dvd_sub hJ (Dvd.dvd.mul_left h3 (e * S'))
    rwa [show bU + e * (S' * bV) - 1 - e * S' * (bV - bV % 3) = bU + e * (S' * (bV % 3)) - 1 by
      ring] at h
  have hb : bV % 3 = 1 ∨ bV % 3 = 2 := by omega
  clear hdet hJ h3
  have hs : S' % 3 = 1 ∨ S' % 3 = 2 := by omega
  have hu : bU % 3 = 1 ∨ bU % 3 = 2 := by omega
  clear hU hS hV
  rcases hb with hb | hb <;> rw [hb] at hdet' hJ' <;> rcases hs with hs | hs <;>
    rcases hu with hu | hu <;>
    rcases he with rfl | rfl <;> rcases hε with rfl | rfl <;> rcases hdV with rfl | rfl <;>
    rcases hdW with rfl | rfl <;> omega

/-- The sign of the translate in the left cell `(4, 8)`: from `4 ∣ a_V - 2 - ε N₂` (the cut
identity), `4 ∣ a_V b_V + d_V` (`det V` with `4 ∣ q_V`), `b_V` odd and `4 ∣ N₂ + S'`:
`d_V b_V ≡ 2 + ε S' (mod 4)`, so `ε` is fixed by `b_V mod 4`. -/
theorem left_sign_eight (S' N₂ ε dV aV bV : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hdV : dV = 1 ∨ dV = -1) (hN : (4 : ℤ) ∣ N₂ + S') (hcut : (4 : ℤ) ∣ aV - 2 - ε * N₂)
    (hdet : (4 : ℤ) ∣ aV * bV + dV) (hV : ¬ (2 : ℤ) ∣ bV) :
    (4 : ℤ) ∣ dV * bV - 2 - ε * S' := by
  have hP : (aV * bV) % 4 = ((aV % 4) * (bV % 4)) % 4 := Int.mul_emod _ _ _
  have ha : aV % 4 = 0 ∨ aV % 4 = 1 ∨ aV % 4 = 2 ∨ aV % 4 = 3 := by omega
  have hb : bV % 4 = 1 ∨ bV % 4 = 3 := by omega
  generalize aV * bV = P at hP hdet
  rcases hε with rfl | rfl <;> rcases hdV with rfl | rfl <;>
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hP <;> omega

/-- The sign of the translate in the right cell `(3, 3)` with `σ_v = 3`: from
`3 ∣ e d_V K' - ε + a_V` (the cut identity divided by `3`, `K = 3 e d_V K'`), `K' ≡ 1 (mod 3)` and
`a_V` prime to `3`: `ε = -e d_V`. -/
theorem right_sign_three (K' e ε dV aV : ℤ) (he : e = 1 ∨ e = -1) (hε : ε = 1 ∨ ε = -1)
    (hdV : dV = 1 ∨ dV = -1) (hK : (3 : ℤ) ∣ K' - 1) (hcut : (3 : ℤ) ∣ e * dV * K' - ε + aV)
    (hV : ¬ (3 : ℤ) ∣ aV) : ε = -(e * dV) := by
  rcases he with rfl | rfl <;> rcases hε with rfl | rfl <;> rcases hdV with rfl | rfl <;> omega

/-- An integer point of a left cell `(s, g)`: `U = ⟨g S' 7 ^ 4, b_U, a_U, s_U⟩`,
`V = ⟨σ_v 7 ^ 4, b_V, a_V, s_V⟩`, `W = ⟨7 ^ 9, b_W, a_W, s_W⟩` with `s σ_v = g (7 ^ 9 K' + η S')`,
the junction row `q_r = s 7 ^ 18`, the translate, the cut identity with `K = d_W g K'` and
`e d_V d_W = -η`, the left cut identity `g S' a_W - n 7 ^ 5 = det r d_U d_W K` with `n = g p'` and
`p'` prime to `S' 7 ^ 4`, the bound `2 σ_u |K| 7 ^ 8 < g ^ 2 7 ^ 9` and the windows. -/
def LeftCutPoint (s g S' K' η sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v : ℤ) :
    Prop :=
  let U : Mat := ⟨g * S' * 7 ^ 4, bU, aU, sU⟩
  let V : Mat := ⟨sv * 7 ^ 4, bV, aV, sV⟩
  let W : Mat := ⟨7 ^ 9, bW, aW, sW⟩
  let K := s * aW * sv + ε * 7 ^ 9 * sv - s * aV * 7 ^ 5
  s * sv = g * (7 ^ 9 * K' + η * S') ∧ det U = dU ∧ det V = dV ∧ det W = dW ∧ 1 ≤ x ∧
    (junctionMat U x e V).q = s * 7 ^ 18 ∧
    (junctionMat U x e V).b = s * (7 ^ 9 * aW - dW) + ε * 7 ^ 18 ∧
    e * (g * S') * dV + s * sv * dW = 7 ^ 9 * K ∧ K = dW * (g * K') ∧ e * dV * dW = -η ∧
    g * S' * aW - n * 7 ^ 5 = det (junctionMat U x e V) * dU * dW * K ∧ g * p' = n ∧
    u * (S' * 7 ^ 4) + v * p' = 1 ∧ 2 * (g * S') * |K| * 7 ^ 8 < g ^ 2 * 7 ^ 9 ∧
    0 ≤ bU ∧ g * S' * 7 ^ 4 ≤ 6 * bU ∧ 7 * bU ≤ 6 * (g * S' * 7 ^ 4) ∧
    0 ≤ bV ∧ sv * 7 ^ 4 ≤ 6 * bV ∧ 7 * bV ≤ 6 * (sv * 7 ^ 4) ∧
    0 < aV ∧ aV < sv * 7 ^ 4 ∧ 0 < aW ∧ aW < 7 ^ 9

/-- An integer point of a right cell `(s, g)`: `U = ⟨g N 7 ^ 4, b_U, a_U, s_U⟩` with
`N = 7 ^ 9 K' + η S'`, `V = ⟨σ_v 7 ^ 4, b_V, a_V, s_V⟩`, `s σ_v = g S'`, the junction row, the
translate, the cut identity with `K = e d_V g K'` and `e d_V d_W = -η`, the reduced form
`g p' = s a_V - ε σ_v 7 ^ 4` with `p'` prime to `S' 7 ^ 4`, the bound of the cut value and the
windows. -/
def RightCutPoint (s g S' K' η sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW p' u v : ℤ) :
    Prop :=
  let U : Mat := ⟨g * (7 ^ 9 * K' + η * S') * 7 ^ 4, bU, aU, sU⟩
  let V : Mat := ⟨sv * 7 ^ 4, bV, aV, sV⟩
  let W : Mat := ⟨7 ^ 9, bW, aW, sW⟩
  let K := s * aW * sv + ε * 7 ^ 9 * sv - s * aV * 7 ^ 5
  s * sv = g * S' ∧ det U = dU ∧ det V = dV ∧ det W = dW ∧ 1 ≤ x ∧
    (junctionMat U x e V).q = s * 7 ^ 18 ∧
    (junctionMat U x e V).b = s * (7 ^ 9 * aW - dW) + ε * 7 ^ 18 ∧
    e * (g * (7 ^ 9 * K' + η * S')) * dV + s * sv * dW = 7 ^ 9 * K ∧ K = e * dV * (g * K') ∧
    e * dV * dW = -η ∧ g * p' = s * aV - ε * sv * 7 ^ 4 ∧ u * (S' * 7 ^ 4) + v * p' = 1 ∧
    2 * (s * sv) * |K| * 7 ^ 8 < g ^ 2 * 7 ^ 9 ∧
    0 ≤ bU ∧ g * (7 ^ 9 * K' + η * S') * 7 ^ 4 ≤ 6 * bU ∧
    7 * bU ≤ 6 * (g * (7 ^ 9 * K' + η * S') * 7 ^ 4) ∧
    0 ≤ bV ∧ sv * 7 ^ 4 ≤ 6 * bV ∧ 7 * bV ≤ 6 * (sv * 7 ^ 4) ∧
    0 < aV ∧ aV < sv * 7 ^ 4 ∧ 0 < aW ∧ aW < 7 ^ 9

/-- One integer point in each open left cell `(2, 2)` (`η = -1`), `(2, 4)`, `(3, 3)` (`η = 1`),
`(4, 8)` (`η = 1`). -/
theorem left_cut_points :
    LeftCutPoint 2 2 1 3 (-1) 121060820 1 1 (-1) 1 1 1 3089 171 110 200577607539 103930692361
      71718384119 34605610 26263739 22522713 4118 2059 (-295) 344 ∧
    LeftCutPoint 2 4 1 2 1 161414430 1 (-1) (-1) 1 1 1 2057 2059 441 131451880633 138574307363
      47001855546 34605615 38916608 33373303 8236 2059 (-295) 344 ∧
    LeftCutPoint 3 3 1 2 1 80707215 2 1 (-1) 1 1 (-1) 5834 2515 2037 133718395649 101583471676
      70098655315 34605611 1436998 1232311 6177 2059 (-295) 344 ∧
    LeftCutPoint 4 8 1 3 1 242121644 1 (-1) 1 1 1 1 4005 7923 1652 363434678847 493988727389
      308828683211 24202083 16140322 9680161 11520 1440 481 (-802) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [LeftCutPoint, junctionMat, junction, Mat.mul, Mat.tr, Mat.det]

/-- One integer point in each open right cell `(2, 4)`, `(3, 3)`, `(4, 8)`. -/
theorem right_cut_points :
    RightCutPoint 2 4 1 2 1 2 1 (-1) 1 1 1 1 290989855279 629758389041 236421679104 2403 3601 1802
      10084198 22697854 5672099 600 1 (-4) ∧
    RightCutPoint 3 3 3 1 1 3 1 1 (-1) 1 1 (-1) 155038519199 231445888021 123450619546 5762 3604
      2883 33642012 20050754 16715921 6005 2802 (-3361) ∧
    RightCutPoint 4 8 2 1 1 4 1 (-1) 1 1 1 1 419717853595 695181710045 376436088458 6401 5763 3841
      14126283 16151529 5654044 1681 279 (-797) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [RightCutPoint, junctionMat, junction, Mat.mul, Mat.tr, Mat.det]

end ZarembaSeven
