import Mathlib
import HadwigerNelsonSeven.ListCertCircle

set_option autoImplicit false

/-!
# Chords of the unit circle under two-colourings of the circle

`eq_add_of_chord`: a point `x ≠ 0` at distance one from two distinct points `p`, `q` of the unit
circle is their sum `p + q`, and `‖p + q‖ ^ 2 = 2 + 2 ⟪p, q⟫` (`norm_add_sq_of_unit`): the
punctured open disc of radius two is the symmetric square of the circle.

`IsCircleTwoColouring col a b`: `col` is proper on the unit pairs of the unit circle and takes the
values `a`, `b` there. With `t = ⟪p, q⟫` the chord `{p, q}` falls in one of three classes:
* `t ∈ {-1, 1/2}`, that is `‖p + q‖ ^ 2 ∈ {0, 3}`: every circle two-colouring separates `p` and `q`
  (`col_ne_of_inner_neg_one`, `dist_eq_one_of_inner_half`).
* `t ∈ {1, -1/2}`, that is `‖p + q‖ ^ 2 ∈ {4, 1}`: every circle two-colouring joins them
  (`eq_of_inner_eq_one`, `col_eq_of_inner_neg_half`).
* otherwise the imaginary part of `q ^ 3 * conj (p ^ 3)` is `s (4 t ^ 2 - 1) ≠ 0`
  (`chord_im_eq_of_unit`, `chord_im_ne`), and the two side colourings anchored at `p` and at `q`
  (`anchoredSide`) disagree on the pair, so both cases occur (`exists_circleTwoColouring_eq_ne`).

`forall_col_ne_iff`: the circle alone forces the chord point `p + q` off `{a, b}` exactly when
`‖p + q‖ ^ 2 ∈ {0, 3}`. `exists_circleTwoColouring_of_chord`: for a point at distance
`r ∈ (0, 2) \ {1, √3}` from the centre the colours of its two neighbours on the circle are
independent.

`exists_forced_of_chain`: in a chain of points of the circle whose ends have different colours some
chord point avoids both colours of the circle.

`circleThree_of_halfNeighbour`: the circle is not inside `{a, b}` once the `a`-neighbourhood of
every circle two-colouring contains a finite set with no proper 5-colouring.
-/

namespace HadwigerNelsonSeven

/-- A two-colouring of the unit circle inside `{a, b}`: proper on the unit pairs of the circle. -/
def IsCircleTwoColouring {k : ℕ} (col : Plane → Fin k) (a b : Fin k) : Prop :=
  (∀ v w : Plane, ‖v‖ = 1 → ‖w‖ = 1 → dist v w = 1 → col v ≠ col w) ∧
    ∀ v : Plane, ‖v‖ = 1 → col v = a ∨ col v = b

/-- Three colours of a two-colouring: two steps return. -/
theorem chord_eq_of_ne_ne {k : ℕ} {a b x y z : Fin k} (hx : x = a ∨ x = b) (hy : y = a ∨ y = b)
    (hz : z = a ∨ z = b) (hxy : x ≠ y) (hyz : y ≠ z) : x = z := by
  rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;> rcases hz with h3 | h3 <;> simp_all

/-- **The norm of a chord sum.** -/
theorem norm_add_sq_of_unit {p q : Plane} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖p + q‖ ^ 2 = 2 + 2 * (p 0 * q 0 + p 1 * q 1) := by
  have h := sq_add_sq_of_norm (v := p + q) rfl
  have h1 := sq_add_sq_of_norm hp
  have h2 := sq_add_sq_of_norm hq
  simp only [PiLp.add_apply] at h
  linear_combination -h + h1 + h2

/-- **The sum law of a chord.** A point `x ≠ 0` at distance one from two distinct points of the
unit circle is their sum. -/
theorem eq_add_of_chord {p q x : Plane} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) (hx : x ≠ 0)
    (hxp : dist x p = 1) (hxq : dist x q = 1) : x = p + q := by
  have h1 := sq_add_sq_of_norm hp
  have h2 := sq_add_sq_of_norm hq
  have hN := sq_add_sq_of_norm (v := x) rfl
  have h3 := dist_sq x p
  have h4 := dist_sq x q
  rw [hxp] at h3
  rw [hxq] at h4
  have e1 : x 0 * p 0 + x 1 * p 1 = (x 0 ^ 2 + x 1 ^ 2) / 2 := by
    linear_combination (h3 + h1) / 2
  have e2 : x 0 * q 0 + x 1 * q 1 = (x 0 ^ 2 + x 1 ^ 2) / 2 := by
    linear_combination (h4 + h2) / 2
  have hN0 : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
    rw [hN]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have hd : p 0 - q 0 ≠ 0 ∨ p 1 - q 1 ≠ 0 := by
    by_contra h
    have h0 : p 0 - q 0 = 0 := by
      by_contra h0
      exact h (Or.inl h0)
    have h0' : p 1 - q 1 = 0 := by
      by_contra h0'
      exact h (Or.inr h0')
    apply hpq
    have hd2 : dist p q ^ 2 = 0 := by
      rw [dist_sq, h0, h0']
      norm_num
    exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hd2)
  have hc : x 0 * (p 1 + q 1) - x 1 * (p 0 + q 0) = 0 := by
    rcases hd with hd | hd
    · have hm : (x 0 * (p 1 + q 1) - x 1 * (p 0 + q 0)) * (p 0 - q 0) = 0 := by
        linear_combination (p 1 + q 1) * (e1 - e2) - x 1 * (h1 - h2)
      exact (mul_eq_zero.1 hm).resolve_right hd
    · have hm : (x 0 * (p 1 + q 1) - x 1 * (p 0 + q 0)) * (p 1 - q 1) = 0 := by
        linear_combination -(p 0 + q 0) * (e1 - e2) + x 0 * (h1 - h2)
      exact (mul_eq_zero.1 hm).resolve_right hd
  have hxm : x 0 * (p 0 + q 0) + x 1 * (p 1 + q 1) = x 0 ^ 2 + x 1 ^ 2 := by
    linear_combination e1 + e2
  have lag : (x 0 * (p 0 + q 0) + x 1 * (p 1 + q 1)) ^ 2 +
      (x 0 * (p 1 + q 1) - x 1 * (p 0 + q 0)) ^ 2 =
      (x 0 ^ 2 + x 1 ^ 2) * ((p 0 + q 0) ^ 2 + (p 1 + q 1) ^ 2) := by ring
  have hm : (x 0 ^ 2 + x 1 ^ 2) * ((p 0 + q 0) ^ 2 + (p 1 + q 1) ^ 2 - (x 0 ^ 2 + x 1 ^ 2)) =
      0 := by
    linear_combination -lag + (x 0 * (p 0 + q 0) + x 1 * (p 1 + q 1) + (x 0 ^ 2 + x 1 ^ 2)) * hxm +
      (x 0 * (p 1 + q 1) - x 1 * (p 0 + q 0)) * hc
  have hM := sub_eq_zero.1 ((mul_eq_zero.1 hm).resolve_left hN0)
  have hsq : dist x (p + q) ^ 2 = 0 := by
    rw [dist_sq]
    simp only [PiLp.add_apply]
    linear_combination hM - 2 * hxm
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsq)

/-- **The cube law of a chord, real part.** `Re (q ^ 3 * conj (p ^ 3)) = t ^ 3 - 3 t s ^ 2`. -/
theorem chord_re_eq (p q : Plane) :
    cubeRe q * cubeRe p + cubeIm q * cubeIm p =
      (p 0 * q 0 + p 1 * q 1) ^ 3 - 3 * (p 0 * q 0 + p 1 * q 1) * (p 0 * q 1 - p 1 * q 0) ^ 2 := by
  unfold cubeRe cubeIm
  ring

/-- **The cube law of a chord, imaginary part.** `Im (q ^ 3 * conj (p ^ 3)) = 3 t ^ 2 s - s ^ 3`. -/
theorem chord_im_eq (p q : Plane) :
    cubeIm q * cubeRe p - cubeRe q * cubeIm p =
      3 * (p 0 * q 0 + p 1 * q 1) ^ 2 * (p 0 * q 1 - p 1 * q 0) - (p 0 * q 1 - p 1 * q 0) ^ 3 := by
  unfold cubeRe cubeIm
  ring

/-- Lagrange's identity on the circle: `t ^ 2 + s ^ 2 = 1`. -/
theorem chord_lagrange {p q : Plane} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    (p 0 * q 0 + p 1 * q 1) ^ 2 + (p 0 * q 1 - p 1 * q 0) ^ 2 = 1 := by
  have h1 := sq_add_sq_of_norm hp
  have h2 := sq_add_sq_of_norm hq
  linear_combination (p 0 ^ 2 + p 1 ^ 2) * h2 + h1

/-- **Chebyshev form of the cube law.** On the circle
`Re (q ^ 3 * conj (p ^ 3)) = 4 t ^ 3 - 3 t`. -/
theorem chord_re_eq_of_unit {p q : Plane} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    cubeRe q * cubeRe p + cubeIm q * cubeIm p =
      4 * (p 0 * q 0 + p 1 * q 1) ^ 3 - 3 * (p 0 * q 0 + p 1 * q 1) := by
  rw [chord_re_eq]
  linear_combination (-3 * (p 0 * q 0 + p 1 * q 1)) * chord_lagrange hp hq

/-- On the circle `Im (q ^ 3 * conj (p ^ 3)) = s (4 t ^ 2 - 1)`. -/
theorem chord_im_eq_of_unit {p q : Plane} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    cubeIm q * cubeRe p - cubeRe q * cubeIm p =
      (p 0 * q 1 - p 1 * q 0) * (4 * (p 0 * q 0 + p 1 * q 1) ^ 2 - 1) := by
  rw [chord_im_eq]
  linear_combination (-(p 0 * q 1 - p 1 * q 0)) * chord_lagrange hp hq

/-- Off the four special values of `t` the cube ratio of a chord is not real. -/
theorem chord_im_ne {p q : Plane} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (h1 : p 0 * q 0 + p 1 * q 1 ≠ 1) (h2 : p 0 * q 0 + p 1 * q 1 ≠ -1)
    (h3 : p 0 * q 0 + p 1 * q 1 ≠ 1 / 2) (h4 : p 0 * q 0 + p 1 * q 1 ≠ -1 / 2) :
    cubeIm q * cubeRe p - cubeRe q * cubeIm p ≠ 0 := by
  rw [chord_im_eq_of_unit hp hq]
  have lag := chord_lagrange hp hq
  refine mul_ne_zero (fun h0 => ?_) (fun h0 => ?_)
  · rw [h0] at lag
    have hf : (p 0 * q 0 + p 1 * q 1 - 1) * (p 0 * q 0 + p 1 * q 1 + 1) = 0 := by
      linear_combination lag
    rcases mul_eq_zero.1 hf with h | h
    · exact h1 (by linarith)
    · exact h2 (by linarith)
  · have hf : (2 * (p 0 * q 0 + p 1 * q 1) - 1) * (2 * (p 0 * q 0 + p 1 * q 1) + 1) = 0 := by
      linear_combination h0
    rcases mul_eq_zero.1 hf with h | h
    · exact h3 (by linarith)
    · exact h4 (by linarith)

/-- The side of `v ^ 3 * (w0 + i w1)`: the side colouring anchored by `w`. -/
def anchoredSide (w0 w1 : ℝ) (v : Plane) : Prop :=
  upperSide (cubeRe v * w0 - cubeIm v * w1) (cubeRe v * w1 + cubeIm v * w0)

/-- **Every anchored side flips on the unit pairs of the circle.** -/
theorem anchoredSide_flip {w0 w1 : ℝ} (hw : w0 ^ 2 + w1 ^ 2 ≠ 0) {v v' : Plane} (hv : ‖v‖ = 1)
    (hv' : ‖v'‖ = 1) (h : dist v v' = 1) : anchoredSide w0 w1 v' ↔ ¬ anchoredSide w0 w1 v := by
  obtain ⟨hre, him⟩ := cube_neg_of_unit hv hv' h
  unfold anchoredSide
  rw [hre, him]
  have hne : (cubeRe v * w0 - cubeIm v * w1) ^ 2 + (cubeRe v * w1 + cubeIm v * w0) ^ 2 ≠ 0 := by
    have he : (cubeRe v * w0 - cubeIm v * w1) ^ 2 + (cubeRe v * w1 + cubeIm v * w0) ^ 2 =
        (cubeRe v ^ 2 + cubeIm v ^ 2) * (w0 ^ 2 + w1 ^ 2) := by ring
    rw [he, cube_sq_add_sq, sq_add_sq_of_norm hv]
    simpa using hw
  have e1 : -cubeRe v * w0 - -cubeIm v * w1 = -(cubeRe v * w0 - cubeIm v * w1) := by ring
  have e2 : -cubeRe v * w1 + -cubeIm v * w0 = -(cubeRe v * w1 + cubeIm v * w0) := by ring
  rw [e1, e2]
  exact upperSide_neg_iff hne

/-- The side anchored at `p` contains `p`. -/
theorem anchoredSide_self {p : Plane} (hp : ‖p‖ = 1) : anchoredSide (cubeRe p) (-cubeIm p) p := by
  have h := cube_sq_add_sq p
  rw [sq_add_sq_of_norm hp] at h
  unfold anchoredSide upperSide
  refine Or.inr ⟨by ring, ?_⟩
  nlinarith [h]

/-- **The two anchors disagree on a chord with a non-real cube ratio.** -/
theorem anchoredSide_swap {p q : Plane} (him : cubeIm q * cubeRe p - cubeRe q * cubeIm p ≠ 0) :
    anchoredSide (cubeRe p) (-cubeIm p) q ↔ ¬ anchoredSide (cubeRe q) (-cubeIm q) p := by
  unfold anchoredSide upperSide
  have hB : cubeRe q * -cubeIm p + cubeIm q * cubeRe p =
      cubeIm q * cubeRe p - cubeRe q * cubeIm p := by ring
  have hB' : cubeRe p * -cubeIm q + cubeIm p * cubeRe q =
      -(cubeIm q * cubeRe p - cubeRe q * cubeIm p) := by ring
  rw [hB, hB']
  rcases lt_or_gt_of_ne him with h | h
  · constructor
    · rintro (h1 | ⟨h1, -⟩) <;> linarith
    · intro hn
      exact absurd (Or.inl (by linarith)) hn
  · constructor
    · rintro - (h2 | ⟨h2, -⟩) <;> linarith
    · intro _
      exact Or.inl h

/-- **A flipping side gives a circle two-colouring.** -/
theorem isCircleTwoColouring_of_flip {k : ℕ} {a b : Fin k} (hab : a ≠ b) {S : Plane → Prop}
    (hS : ∀ v w : Plane, ‖v‖ = 1 → ‖w‖ = 1 → dist v w = 1 → (S w ↔ ¬ S v)) (p : Plane) :
    ∃ col : Plane → Fin k, IsCircleTwoColouring col a b ∧ col p = a ∧
      ∀ q : Plane, (col q = a ↔ (S q ↔ S p)) := by
  classical
  refine ⟨fun v => if (S v ↔ S p) then a else b, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v w hv hw hvw
    have h := hS v w hv hw hvw
    dsimp only
    by_cases h1 : (S v ↔ S p)
    · have h2 : ¬ (S w ↔ S p) := by tauto
      rw [if_pos h1, if_neg h2]
      exact hab
    · have h2 : (S w ↔ S p) := by tauto
      rw [if_neg h1, if_pos h2]
      exact hab.symm
  · intro v _
    dsimp only
    by_cases h1 : (S v ↔ S p)
    · exact Or.inl (if_pos h1)
    · exact Or.inr (if_neg h1)
  · dsimp only
    exact if_pos Iff.rfl
  · intro q
    dsimp only
    by_cases h1 : (S q ↔ S p)
    · rw [if_pos h1]
      exact ⟨fun _ => h1, fun _ => rfl⟩
    · rw [if_neg h1]
      exact ⟨fun h => absurd h hab.symm, fun h => absurd h h1⟩

/-- **Independence of a chord with a non-real cube ratio.** Both a circle two-colouring joining
`p`, `q` and one separating them exist. -/
theorem exists_circleTwoColouring_eq_ne {k : ℕ} {a b : Fin k} (hab : a ≠ b) {p q : Plane}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (him : cubeIm q * cubeRe p - cubeRe q * cubeIm p ≠ 0) :
    (∃ col : Plane → Fin k, IsCircleTwoColouring col a b ∧ col p = a ∧ col q = a) ∧
      ∃ col : Plane → Fin k, IsCircleTwoColouring col a b ∧ col p = a ∧ col q = b := by
  have hwP : cubeRe p ^ 2 + (-cubeIm p) ^ 2 ≠ 0 := by
    rw [neg_sq, cube_sq_add_sq, sq_add_sq_of_norm hp]
    norm_num
  have hwQ : cubeRe q ^ 2 + (-cubeIm q) ^ 2 ≠ 0 := by
    rw [neg_sq, cube_sq_add_sq, sq_add_sq_of_norm hq]
    norm_num
  obtain ⟨colP, hP, hPp, hPq⟩ := isCircleTwoColouring_of_flip hab
    (fun v w hv hw hvw => anchoredSide_flip hwP hv hw hvw) p
  obtain ⟨colQ, hQ, hQp, hQq⟩ := isCircleTwoColouring_of_flip hab
    (fun v w hv hw hvw => anchoredSide_flip hwQ hv hw hvw) p
  have hSP := anchoredSide_self hp
  have hSQ := anchoredSide_self hq
  have key := anchoredSide_swap him
  have other : ∀ (col : Plane → Fin k), IsCircleTwoColouring col a b → col q ≠ a → col q = b :=
    fun col hcol hne => (hcol.2 q hq).resolve_left hne
  by_cases h : anchoredSide (cubeRe p) (-cubeIm p) q
  · refine ⟨⟨colP, hP, hPp, (hPq q).2 ⟨fun _ => hSP, fun _ => h⟩⟩, colQ, hQ, hQp, ?_⟩
    refine other colQ hQ fun h' => ?_
    exact key.1 h (((hQq q).1 h').1 hSQ)
  · have hp' : anchoredSide (cubeRe q) (-cubeIm q) p := not_not.1 fun hn => h (key.2 hn)
    refine ⟨⟨colQ, hQ, hQp, (hQq q).2 ⟨fun _ => hp', fun _ => hSQ⟩⟩, colP, hP, hPp, ?_⟩
    refine other colP hP fun h' => ?_
    exact h (((hPq q).1 h').2 hSP)

/-- A circle two-colouring exists. -/
theorem exists_isCircleTwoColouring {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    ∃ col : Plane → Fin k, IsCircleTwoColouring col a b := by
  obtain ⟨col, hcol, -⟩ := isCircleTwoColouring_of_flip hab
    (fun v w hv hw hvw => circleSide_ne hv hw hvw) 0
  exact ⟨col, hcol⟩

/-- `t = 1/2`: the chord is a unit pair. -/
theorem dist_eq_one_of_inner_half {p q : Plane} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (ht : p 0 * q 0 + p 1 * q 1 = 1 / 2) : dist p q = 1 := by
  have h1 := sq_add_sq_of_norm hp
  have h2 := sq_add_sq_of_norm hq
  refine eq_one_of_sq_eq_one dist_nonneg ?_
  rw [dist_sq]
  linear_combination h1 + h2 - 2 * ht

/-- `t = 1`: the chord is a point. -/
theorem eq_of_inner_eq_one {p q : Plane} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (ht : p 0 * q 0 + p 1 * q 1 = 1) : p = q := by
  have h1 := sq_add_sq_of_norm hp
  have h2 := sq_add_sq_of_norm hq
  have hd : dist p q ^ 2 = 0 := by
    rw [dist_sq]
    linear_combination h1 + h2 - 2 * ht
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hd)

/-- `t = -1/2`: every circle two-colouring joins the chord (through `p + q`). -/
theorem col_eq_of_inner_neg_half {k : ℕ} {col : Plane → Fin k} {a b : Fin k}
    (hcol : IsCircleTwoColouring col a b) {p q : Plane} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (ht : p 0 * q 0 + p 1 * q 1 = -1 / 2) : col p = col q := by
  have hm : ‖p + q‖ = 1 := by
    refine eq_one_of_sq_eq_one (norm_nonneg _) ?_
    rw [norm_add_sq_of_unit hp hq, ht]
    norm_num
  have d1 : dist p (p + q) = 1 := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
    exact hq
  have d2 : dist (p + q) q = 1 := by
    rw [dist_eq_norm, add_sub_cancel_right]
    exact hp
  exact chord_eq_of_ne_ne (hcol.2 p hp) (hcol.2 _ hm) (hcol.2 q hq) (hcol.1 _ _ hp hm d1)
    (hcol.1 _ _ hm hq d2)

/-- A point of the circle has a neighbour on the circle. -/
theorem exists_circle_neighbour {p : Plane} (hp : ‖p‖ = 1) :
    ∃ m : Plane, ‖m‖ = 1 ∧ dist p m = 1 := by
  have h1 := sq_add_sq_of_norm hp
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u ^ 2 = 3 / 4 :=
    ⟨Real.sqrt 3 / 2, by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num⟩
  refine ⟨!₂[p 0 / 2 - u * p 1, p 1 / 2 + u * p 0], eq_one_of_sq_eq_one (norm_nonneg _) ?_,
    eq_one_of_sq_eq_one dist_nonneg ?_⟩
  · rw [← sq_add_sq_of_norm (v := !₂[p 0 / 2 - u * p 1, p 1 / 2 + u * p 0]) rfl]
    simp
    linear_combination (1 / 4 + u ^ 2) * h1 + hu
  · rw [dist_sq]
    simp
    linear_combination (1 / 4 + u ^ 2) * h1 + hu

/-- `t = -1`: every circle two-colouring separates antipodes (a path of three unit steps). -/
theorem col_ne_of_inner_neg_one {k : ℕ} {col : Plane → Fin k} {a b : Fin k}
    (hcol : IsCircleTwoColouring col a b) {p q : Plane} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (ht : p 0 * q 0 + p 1 * q 1 = -1) : col p ≠ col q := by
  have hpq : p + q = 0 := by
    have h := norm_add_sq_of_unit hp hq
    rw [ht] at h
    have h0 : ‖p + q‖ ^ 2 = 0 := by rw [h]; norm_num
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)
  have hqp : q = -p := eq_neg_of_add_eq_zero_right hpq
  obtain ⟨m, hm, hpm⟩ := exists_circle_neighbour hp
  have hm' : ‖m - p‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hpm
  have d2 : dist m (m - p) = 1 := by rw [dist_eq_norm, sub_sub_cancel]; exact hp
  have d3 : dist (m - p) q = 1 := by
    rw [dist_eq_norm, hqp, sub_neg_eq_add, sub_add_cancel]
    exact hm
  have e := chord_eq_of_ne_ne (hcol.2 p hp) (hcol.2 m hm) (hcol.2 _ hm') (hcol.1 _ _ hp hm hpm)
    (hcol.1 _ _ hm hm' d2)
  rw [e]
  exact hcol.1 _ _ hm' hq d3

/-- **The circle law of a chord.** Every circle two-colouring separates `p` and `q` exactly when
the chord point `p + q` is the centre or lies on the ring of radius `√3`. -/
theorem forall_col_ne_iff {k : ℕ} {a b : Fin k} (hab : a ≠ b) {p q : Plane} (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1) :
    (∀ col : Plane → Fin k, IsCircleTwoColouring col a b → col p ≠ col q) ↔
      (‖p + q‖ ^ 2 = 0 ∨ ‖p + q‖ ^ 2 = 3) := by
  rw [norm_add_sq_of_unit hp hq]
  constructor
  · intro h
    by_contra hno
    have hm1 : p 0 * q 0 + p 1 * q 1 ≠ -1 := fun e => hno (Or.inl (by rw [e]; norm_num))
    have hh : p 0 * q 0 + p 1 * q 1 ≠ 1 / 2 := fun e => hno (Or.inr (by rw [e]; norm_num))
    obtain ⟨col0, hcol0⟩ := exists_isCircleTwoColouring hab
    by_cases h1 : p 0 * q 0 + p 1 * q 1 = 1
    · exact h col0 hcol0 (by rw [eq_of_inner_eq_one hp hq h1])
    · by_cases h2 : p 0 * q 0 + p 1 * q 1 = -1 / 2
      · exact h col0 hcol0 (col_eq_of_inner_neg_half hcol0 hp hq h2)
      · obtain ⟨⟨col, hcol, hpa, hqa⟩, -⟩ :=
          exists_circleTwoColouring_eq_ne hab hp hq (chord_im_ne hp hq h1 hm1 hh h2)
        exact h col hcol (hpa.trans hqa.symm)
  · rintro (h0 | h3) col hcol
    · exact col_ne_of_inner_neg_one hcol hp hq (by linarith)
    · exact hcol.1 p q hp hq (dist_eq_one_of_inner_half hp hq (by linarith))

/-- **Independence of the two neighbours.** For a point `x` with `0 < ‖x‖ < 2`,
`‖x‖ ∉ {1, √3}` and its two neighbours `p ≠ q` on the circle, the colours of `p` and `q` in circle
two-colourings are independent. -/
theorem exists_circleTwoColouring_of_chord {k : ℕ} {a b : Fin k} (hab : a ≠ b) {p q x : Plane}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) (hxp : dist x p = 1) (hxq : dist x q = 1)
    (hx0 : 0 < ‖x‖) (hx2 : ‖x‖ < 2) (hx1 : ‖x‖ ≠ 1) (hx3 : ‖x‖ ≠ Real.sqrt 3) :
    (∃ col : Plane → Fin k, IsCircleTwoColouring col a b ∧ col p = a ∧ col q = a) ∧
      ∃ col : Plane → Fin k, IsCircleTwoColouring col a b ∧ col p = a ∧ col q = b := by
  have hx := eq_add_of_chord hp hq hpq (norm_pos_iff.1 hx0) hxp hxq
  have hn := norm_add_sq_of_unit hp hq
  rw [← hx] at hn
  refine exists_circleTwoColouring_eq_ne hab hp hq (chord_im_ne hp hq ?_ ?_ ?_ ?_)
  · intro e
    rw [e] at hn
    nlinarith [norm_nonneg x]
  · intro e
    rw [e] at hn
    nlinarith [norm_nonneg x]
  · intro e
    rw [e] at hn
    apply hx3
    rw [← Real.sqrt_sq (norm_nonneg x), hn]
    norm_num
  · intro e
    rw [e] at hn
    apply hx1
    have h1 : ‖x‖ ^ 2 = 1 := by rw [hn]; norm_num
    exact eq_one_of_sq_eq_one (norm_nonneg x) h1

/-- **The parity chain law.** In a proper colouring with the unit circle inside `{a, b}`, a chain
of points of the circle whose ends have different colours has a chord point `p i + p (i + 1)`
avoiding both `a` and `b`. -/
theorem exists_forced_of_chain {k : ℕ} {col : Plane → Fin k} (hcol : IsProperColouring col)
    {a b : Fin k} (hC : ∀ v : Plane, ‖v‖ = 1 → col v = a ∨ col v = b) (p : ℕ → Plane) (n : ℕ)
    (hp : ∀ i ≤ n, ‖p i‖ = 1) (hend : col (p 0) ≠ col (p n)) :
    ∃ i < n, col (p i + p (i + 1)) ≠ a ∧ col (p i + p (i + 1)) ≠ b := by
  have hstep : ∃ i < n, col (p i) ≠ col (p (i + 1)) := by
    by_contra h
    have h' : ∀ i < n, col (p i) = col (p (i + 1)) := fun i hi => by
      by_contra hc
      exact h ⟨i, hi, hc⟩
    have hall : ∀ j ≤ n, col (p 0) = col (p j) := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih => exact (ih (by omega)).trans (h' j (by omega))
    exact hend (hall n le_rfl)
  obtain ⟨i, hi, hne⟩ := hstep
  refine ⟨i, hi, ?_⟩
  have d1 : dist (p i + p (i + 1)) (p i) = 1 := by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact hp (i + 1) (by omega)
  have d2 : dist (p i + p (i + 1)) (p (i + 1)) = 1 := by
    rw [dist_eq_norm, add_sub_cancel_right]
    exact hp i (by omega)
  have c1 := hcol _ _ d1
  have c2 := hcol _ _ d2
  rcases hC (p i) (hp i (by omega)) with e1 | e1 <;>
    rcases hC (p (i + 1)) (hp (i + 1) (by omega)) with e2 | e2
  · exact absurd (e1.trans e2.symm) hne
  · rw [e1] at c1
    rw [e2] at c2
    exact ⟨c1, c2⟩
  · rw [e1] at c1
    rw [e2] at c2
    exact ⟨c2, c1⟩
  · exact absurd (e1.trans e2.symm) hne

/-- **The odd chain law.** If the ends of a chain of points of the circle satisfy
`‖p 0 + p n‖ ^ 2 ∈ {0, 3}`, some chord point of the chain avoids both colours of the circle. -/
theorem exists_forced_of_oddChain {k : ℕ} {col : Plane → Fin k} (hcol : IsProperColouring col)
    {a b : Fin k} (hab : a ≠ b) (hC : ∀ v : Plane, ‖v‖ = 1 → col v = a ∨ col v = b)
    (p : ℕ → Plane) (n : ℕ) (hp : ∀ i ≤ n, ‖p i‖ = 1)
    (hodd : ‖p 0 + p n‖ ^ 2 = 0 ∨ ‖p 0 + p n‖ ^ 2 = 3) :
    ∃ i < n, col (p i + p (i + 1)) ≠ a ∧ col (p i + p (i + 1)) ≠ b :=
  exists_forced_of_chain hcol hC p n hp
    ((forall_col_ne_iff hab (hp 0 (Nat.zero_le n)) (hp n le_rfl)).2 hodd col
      ⟨fun v w _ _ hvw => hcol v w hvw, hC⟩)

/-- **The half-neighbourhood reduction for pairs.** If, for every circle two-colouring, the set
of points at distance one from a point of the circle coloured `a` contains a finite set with no
proper 5-colouring, then no proper 6-colouring of the plane maps the circle into `{a, b}`. -/
theorem circleThree_of_halfNeighbour {a b : Fin 6}
    (h : ∀ col : Plane → Fin 6, IsCircleTwoColouring col a b → ∃ W : Finset Plane,
      (∀ w ∈ W, ∃ p : Plane, ‖p‖ = 1 ∧ col p = a ∧ dist w p = 1) ∧
        ∀ c : Plane → Fin 5, ∃ v ∈ W, ∃ w ∈ W, dist v w = 1 ∧ c v = c w)
    (col : Plane → Fin 6) (hcol : IsProperColouring col) :
    ∃ v : Plane, ‖v‖ = 1 ∧ col v ≠ a ∧ col v ≠ b := by
  by_contra hno
  have hC : ∀ v : Plane, ‖v‖ = 1 → col v = a ∨ col v = b := by
    intro v hv
    by_contra hv'
    exact hno ⟨v, hv, fun e => hv' (Or.inl e), fun e => hv' (Or.inr e)⟩
  obtain ⟨W, hW, hW5⟩ := h col ⟨fun v w _ _ hvw => hcol v w hvw, hC⟩
  have hna : ∀ w ∈ W, col w ≠ a := by
    intro w hw
    obtain ⟨p, -, hpa, hwp⟩ := hW w hw
    rw [← hpa]
    exact hcol w p hwp
  have hz : ∀ x : Plane, ∃ z : Fin 5, col x ≠ a → a.succAbove z = col x := by
    intro x
    by_cases hx : col x = a
    · exact ⟨0, fun h' => absurd hx h'⟩
    · obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hx
      exact ⟨z, fun _ => hz⟩
  choose c hc using hz
  obtain ⟨v, hv, w, hw, hvw, hcvw⟩ := hW5 c
  apply hcol v w hvw
  rw [← hc v (hna v hv), ← hc w (hna w hw), hcvw]

end HadwigerNelsonSeven
