import Mathlib
import HadwigerNelsonSeven.ListCertCore

set_option autoImplicit false

/-!
# The circle-parity law and the off-circle core of a list certificate

`cube_neg_of_unit`: two points of the unit circle at distance one have opposite cubes in complex
coordinates (`w = v (1/2 + i s)` with `s ^ 2 = 3/4`, and `(1/2 + i s) ^ 3 = -1`). So the side of
the cube (the open upper half-plane with the positive real axis) flips on every unit pair of the
circle (`circleSide_ne`): the unit-distance graph of the circle is bipartite.

`exists_circlePair_colouring`: a finite set whose points off the unit circle carry a proper
4-colouring has a proper 6-colouring with its points on the unit circle inside any pair `{a, b}`.

`not_fourColourable_offCircle_of_listCert`: in a certificate of `ListCert T0` for a triple `T0`, the
points off the unit circle carry no proper 4-colouring (`exists_offCore_of_listCert`).

`col_ne_of_norm_sqrt_three`: in a proper colouring with the unit circle inside `{a, b}`, every point
at distance `√3` from the centre avoids `a` and `b`.
-/

namespace HadwigerNelsonSeven

/-- Real part of the cube of `v 0 + i v 1`. -/
def cubeRe (v : Plane) : ℝ := v 0 ^ 3 - 3 * v 0 * v 1 ^ 2

/-- Imaginary part of the cube of `v 0 + i v 1`. -/
def cubeIm (v : Plane) : ℝ := 3 * v 0 ^ 2 * v 1 - v 1 ^ 3

/-- The upper side of the real plane: `0 < y`, or `y = 0` and `0 < x`. -/
def upperSide (x y : ℝ) : Prop := 0 < y ∨ (y = 0 ∧ 0 < x)

/-- The side of a point: the side of its cube. -/
def circleSide (v : Plane) : Prop := upperSide (cubeRe v) (cubeIm v)

/-- Negation off the origin exchanges the two sides. -/
theorem upperSide_neg_iff {x y : ℝ} (h : x ^ 2 + y ^ 2 ≠ 0) :
    upperSide (-x) (-y) ↔ ¬ upperSide x y := by
  unfold upperSide
  constructor
  · rintro (hy | ⟨hy, hx⟩) (hy' | ⟨hy', hx'⟩) <;> linarith
  · intro hn
    rcases lt_trichotomy y 0 with hy | hy | hy
    · exact Or.inl (by linarith)
    · rcases lt_trichotomy x 0 with hx | hx | hx
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact (h (by rw [hx, hy]; norm_num)).elim
      · exact (hn (Or.inr ⟨hy, hx⟩)).elim
    · exact (hn (Or.inl hy)).elim

/-- The cube has the cubed squared modulus. -/
theorem cube_sq_add_sq (v : Plane) :
    cubeRe v ^ 2 + cubeIm v ^ 2 = (v 0 ^ 2 + v 1 ^ 2) ^ 3 := by
  unfold cubeRe cubeIm
  ring

/-- Coordinates of a point of norm `r`. -/
theorem sq_add_sq_of_norm {v : Plane} {r : ℝ} (hv : ‖v‖ = r) : v 0 ^ 2 + v 1 ^ 2 = r ^ 2 := by
  have h := dist_sq v 0
  rw [dist_zero_right, hv] at h
  simpa using h.symm

/-- **Algebraic core.** With `s ^ 2 = 3 / 4`, multiplication by `1/2 + i s` negates cubes. -/
theorem cube_rot (a b s : ℝ) (hs : s ^ 2 = 3 / 4) :
    (a / 2 - s * b) ^ 3 - 3 * (a / 2 - s * b) * (b / 2 + s * a) ^ 2 = -(a ^ 3 - 3 * a * b ^ 2) ∧
      3 * (a / 2 - s * b) ^ 2 * (b / 2 + s * a) - (b / 2 + s * a) ^ 3 =
        -(3 * a ^ 2 * b - b ^ 3) := by
  constructor
  · linear_combination (-3 / 2 * (a ^ 3 - 3 * a * b ^ 2) + s * (3 * a ^ 2 * b - b ^ 3)) * hs
  · linear_combination (-3 / 2 * (3 * a ^ 2 * b - b ^ 3) - s * (a ^ 3 - 3 * a * b ^ 2)) * hs

/-- **The circle-parity law.** Two unit vectors at distance one have opposite cubes. -/
theorem cube_neg_of_unit {v w : Plane} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : dist v w = 1) :
    cubeRe w = -cubeRe v ∧ cubeIm w = -cubeIm v := by
  have h1 := sq_add_sq_of_norm hv
  have h2 := sq_add_sq_of_norm hw
  have h3 := dist_sq v w
  rw [hvw] at h3
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = v 0 * w 1 - v 1 * w 0 := ⟨_, rfl⟩
  have hp : v 0 * w 0 + v 1 * w 1 = 1 / 2 := by linear_combination (h1 + h2 + h3) / 2
  have hs : s ^ 2 = 3 / 4 := by
    rw [hsdef]
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * h1 + h2 - (v 0 * w 0 + v 1 * w 1 + 1 / 2) * hp
  have hc : w 0 = v 0 / 2 - s * v 1 := by
    rw [hsdef]
    linear_combination (-w 0) * h1 + v 0 * hp
  have hd : w 1 = v 1 / 2 + s * v 0 := by
    rw [hsdef]
    linear_combination (-w 1) * h1 + v 1 * hp
  have key := cube_rot (v 0) (v 1) s hs
  unfold cubeRe cubeIm
  rw [hc, hd]
  exact ⟨by linear_combination key.1, by linear_combination key.2⟩

/-- **The side law on the unit circle.** The side flips on every unit pair of the circle. -/
theorem circleSide_ne {v w : Plane} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : dist v w = 1) :
    circleSide w ↔ ¬ circleSide v := by
  obtain ⟨hre, him⟩ := cube_neg_of_unit hv hw hvw
  have hne : cubeRe v ^ 2 + cubeIm v ^ 2 ≠ 0 := by
    rw [cube_sq_add_sq, sq_add_sq_of_norm hv]
    norm_num
  unfold circleSide
  rw [hre, him]
  exact upperSide_neg_iff hne

/-- The unit-distance graph of the unit circle is bipartite. -/
theorem exists_circle_twoColouring :
    ∃ s : Plane → Bool, ∀ v w : Plane, ‖v‖ = 1 → ‖w‖ = 1 → dist v w = 1 → s v ≠ s w := by
  classical
  refine ⟨fun v => if circleSide v then true else false, fun v w hv hw hvw h => ?_⟩
  have hside := circleSide_ne hv hw hvw
  by_cases hs : circleSide v
  · have hs' : ¬ circleSide w := fun h' => (hside.1 h') hs
    simp [hs, hs'] at h
  · have hs' : circleSide w := hside.2 hs
    simp [hs, hs'] at h

/-- **The construction law on a finite set.** Off-circle 4-colouring plus the side law gives a
proper 6-colouring with the unit circle inside `{a, b}`. -/
theorem exists_circlePair_colouring {a b : Fin 6} (hab : a ≠ b) {V : Finset Plane}
    (h4 : ∃ col : Plane → Fin 4, ∀ v ∈ V, ∀ w ∈ V, ‖v‖ ≠ 1 → ‖w‖ ≠ 1 → dist v w = 1 →
      col v ≠ col w) :
    ∃ col : Plane → Fin 6, (∀ v ∈ V, ∀ w ∈ V, dist v w = 1 → col v ≠ col w) ∧
      ∀ v : Plane, ‖v‖ = 1 → col v = a ∨ col v = b := by
  classical
  obtain ⟨col, hcol⟩ := h4
  obtain ⟨U, hUdef⟩ : ∃ U : Finset (Fin 6), U = ({a, b} : Finset (Fin 6))ᶜ := ⟨_, rfl⟩
  have hU : U.card = 4 := by
    rw [hUdef, Finset.card_compl, Finset.card_pair hab, Fintype.card_fin]
  obtain ⟨e, -⟩ : ∃ e : Fin 4 ≃o {x // x ∈ U}, e = U.orderIsoOfFin hU := ⟨_, rfl⟩
  have hmem : ∀ y ∈ U, y ≠ a ∧ y ≠ b := by
    intro y hy
    rw [hUdef, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact hy
  have hψU : ∀ i, (e i).1 ≠ a ∧ (e i).1 ≠ b := fun i => hmem _ (e i).2
  refine ⟨fun x => if ‖x‖ = 1 then (if circleSide x then a else b) else (e (col x)).1, ?_, ?_⟩
  · intro v hv w hw hvw
    dsimp only
    by_cases hv1 : ‖v‖ = 1
    · by_cases hw1 : ‖w‖ = 1
      · have hside := circleSide_ne hv1 hw1 hvw
        rw [if_pos hv1, if_pos hw1]
        by_cases hs : circleSide v
        · have hs' : ¬ circleSide w := fun h' => (hside.1 h') hs
          rw [if_pos hs, if_neg hs']
          exact hab
        · have hs' : circleSide w := hside.2 hs
          rw [if_neg hs, if_pos hs']
          exact hab.symm
      · rw [if_pos hv1, if_neg hw1]
        split_ifs
        · exact fun h => (hψU (col w)).1 h.symm
        · exact fun h => (hψU (col w)).2 h.symm
    · by_cases hw1 : ‖w‖ = 1
      · rw [if_neg hv1, if_pos hw1]
        split_ifs
        · exact (hψU (col v)).1
        · exact (hψU (col v)).2
      · rw [if_neg hv1, if_neg hw1]
        exact fun h => hcol v hv w hw hv1 hw1 hvw (e.injective (Subtype.ext h))
  · intro v hv1
    dsimp only
    rw [if_pos hv1]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **The off-circle core of a certificate.** In a certificate of `ListCert T0` for a triple `T0`
the points off the unit circle carry no proper 4-colouring. -/
theorem not_fourColourable_offCircle_of_listCert {T0 : Finset (Fin 6)} (hT0 : T0.card = 3)
    {V : Finset Plane}
    (hV : ∀ col : Plane → Fin 6, (∀ v ∈ V, ∀ w ∈ V, dist v w = 1 → col v ≠ col w) →
      ∃ v ∈ V, ‖v‖ = 1 ∧ col v ∉ T0) :
    ¬ ∃ col : Plane → Fin 4, ∀ v ∈ V, ∀ w ∈ V, ‖v‖ ≠ 1 → ‖w‖ ≠ 1 → dist v w = 1 →
      col v ≠ col w := by
  intro h4
  obtain ⟨a, b, c, hab, -, -, rfl⟩ := Finset.card_eq_three.1 hT0
  obtain ⟨col, hcol, hcirc⟩ := exists_circlePair_colouring hab h4
  obtain ⟨v, -, hv1, hvT⟩ := hV col hcol
  rcases hcirc v hv1 with h | h <;> simp [h] at hvT

/-- **Every certificate has a five-chromatic core off the unit circle.** -/
theorem exists_offCore_of_listCert {T0 : Finset (Fin 6)} (hT0 : T0.card = 3) (h : ListCert T0) :
    ∃ W : Finset Plane, (∀ w ∈ W, ‖w‖ ≠ 1) ∧
      ¬ ∃ col : Plane → Fin 4, ∀ v ∈ W, ∀ w ∈ W, dist v w = 1 → col v ≠ col w := by
  classical
  obtain ⟨V, hV⟩ := h
  refine ⟨V.filter fun v => ‖v‖ ≠ 1, fun w hw => (Finset.mem_filter.1 hw).2, ?_⟩
  rintro ⟨col, hcol⟩
  refine not_fourColourable_offCircle_of_listCert hT0 hV ⟨col, fun v hv w hw hv1 hw1 hvw => ?_⟩
  exact hcol v (Finset.mem_filter.2 ⟨hv, hv1⟩) w (Finset.mem_filter.2 ⟨hw, hw1⟩) hvw

/-- **The ring of radius `√3`.** A point at distance `√3` from the centre has two unit neighbours
on the unit circle at distance one from each other. -/
theorem exists_unitPair_of_norm_sqrt_three {x : Plane} (hx : ‖x‖ = Real.sqrt 3) :
    ∃ p q : Plane, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ dist p q = 1 ∧ dist x p = 1 ∧ dist x q = 1 := by
  have hx2 : x 0 ^ 2 + x 1 ^ 2 = 3 := by
    rw [sq_add_sq_of_norm hx, Real.sq_sqrt (by norm_num)]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, 12 * u ^ 2 = 1 :=
    ⟨Real.sqrt 3 / 6, by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num⟩
  have hnorm : ∀ z : Plane, z 0 ^ 2 + z 1 ^ 2 = 1 → ‖z‖ = 1 := by
    intro z hz
    have h := sq_add_sq_of_norm (v := z) rfl
    exact eq_one_of_sq_eq_one (norm_nonneg z) (h.symm.trans hz)
  have hdist : ∀ y z : Plane, (y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2 = 1 → dist y z = 1 := by
    intro y z hyz
    exact eq_one_of_sq_eq_one dist_nonneg ((dist_sq y z).trans hyz)
  refine ⟨!₂[x 0 / 2 - u * x 1, x 1 / 2 + u * x 0], !₂[x 0 / 2 + u * x 1, x 1 / 2 - u * x 0],
    hnorm _ ?_, hnorm _ ?_, hdist _ _ ?_, hdist _ _ ?_, hdist _ _ ?_⟩ <;> simp
  · linear_combination (1 / 4 + u ^ 2) * hx2 + hu / 4
  · linear_combination (1 / 4 + u ^ 2) * hx2 + hu / 4
  · linear_combination 4 * u ^ 2 * hx2 + hu
  · linear_combination (1 / 4 + u ^ 2) * hx2 + hu / 4
  · linear_combination (1 / 4 + u ^ 2) * hx2 + hu / 4

/-- **The `√3` law of a two-coloured circle.** In a proper colouring with the unit circle inside
`{a, b}`, every point at distance `√3` from the centre avoids `a` and `b`. -/
theorem col_ne_of_norm_sqrt_three {k : ℕ} {col : Plane → Fin k} (hcol : IsProperColouring col)
    {a b : Fin k} (hC : ∀ v : Plane, ‖v‖ = 1 → col v = a ∨ col v = b) {x : Plane}
    (hx : ‖x‖ = Real.sqrt 3) : col x ≠ a ∧ col x ≠ b := by
  obtain ⟨p, q, hp, hq, hpq, hxp, hxq⟩ := exists_unitPair_of_norm_sqrt_three hx
  have hne := hcol p q hpq
  have hxp' := hcol x p hxp
  have hxq' := hcol x q hxq
  rcases hC p hp with h1 | h1 <;> rcases hC q hq with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact ⟨fun h => hxp' (h.trans h1.symm), fun h => hxq' (h.trans h2.symm)⟩
  · exact ⟨fun h => hxq' (h.trans h2.symm), fun h => hxp' (h.trans h1.symm)⟩
  · exact absurd (h1.trans h2.symm) hne

end HadwigerNelsonSeven
