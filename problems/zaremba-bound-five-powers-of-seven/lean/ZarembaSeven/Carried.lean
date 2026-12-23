import ZarembaSeven.Lifts

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The level assembly of a carried fold system.

A carried fold system is a type of names `ι` with a cofactor `s U`, a determinant `ε U`, a
connector `x U` and a production `U = F(X U, x U, Y U)`; its words are produced level by level,
`W (t + 1) U = W t (X U) [[x U, -1], [1, 0]] (W t (Y U))ᵀ`, at the levels `R (t + 1) = 7 R t ²`.
A link `(A, B, n, m) ∈ Λ` says that the forward values of `A` and `B` differ by exactly `n / m`:
`m (s_B a_A - s_A a_B) = n s_A s_B R t`.

`carried_levels`: if the determinants multiply (`ε U = ε (X U) ε (Y U)`), the two halves of every
production carry the same `λ`, the Y-parents of the halves of every production are linked with the
difference `7 s_U / (s_X s_Y) - x_U`, every link carries the same `κ` and is closed under X-parents,
and the denominators of the levels `0` and `1`, the determinants and the links hold at the level
`0`, then every level has the right denominators, determinants and links. This is the induction
of `fold_rel_lift` and `link_lift` over the levels; `carried_levels_witness` shows that its
hypotheses are satisfiable (a one-name self-fold with the connector seven);
`fold_den_level_iff` is the base condition of one production in reversed numerators. -/

/-- A fold multiplies determinants: `det [[x, -1], [1, 0]] = 1`. -/
theorem det_junctionMat (X Y : Mat) (x : ℤ) :
    det (junctionMat X x (-1) Y) = det X * det Y := by
  simp only [junctionMat, junction, mul, tr, det]
  ring

/-- The level assembly of a carried fold system (statement in the module docstring). -/
theorem carried_levels {ι : Type*} (s ε x : ι → ℤ) (X Y : ι → ι) (Λ : Set (ι × ι × ℤ × ℤ))
    (R : ℕ → ℤ) (W : ℕ → ι → Mat) (hR0 : 0 < R 0) (hRs : ∀ t, R (t + 1) = 7 * R t ^ 2)
    (hW : ∀ t U, W (t + 1) U = junctionMat (W t (X U)) (x U) (-1) (W t (Y U)))
    (hs : ∀ U, 0 < s U) (hε : ∀ U, ε U = ε (X U) * ε (Y U))
    (hlam : ∀ U, s (Y U) * ε (Y (X U)) * s (X (X U)) * s (Y (Y U)) =
      s (X U) * ε (Y (Y U)) * s (X (Y U)) * s (Y (X U)))
    (hprod : ∀ U, (Y (X U), Y (Y U), 7 * s U - x U * s (X U) * s (Y U), s (X U) * s (Y U)) ∈ Λ)
    (hkap : ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * s (X B) * ε (X A) * s (Y A) - s A * s (X A) * ε (X B) * s (Y B)) = 0)
    (hclosed : ∀ A B n m, (A, B, n, m) ∈ Λ → (X A, X B, n, m) ∈ Λ)
    (h0q : ∀ U, (W 0 U).q = s U * R 0) (h1q : ∀ U, (W 1 U).q = s U * R 1)
    (h0det : ∀ U, det (W 0 U) = ε U)
    (h0link : ∀ A B n m, (A, B, n, m) ∈ Λ →
      m * (s B * (W 0 A).a - s A * (W 0 B).a) = n * s A * s B * R 0) :
    ∀ t, (∀ U, (W t U).q = s U * R t) ∧ (∀ U, (W (t + 1) U).q = s U * R (t + 1)) ∧
      (∀ U, det (W t U) = ε U) ∧
      (∀ A B n m, (A, B, n, m) ∈ Λ →
        m * (s B * (W t A).a - s A * (W t B).a) = n * s A * s B * R t) := by
  have hRpos : ∀ t, 0 < R t := by
    intro t
    induction t with
    | zero => exact hR0
    | succ t ih => rw [hRs]; positivity
  intro t
  induction t with
  | zero => exact ⟨h0q, h1q, h0det, h0link⟩
  | succ t ih =>
    obtain ⟨hq, hq1, hdet, hlink⟩ := ih
    refine ⟨hq1, fun U => ?_, fun U => ?_, fun A B n m hl => ?_⟩
    · -- denominators two levels up: `fold_rel_lift`
      rw [hW (t + 1) U, hW t (X U), hW t (Y U), hRs (t + 1), hRs t]
      have h₁ := hq1 (X U)
      have h₂ := hq1 (Y U)
      rw [hW t, hRs t] at h₁ h₂
      refine fold_rel_lift _ _ _ _ (x (X U)) (x (Y U)) (x U) (R t) (s (X U)) (s (Y U)) (s U)
        (s (X (X U))) (s (Y (X U))) (s (X (Y U))) (s (Y (Y U))) (hRpos t) (hq _) (hq _) (hq _)
        (hq _) h₁ h₂ (mul_ne_zero (hs _).ne' (hs _).ne') ?_ ?_
      · rw [hdet, hdet]
        linear_combination hlam U
      · have h := hlink _ _ _ _ (hprod U)
        linear_combination h
    · rw [hW t U, det_junctionMat, hdet, hdet]
      exact (hε U).symm
    · -- links one level up: `link_lift`
      have hA := hq1 A
      have hB := hq1 B
      rw [hW t, hRs t] at hA hB
      have hX := hlink _ _ _ _ (hclosed A B n m hl)
      have hk := hkap A B n m hl
      rw [hW t A, hW t B, hRs t]
      refine link_lift _ _ _ _ (x A) (x B) (R t) (s A) (s B) (s (X A)) (s (Y A)) (s (X B))
        (s (Y B)) m (n * s A * s B) (hRpos t) (hq _) (hq _) (hq _) (hq _) hA hB
        (mul_ne_zero (hs _).ne' (hs _).ne') ?_ ?_
      · rw [hdet, hdet]
        linear_combination hk
      · linear_combination s A * s B * hX

/-- The base condition of a production: a fold of two words of the level `R` (`q = s_X R`,
`q = s_Y R`) has the denominator `s 7 R²` iff the reversed values of its halves satisfy
`x s_X s_Y R + b_X s_Y - s_X b_Y = 7 s R`, i.e. `ψ_X - ψ_Y = 7 s / (s_X s_Y) - x`. For
`s_X = s_Y = 4`, `s = 8` this is `b_X - b_Y = (14 - 4 x) R`: the cofactor-eight production of the
2-adic templates needs two words of `4 R` whose reversed numerators differ by `± 2 R`. -/
theorem fold_den_level_iff (X Y : Mat) (x R s sX sY : ℤ) (hR : R ≠ 0) (hX : X.q = sX * R)
    (hY : Y.q = sY * R) :
    (junctionMat X x (-1) Y).q = s * (7 * R ^ 2) ↔
      x * sX * sY * R + X.b * sY - sX * Y.b = 7 * s * R := by
  rw [junctionMat_q, hX, hY]
  constructor
  · intro h
    have h' : R * (x * sX * sY * R + X.b * sY - sX * Y.b - 7 * s * R) = 0 := by
      linear_combination h
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact absurd h0 hR
    · linear_combination h0
  · intro h
    linear_combination R * h

/-- The hypotheses of `carried_levels` are satisfiable: one name, the self-fold with the
connector seven, `W 0 = 1`, `R 0 = 1`, `Λ = {(U, U, 0, 1)}`. -/
theorem carried_levels_witness :
    ∃ (s ε x : Unit → ℤ) (X Y : Unit → Unit) (Λ : Set (Unit × Unit × ℤ × ℤ)) (R : ℕ → ℤ)
      (W : ℕ → Unit → Mat),
      0 < R 0 ∧ (∀ t, R (t + 1) = 7 * R t ^ 2) ∧
      (∀ t U, W (t + 1) U = junctionMat (W t (X U)) (x U) (-1) (W t (Y U))) ∧
      (∀ U, 0 < s U) ∧ (∀ U, ε U = ε (X U) * ε (Y U)) ∧
      (∀ U, s (Y U) * ε (Y (X U)) * s (X (X U)) * s (Y (Y U)) =
        s (X U) * ε (Y (Y U)) * s (X (Y U)) * s (Y (X U))) ∧
      (∀ U, (Y (X U), Y (Y U), 7 * s U - x U * s (X U) * s (Y U), s (X U) * s (Y U)) ∈ Λ) ∧
      (∀ A B n m, (A, B, n, m) ∈ Λ →
        m * (s B * s (X B) * ε (X A) * s (Y A) - s A * s (X A) * ε (X B) * s (Y B)) = 0) ∧
      (∀ A B n m, (A, B, n, m) ∈ Λ → (X A, X B, n, m) ∈ Λ) ∧
      (∀ U, (W 0 U).q = s U * R 0) ∧ (∀ U, (W 1 U).q = s U * R 1) ∧
      (∀ U, det (W 0 U) = ε U) ∧
      (∀ A B n m, (A, B, n, m) ∈ Λ →
        m * (s B * (W 0 A).a - s A * (W 0 B).a) = n * s A * s B * R 0) := by
  let R : ℕ → ℤ := fun t => Nat.rec 1 (fun _ r => 7 * r ^ 2) t
  let W : ℕ → Unit → Mat := fun t _ =>
    Nat.rec ⟨1, 0, 0, 1⟩ (fun _ M => junctionMat M 7 (-1) M) t
  refine ⟨fun _ => 1, fun _ => 1, fun _ => 7, id, id, {((), (), 0, 1)}, R, W, ?_, fun t => rfl,
    fun t U => rfl, fun _ => one_pos, fun _ => by norm_num, fun _ => rfl, fun _ => ?_, ?_, ?_,
    fun _ => ?_, fun _ => ?_, fun _ => ?_, ?_⟩
  · change (0 : ℤ) < 1
    norm_num
  · simp
  · intro A B n m h
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    ring
  · intro A B n m h
    simpa using h
  · change (1 : ℤ) = 1 * 1
    norm_num
  · change (junctionMat ⟨1, 0, 0, 1⟩ 7 (-1) ⟨1, 0, 0, 1⟩).q = 1 * (7 * 1 ^ 2)
    simp [junctionMat, junction, mul, tr]
  · change det ⟨1, 0, 0, 1⟩ = 1
    simp [det]
  · intro A B n m h
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl, rfl⟩ := h
    ring

end ZarembaSeven
