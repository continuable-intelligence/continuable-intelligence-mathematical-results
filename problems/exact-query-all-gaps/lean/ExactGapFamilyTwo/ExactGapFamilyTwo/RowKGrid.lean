import ExactGapFamilyTwo.EsdZeroTag

/-!
# Grids, interpolation coefficients and the degree forms of a level

For the grid `grid N` of the admissible sums of `N` signs, `ell N i f` is the `i`-th coefficient
of the Lagrange interpolant of `f` on the grid (`ell_eq`); `f` agrees on the grid with a
polynomial of degree `< d` exactly when `ell N i f = 0` for all `i ≥ d` (`ell_of_polyOn`,
`polyOn_of_ell`). The form `Q N i P θ` is `ell ⊗ ell` of the level `P` at the tag `θ`; for a Gram
level it is the sum of the squares of `ell` of the Gram vectors (`Q_gram`), so it is nonnegative
and its zero puts every Gram vector into the polynomials of degree `< d` (`polyOn_of_Q`).

No data, no `decide`, no `fin_cases`, no `omega`.

Main results: `mem_grid`, `ell_eq`, `ell_of_polyOn`, `polyOn_of_ell`, `Q_gram`, `Q_nonneg`,
`polyOn_of_Q`, `Q_add`, `Q_mulT`, `Q_congr`, `Q_wsum`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

namespace RowK

open Polynomial Finset

variable {Θ : Type}

/-- The grid of the admissible sums of `N` signs. -/
noncomputable def grid (N : ℕ) : Finset ℝ :=
  (Finset.range (N + 1)).image fun k : ℕ => 2 * (k : ℝ) - N

theorem mem_grid {N : ℕ} {s : ℝ} : s ∈ grid N ↔ Adm N s := by
  simp only [grid, Finset.mem_image, Finset.mem_range, Adm]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, Nat.lt_succ_iff.1 hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, Nat.lt_succ_iff.2 hk, rfl⟩

/-- `f` agrees on the grid with a polynomial of degree `< d`. -/
def PolyOn (N d : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ p : ℝ[X], p.degree < d ∧ ∀ s ∈ grid N, f s = p.eval s

/-- The weights of the `i`-th coefficient of the interpolant on `grid N`. -/
noncomputable def lw (N i : ℕ) (s : ℝ) : ℝ := (Lagrange.basis (grid N) id s).coeff i

/-- The `i`-th coefficient of the interpolant of `f` on `grid N`, as a sum over the grid. -/
noncomputable def ell (N i : ℕ) (f : ℝ → ℝ) : ℝ := ∑ s ∈ grid N, lw N i s * f s

theorem ell_eq (N i : ℕ) (f : ℝ → ℝ) :
    ell N i f = (Lagrange.interpolate (grid N) id f).coeff i := by
  simp only [ell, lw, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem ell_congr {N i : ℕ} {f g : ℝ → ℝ} (h : ∀ s ∈ grid N, f s = g s) : ell N i f = ell N i g :=
  Finset.sum_congr rfl fun s hs => by rw [h s hs]

theorem ell_of_polyOn {N d : ℕ} {f : ℝ → ℝ} (h : PolyOn N d f) {i : ℕ} (hi : d ≤ i) :
    ell N i f = 0 := by
  obtain ⟨p, hp, hf⟩ := h
  have hinj : Set.InjOn (id : ℝ → ℝ) (grid N) := Set.injOn_id _
  rw [ell_congr hf, ell_eq]
  by_cases hc : p.degree < (grid N).card
  · have e := Lagrange.eq_interpolate (s := grid N) hinj hc
    simp only [id] at e
    rw [← e]
    exact (degree_lt_iff_coeff_zero p d).1 hp i hi
  · have h1 := Lagrange.degree_interpolate_lt (fun s => p.eval s) hinj
    have h2 : (((grid N).card : ℕ) : WithBot ℕ) < (d : WithBot ℕ) := lt_of_le_of_lt (not_lt.1 hc) hp
    have h3 : (grid N).card < d := by exact_mod_cast h2
    exact (degree_lt_iff_coeff_zero _ _).1 h1 i (h3.le.trans hi)

theorem polyOn_of_ell {N d : ℕ} {f : ℝ → ℝ} (h : ∀ i, d ≤ i → ell N i f = 0) : PolyOn N d f := by
  refine ⟨Lagrange.interpolate (grid N) id f,
    (degree_lt_iff_coeff_zero _ _).2 fun i hi => by rw [← ell_eq]; exact h i hi, fun s hs => ?_⟩
  exact (Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hs).symm

/-- The degree form of a level at the tag `θ`. -/
noncomputable def Q (N i : ℕ) (P : TFun Θ) (θ : Θ) : ℝ :=
  ∑ s ∈ grid N, ∑ s' ∈ grid N, lw N i s * lw N i s' * P θ θ s s'

theorem Q_gram {P : TFun Θ} {W : Type} [Fintype W] (v : Θ × ℝ → W → ℝ)
    (hv : ∀ z z' : Θ × ℝ, P z.1 z'.1 z.2 z'.2 = ∑ w, v z w * v z' w) (N i : ℕ) (θ : Θ) :
    Q N i P θ = ∑ w, ell N i (fun s => v (θ, s) w) ^ 2 := by
  have e : ∀ s s', P θ θ s s' = ∑ w, v (θ, s) w * v (θ, s') w := fun s s' => hv (θ, s) (θ, s')
  calc Q N i P θ = ∑ s ∈ grid N, ∑ w, ∑ s' ∈ grid N,
        lw N i s * v (θ, s) w * (lw N i s' * v (θ, s') w) := by
        simp only [Q, e, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun s' _ => by ring
    _ = ∑ w, ∑ s ∈ grid N, ∑ s' ∈ grid N,
        lw N i s * v (θ, s) w * (lw N i s' * v (θ, s') w) := Finset.sum_comm
    _ = ∑ w, ell N i (fun s => v (θ, s) w) ^ 2 := by
        simp only [ell, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_comm

theorem Q_nonneg {P : TFun Θ} (h : LevelGram P) (N i : ℕ) (θ : Θ) : 0 ≤ Q N i P θ := by
  obtain ⟨W, _, v, hv⟩ := h
  rw [Q_gram v hv]
  exact Finset.sum_nonneg fun w _ => sq_nonneg _

/-- **Range law.** If the forms of a Gram level vanish from `d` on, every Gram vector agrees on the
grid with a polynomial of degree `< d`. -/
theorem polyOn_of_Q {P : TFun Θ} {W : Type} [Fintype W] (v : Θ × ℝ → W → ℝ)
    (hv : ∀ z z' : Θ × ℝ, P z.1 z'.1 z.2 z'.2 = ∑ w, v z w * v z' w) {N d : ℕ} {θ : Θ}
    (h : ∀ i, d ≤ i → Q N i P θ = 0) (w : W) : PolyOn N d fun s => v (θ, s) w := by
  refine polyOn_of_ell fun i hi => ?_
  have e := h i hi
  rw [Q_gram v hv] at e
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => sq_nonneg _).1 e w (Finset.mem_univ w)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 hz

theorem Q_add (N i : ℕ) (P R : TFun Θ) (θ : Θ) :
    Q N i (fun θ θ' s s' => P θ θ' s s' + R θ θ' s s') θ = Q N i P θ + Q N i R θ := by
  simp only [Q, mul_add, Finset.sum_add_distrib]

theorem Q_mulT (N i : ℕ) (c : Θ → ℝ) (P : TFun Θ) (θ : Θ) :
    Q N i (mulT c P) θ = c θ * c θ * Q N i P θ := by
  simp only [Q, mulT, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by ring

theorem Q_congr {N i : ℕ} {P R : TFun Θ} {θ : Θ}
    (h : ∀ s s', Adm N s → Adm N s' → P θ θ s s' = R θ θ s s') : Q N i P θ = Q N i R θ :=
  Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun s' hs' => by
    rw [h s s' (mem_grid.1 hs) (mem_grid.1 hs')]

theorem Q_zero (N i : ℕ) (θ : Θ) : Q N i (tzero : TFun Θ) θ = 0 := by
  simp [Q, tzero]

/-- The form of a weighted sum of rank-one terms. -/
theorem Q_wsum (N i : ℕ) (W : TLevel Θ) (g : ℝ × (Θ → ℝ → ℝ) × (Θ → ℝ → ℝ) → Θ → ℝ → ℝ)
    (θ : Θ) : Q N i (fun θ θ' s s' => (W.map fun a => a.1 * g a θ s * g a θ' s').sum) θ =
      (W.map fun a => a.1 * ell N i (g a θ) ^ 2).sum := by
  induction W with
  | nil => simp [Q]
  | cons a W ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have e : Q N i (fun θ θ' s s' => a.1 * g a θ s * g a θ' s') θ = a.1 * ell N i (g a θ) ^ 2 := by
      simp only [Q, ell, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by ring
    rw [Q_add N i (fun θ θ' s s' => a.1 * g a θ s * g a θ' s')
      (fun θ θ' s s' => (W.map fun a => a.1 * g a θ s * g a θ' s').sum), e, ih]

/-- A rank-one sum with nonnegative weights and zero form: every term with a positive weight has
zero `ell`. -/
theorem ell_zero_of_wsum {N i : ℕ} {W : TLevel Θ} (hW : ∀ a ∈ W, 0 ≤ a.1)
    {g : ℝ × (Θ → ℝ → ℝ) × (Θ → ℝ → ℝ) → Θ → ℝ → ℝ} {θ : Θ}
    (h : (W.map fun a => a.1 * ell N i (g a θ) ^ 2).sum = 0) :
    ∀ a ∈ W, a.1 * ell N i (g a θ) ^ 2 = 0 := by
  induction W with
  | nil => intro a ha; simp at ha
  | cons b W ih =>
    intro a ha
    simp only [List.map_cons, List.sum_cons] at h
    have hb : 0 ≤ b.1 * ell N i (g b θ) ^ 2 := mul_nonneg (hW b List.mem_cons_self) (sq_nonneg _)
    have hr : 0 ≤ (W.map fun a => a.1 * ell N i (g a θ) ^ 2).sum := by
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      exact mul_nonneg (hW c (List.mem_cons_of_mem _ hc)) (sq_nonneg _)
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg hb hr).1 h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h1
    · exact ih (fun c hc => hW c (List.mem_cons_of_mem _ hc)) h2 a ha

end RowK

end ExactGapFamilyTwo
