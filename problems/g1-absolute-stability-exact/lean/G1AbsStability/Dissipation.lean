import G1AbsStability.HardIQC
import G1AbsStability.Copositive
import G1AbsStability.Upper

set_option autoImplicit false

/-!
# Node L2: summed dissipation with the LMI (7) gives robust stability

Theorem 3 and Corollary 1 of arXiv:2607.23599v1 (cited there from Seiler 2015 and
Scherer-Veenman 2018), for the plant `G₁` and every window length `N = M + 1`, generic in the
multiplier `Π` (here `Q`) and the storage matrix `X`.

The loop transform. In the loop `e₂ = G₁ e₁ + u₂`, `e₁ = u₁ + φ(e₂)` put `v = e₂`, `y = φ(v)`,
`x = v - y/κ`. Then `x = (G₁ - 1/κ) y + d` with `d = G₁ u₁ + u₂` (`loop_split`).

The product state. `η = (s, ξ)`: the plant state `s = (q_t, q_{t-1})` of
`q_{t+1} = -9/5 q_t - 9/10 q_{t-1} + y_t`, output `C s = 11/10 q_t + 3/5 q_{t-1}`
(`plantNext`, `plantOut`), then the filter state
`ξ = (x_{t-1}, …, x_{t-M}, y_{t-1}, …, y_{t-M})` of the filter `Ψ_N` of Lemma 4 there; the window is
`z_t = (x_t, …, x_{t-M}, y_t, …, y_{t-M})`, all signals zero at negative times.

`dForm κ Q X s ξx ξy w d` is `η'ᵀ X η' - ηᵀ X η + zᵀ Q z` for one step with input `y_t = w` and
disturbance `d` entering `x_t = C s - w/κ + d`; at `d = 0` it is the quadratic form of the first
matrix of (7) for the product realization of `Ψ_N` and `G₁ - 1/κ`.

* `robustlyStable_of_dissip`: `dForm ≤ -ε w² + c d²`, `X ⪰ 0` and `zᵀ Q z ≥ 0` on every cone of
  similarly ordered windows give `RobustlyStable κ` with the gain
  `γ = sqrt(3602 + 3243600 |c| / ε)` for every member, offset `β = 0`.
* `dissip_of_strict`: the strict LMI (7) as a form, `dForm (d = 0) ≤ -ε (|η|² + w²)`, gives the
  hypothesis above with `ε/2` and an explicit `c`.
* `robustlyStable_of_cert`: strict LMI (7) + `X ⪰ 0` + nonnegativity on the cones ⇒
  `RobustlyStable κ`.
* `robustlyStable_of_cert9`: the same with the cones covered by certificates (9) for a set of
  permutations meeting every sign pair `{σ, σ'}` (L1 and T4).
-/

namespace G1AbsStability

open Matrix

/-- The quadratic form `vᵀ X v`. -/
noncomputable def vform {ι : Type*} [Fintype ι] (X : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  v ⬝ᵥ X *ᵥ v

/-- Index of the product state `η = (s, ξ)`: the plant state first, then the filter state with
the `x`-part and the `y`-part. -/
abbrev SIdx (M : ℕ) : Type := Fin 2 ⊕ (Fin M ⊕ Fin M)

/-- The product state `η = (s, ξx, ξy)`. -/
def stateVec {M : ℕ} (s : Fin 2 → ℝ) (ξx ξy : Fin M → ℝ) : SIdx M → ℝ :=
  Sum.elim s (Sum.elim ξx ξy)

/-- The plant `G₁` in the state `s = (q_t, q_{t-1})`:
`A = [[-9/5, -9/10], [1, 0]]`, `B = (1, 0)`. -/
noncomputable def plantNext (s : Fin 2 → ℝ) (w : ℝ) : Fin 2 → ℝ :=
  ![-(9 / 5) * s 0 - 9 / 10 * s 1 + w, s 0]

/-- The output `C s` of the plant, `C = (11/10, 3/5)`. -/
noncomputable def plantOut (s : Fin 2 → ℝ) : ℝ := 11 / 10 * s 0 + 3 / 5 * s 1

/-- One step of the dissipation inequality: `η'ᵀ X η' - ηᵀ X η + zᵀ Q z` with `x = C s - w/κ + d`,
`z = (x, ξx, w, ξy)`, `η' = (A s + B w, (x, ξx) without its last entry, (w, ξy) without its last
entry)`. -/
noncomputable def dForm {M : ℕ} (κ : ℝ)
    (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ)
    (X : Matrix (SIdx M) (SIdx M) ℝ) (s : Fin 2 → ℝ) (ξx ξy : Fin M → ℝ) (w d : ℝ) : ℝ :=
  vform X (stateVec (plantNext s w)
      (fun i => (Fin.cons (plantOut s - w / κ + d) ξx : Fin (M + 1) → ℝ) i.castSucc)
      (fun i => (Fin.cons w ξy : Fin (M + 1) → ℝ) i.castSucc)) -
    vform X (stateVec s ξx ξy) +
    vform Q (Sum.elim (Fin.cons (plantOut s - w / κ + d) ξx : Fin (M + 1) → ℝ)
      (Fin.cons w ξy : Fin (M + 1) → ℝ))

/-! ### The plant state along a signal -/

/-- The plant state `(q_t, q_{t-1})` driven by `v` from the zero state (the state
`KalmanPeriodThree.state` with its two coordinates swapped). -/
noncomputable def pstate (v : ℕ → ℝ) (t : ℕ) : Fin 2 → ℝ :=
  ![(KalmanPeriodThree.state v t).2, (KalmanPeriodThree.state v t).1]

theorem pstate_zero (v : ℕ → ℝ) : pstate v 0 = 0 := by
  funext i
  fin_cases i <;> simp [pstate, KalmanPeriodThree.state]

theorem pstate_succ (v : ℕ → ℝ) (t : ℕ) : pstate v (t + 1) = plantNext (pstate v t) (v t) := by
  funext i
  fin_cases i
  · simp only [pstate, plantNext, KalmanPeriodThree.state]
    simp
    ring
  · simp [pstate, plantNext, KalmanPeriodThree.state]

theorem g1Out_pstate (v : ℕ → ℝ) : G1Out v (fun t => plantOut (pstate v t)) := by
  have e : (fun t => plantOut (pstate v t)) =
      fun t => 3 / 5 * (KalmanPeriodThree.state v t).1 +
        11 / 10 * (KalmanPeriodThree.state v t).2 := by
    funext t
    simp [plantOut, pstate]
    ring
  rw [e]
  exact (g1Out_iff _ _).mpr (KalmanPeriodThree.g1Out_state v)

theorem g1Out_add {a b x z : ℕ → ℝ} (ha : G1Out a x) (hb : G1Out b z) :
    G1Out (fun t => a t + b t) (fun t => x t + z t) := by
  obtain ⟨a0, a1, as⟩ := ha
  obtain ⟨b0, b1, bs⟩ := hb
  refine ⟨by simp [a0, b0], by simp only [a1, b1]; ring, fun t => ?_⟩
  linarith [as t, bs t]

/-- The loop transform: `e₂ = C s(y) + d` with `y = φ(e₂)` and `d = G₁ u₁ + u₂`. -/
theorem loop_split {φ : ℝ → ℝ} {u₁ u₂ e₁ e₂ : ℕ → ℝ} (hl : Loop φ u₁ u₂ e₁ e₂) (t : ℕ) :
    e₂ t = plantOut (pstate (fun t => φ (e₂ t)) t) + (plantOut (pstate u₁ t) + u₂ t) := by
  have h1 := g1Out_add (g1Out_pstate u₁) (g1Out_pstate (fun t => φ (e₂ t)))
  have he : e₁ = fun t => u₁ t + φ (e₂ t) := funext hl.2
  have h2 : G1Out (fun t => u₁ t + φ (e₂ t)) (fun t => e₂ t - u₂ t) := by
    have := hl.1
    rwa [he] at this
  have := congrFun (KalmanPeriodThree.g1Out_unique ((g1Out_iff _ _).mp h2)
    ((g1Out_iff _ _).mp h1)) t
  linarith

/-! ### Windows of a signal -/

/-- The sample `f_{t-i}` of a window, zero at negative times. -/
noncomputable def lag {M : ℕ} (f : ℕ → ℝ) (t : ℕ) (i : Fin (M + 1)) : ℝ :=
  if (i : ℕ) ≤ t then f (t - i) else 0

theorem lag_cons {M : ℕ} (f : ℕ → ℝ) (t : ℕ) :
    (Fin.cons (f t) (fun i : Fin M => lag f t i.succ) : Fin (M + 1) → ℝ) = lag f t := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [lag]
  · simp

theorem lag_shift {M : ℕ} (f : ℕ → ℝ) (t : ℕ) (i : Fin M) :
    lag f (t + 1) i.succ = lag f t i.castSucc := by
  simp only [lag, Fin.val_succ, Fin.val_castSucc]
  by_cases h : (i : ℕ) ≤ t
  · rw [if_pos (by omega), if_pos h]
    congr 1
    omega
  · rw [if_neg (by omega), if_neg h]

theorem lag_zero_succ {M : ℕ} (f : ℕ → ℝ) (i : Fin M) : lag f 0 i.succ = 0 := by
  simp [lag]

/-- The product state along the signals `x, y`. -/
noncomputable def eta {M : ℕ} (xs y : ℕ → ℝ) (t : ℕ) : SIdx M → ℝ :=
  stateVec (pstate y t) (fun i => lag xs t i.succ) (fun i => lag y t i.succ)

theorem eta_zero {M : ℕ} (xs y : ℕ → ℝ) : (eta xs y 0 : SIdx M → ℝ) = 0 := by
  funext i
  rcases i with i | i | i <;> simp [eta, stateVec, pstate_zero, lag_zero_succ]

/-- One step of the summed dissipation inequality along the loop signals is `dForm`. -/
theorem step_eq {M : ℕ} (κ : ℝ)
    (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ)
    (X : Matrix (SIdx M) (SIdx M) ℝ) (xs y d : ℕ → ℝ)
    (hx : ∀ t, xs t = plantOut (pstate y t) - y t / κ + d t) (t : ℕ) :
    vform X (eta xs y (t + 1)) - vform X (eta xs y t) +
        vform Q (Sum.elim (lag xs t) (lag y t)) =
      dForm κ Q X (pstate y t) (fun i => lag xs t i.succ) (fun i => lag y t i.succ) (y t)
        (d t) := by
  have s1 : (fun i : Fin M => lag xs (t + 1) i.succ) = fun i => lag xs t i.castSucc :=
    funext (lag_shift xs t)
  have s2 : (fun i : Fin M => lag y (t + 1) i.succ) = fun i => lag y t i.castSucc :=
    funext (lag_shift y t)
  unfold dForm eta
  rw [← hx t, lag_cons xs t, lag_cons y t, pstate_succ, s1, s2]

/-- The `v`-window at time `t` extended by the label `M + 1` carrying `0`. -/
noncomputable def vwin {M : ℕ} (v : ℕ → ℝ) (t : ℕ) (j : Fin (M + 1 + 1)) : ℝ :=
  if (j : ℕ) ≤ t ∧ (j : ℕ) < M + 1 then v (t - j) else 0

theorem vwin_last {M : ℕ} (v : ℕ → ℝ) (t : ℕ) : vwin (M := M) v t (Fin.last (M + 1)) = 0 := by
  simp [vwin]

theorem window_vwin {M : ℕ} (κ : ℝ) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (v : ℕ → ℝ) (t : ℕ) :
    window (fun j : Fin (M + 1 + 1) => vwin v t j - φ (vwin v t j) / κ)
        (fun j => φ (vwin v t j)) =
      Sum.elim (lag (fun t => v t - φ (v t) / κ) t) (lag (fun t => φ (v t)) t) := by
  funext i
  rcases i with i | i
  · simp only [window, Sum.elim_inl, lag, vwin, Fin.val_castSucc]
    by_cases h : (i : ℕ) ≤ t
    · rw [if_pos ⟨h, i.isLt⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.1), if_neg h, hφ0]
      ring
  · simp only [window, Sum.elim_inr, lag, vwin, Fin.val_castSucc]
    by_cases h : (i : ℕ) ≤ t
    · rw [if_pos ⟨h, i.isLt⟩, if_pos h]
    · rw [if_neg (fun h' => h h'.1), if_neg h, hφ0]

/-- **Hard IQC** (L0 with the cone hypothesis): every window of the loop has `zᵀ Q z ≥ 0`. -/
theorem window_nonneg {M : ℕ} {κ : ℝ} (hκ : 0 < κ) {φ : ℝ → ℝ} (hφ : SlopeRestricted κ φ)
    (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ)
    (hQ : ∀ (σ : Equiv.Perm (Fin (M + 1 + 1))) (x y : Fin (M + 1 + 1) → ℝ), InCone σ x y →
      0 ≤ vform Q (window x y))
    (v : ℕ → ℝ) (t : ℕ) :
    0 ≤ vform Q (Sum.elim (lag (fun t => v t - φ (v t) / κ) t) (lag (fun t => φ (v t)) t)) := by
  rw [← window_vwin κ hφ.1 v t]
  exact hQ _ _ _ (inCone_sort hκ hφ (vwin v t) (vwin_last v t))

/-! ### Summation -/

theorem sum_le_of_step {V p w d : ℕ → ℝ} {ε c : ℝ}
    (hstep : ∀ t, V (t + 1) - V t + p t ≤ -ε * w t ^ 2 + c * d t ^ 2) (hV0 : V 0 = 0)
    (hV : ∀ t, 0 ≤ V t) (hp : ∀ t, 0 ≤ p t) (T : ℕ) :
    ε * ∑ t ∈ Finset.range T, w t ^ 2 ≤ c * ∑ t ∈ Finset.range T, d t ^ 2 := by
  have key : ∀ T, V T + ε * ∑ t ∈ Finset.range T, w t ^ 2 ≤ c * ∑ t ∈ Finset.range T, d t ^ 2 := by
    intro T
    induction T with
    | zero => simp [hV0]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
      linarith [hstep n, hp n]
  linarith [key T, hV T]

theorem energy_add_le (n : ℕ) (f g : ℕ → ℝ) :
    KalmanPeriodThree.energy n (fun t => f t + g t) ≤
      2 * KalmanPeriodThree.energy n f + 2 * KalmanPeriodThree.energy n g := by
  unfold KalmanPeriodThree.energy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ => by nlinarith [sq_nonneg (f t - g t)]

/-- **L2, energy form.** Under the dissipation inequality, `X ⪰ 0` and the cone hypothesis, every
solution of the loop has `‖P e‖² ≤ (3602 + 3243600 |c|/ε) ‖P u‖²` on every prefix. -/
theorem loop_energy_le {M : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ)
    (X : Matrix (SIdx M) (SIdx M) ℝ) {ε c : ℝ} (hε : 0 < ε)
    (hD : ∀ s ξx ξy w d, dForm κ Q X s ξx ξy w d ≤ -ε * w ^ 2 + c * d ^ 2)
    (hX : ∀ v, 0 ≤ vform X v)
    (hQ : ∀ (σ : Equiv.Perm (Fin (M + 1 + 1))) (x y : Fin (M + 1 + 1) → ℝ), InCone σ x y →
      0 ≤ vform Q (window x y))
    {φ : ℝ → ℝ} (hφ : SlopeRestricted κ φ) {u₁ u₂ e₁ e₂ : ℕ → ℝ} (hl : Loop φ u₁ u₂ e₁ e₂)
    (n : ℕ) :
    KalmanPeriodThree.energy n e₁ + KalmanPeriodThree.energy n e₂ ≤
      (3602 + 3243600 * (|c| / ε)) *
        (KalmanPeriodThree.energy n u₁ + KalmanPeriodThree.energy n u₂) := by
  set y : ℕ → ℝ := fun t => φ (e₂ t) with hy
  set d : ℕ → ℝ := fun t => plantOut (pstate u₁ t) + u₂ t with hd
  set xs : ℕ → ℝ := fun t => e₂ t - φ (e₂ t) / κ with hxs
  have hsplit : ∀ t, e₂ t = plantOut (pstate y t) + d t := loop_split hl
  have hx : ∀ t, xs t = plantOut (pstate y t) - y t / κ + d t := by
    intro t
    have := hsplit t
    simp only [hxs, hy] at this ⊢
    linarith
  -- the summed dissipation inequality
  have hsum := sum_le_of_step (V := fun t => vform X (eta xs y t))
    (p := fun t => vform Q (Sum.elim (lag xs t) (lag y t))) (w := y) (d := d)
    (fun t => by
      rw [step_eq κ Q X xs y d hx t]
      exact hD _ _ _ _ _)
    (by simp [eta_zero, vform])
    (fun t => hX _)
    (fun t => window_nonneg hκ hφ Q hQ e₂ t) n
  set E := KalmanPeriodThree.energy n with hE
  have hEy : ε * E y ≤ c * E d := hsum
  have hEd0 : 0 ≤ E d := KalmanPeriodThree.energy_nonneg n d
  have hEy' : E y ≤ |c| / ε * E d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    nlinarith [le_abs_self c]
  have hd' : E d ≤ 1800 * E u₁ + 2 * E u₂ := by
    have a := energy_add_le n (fun t => plantOut (pstate u₁ t)) u₂
    have b := KalmanPeriodThree.g1_energy_le ((g1Out_iff _ _).mp (g1Out_pstate u₁)) n
    simp only [hE, hd] at a b ⊢
    linarith
  have he1 : E e₁ ≤ 2 * E u₁ + 2 * E y := by
    have a := energy_add_le n u₁ y
    have he : e₁ = fun t => u₁ t + y t := funext hl.2
    rw [he]
    exact a
  have he2 : E e₂ ≤ 1800 * E y + 2 * E d := by
    have a := energy_add_le n (fun t => plantOut (pstate y t)) d
    have b := KalmanPeriodThree.g1_energy_le ((g1Out_iff _ _).mp (g1Out_pstate y)) n
    have he : e₂ = fun t => plantOut (pstate y t) + d t := funext hsplit
    rw [he]
    simp only [hE] at a b ⊢
    linarith
  have hk : 0 ≤ |c| / ε := div_nonneg (abs_nonneg c) hε.le
  have hu1 := KalmanPeriodThree.energy_nonneg n u₁
  have hu2 := KalmanPeriodThree.energy_nonneg n u₂
  have m1 : |c| / ε * E d ≤ |c| / ε * (1800 * (E u₁ + E u₂)) :=
    mul_le_mul_of_nonneg_left (by linarith) hk
  nlinarith

/-- **L2** (Theorem 3 and Corollary 1 of arXiv:2607.23599v1 for `G₁`, generic in `(Q, X)` and in
the window length `M + 1`). The dissipation inequality with `ε > 0`, `X ⪰ 0` and `zᵀ Q z ≥ 0` on
every cone of similarly ordered windows give robust stability, with one gain for the whole class
and offset `0`. -/
theorem robustlyStable_of_dissip {M : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (Q : Matrix (Fin (M + 1) ⊕ Fin (M + 1)) (Fin (M + 1) ⊕ Fin (M + 1)) ℝ)
    (X : Matrix (SIdx M) (SIdx M) ℝ) {ε c : ℝ} (hε : 0 < ε)
    (hD : ∀ s ξx ξy w d, dForm κ Q X s ξx ξy w d ≤ -ε * w ^ 2 + c * d ^ 2)
    (hX : ∀ v, 0 ≤ vform X v)
    (hQ : ∀ (σ : Equiv.Perm (Fin (M + 1 + 1))) (x y : Fin (M + 1 + 1) → ℝ), InCone σ x y →
      0 ≤ vform Q (window x y)) :
    RobustlyStable κ := by
  refine ⟨fun φ _ => ⟨total φ, causal φ⟩, Real.sqrt (3602 + 3243600 * (|c| / ε)),
    fun φ hφ => ⟨0, fun u₁ u₂ e₁ e₂ hl N => ?_⟩⟩
  have h := loop_energy_le hκ Q X hε hD hX hQ hφ hl (N + 1)
  have hK : 0 ≤ 3602 + 3243600 * (|c| / ε) := by
    have := div_nonneg (abs_nonneg c) hε.le
    linarith
  rw [cutNorm_eq, cutNorm_eq, add_zero, ← Real.sqrt_mul hK]
  exact Real.sqrt_le_sqrt h

end G1AbsStability
