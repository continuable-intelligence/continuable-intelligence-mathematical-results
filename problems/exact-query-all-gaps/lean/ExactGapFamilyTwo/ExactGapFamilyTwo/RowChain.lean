import ExactGapFamilyTwo.NestedTag

/-!
# Vector layer stripping in the two-level tagged calculus

On two levels the state of the tagged level calculus (`NestedTag.lean`) is a pair of feature
maps: `Φ₀ : ℝ → (Fin r₀ → ℝ)` with level-0 kernel `Φ₀(s) · Φ₀(s')` and `Φ₁ : ℝ → (Fin r₁ → ℝ)`
with level-1 kernel `Φ₁(s) · Φ₁(s')`. For `α`, `β` with `|α|² = |β|² = ν > 0` one query
(`stepL`) splits off the amplitudes `B = α · Φ₀`, `V = β · Φ₁` and acts on them by the
reflection `(B, V) ↦ ((s B + (n² - s²) V) / n, (B - s V) / n)` (`mq` of `CertTagAC.lean`); the
new state is `lay0`, `lay1`. The layer keeps the pairing
`⟪F, Φ⟫ = f · Φ₀ + (n² - s²) h · Φ₁` (`pair_layer`).

Law VLS (`vls`): if `F = (f, h)` is a vector of real polynomials with
`Σ fᵢ² + (n² - X²) Σ hⱼ² = λ`, `deg fᵢ ≤ t`, `deg hⱼ ≤ t - 1`, then from any start there is a
chain of `t` valid queries whose last level-0 kernel `K` has `K(n, s) = K(s, n) = ⟪F(s), Φ(s)⟫`
at admissible `s` whenever `Φ₀(n) = f(n)`. One layer is stripped at a time: `α`, `β` are the
top coefficients of `f`, `h`; the coefficients `X^{2t}` and `X^{2t-1}` of the identity give
`|α| = |β|` and `α · f_{t-1} = β · (X h)_{t-1}` (`top_coeffs`), which lower the degrees of the
layered `F` by one.

Main results: `preS_stepL`, `postS_stepL`, `valid_stepL`, `pair_layer`, `top_coeffs`, `vls`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

namespace RowChain

open Polynomial Finset

variable {Θ : Type}

/-- The dot product. -/
def dot {r : ℕ} (a b : Fin r → ℝ) : ℝ := ∑ i, a i * b i

theorem dot_comm {r : ℕ} (a b : Fin r → ℝ) : dot a b = dot b a := by
  simp only [dot, mul_comm]

/-- The dot product of two vectors moved along `α`. -/
theorem dot_upd {r : ℕ} (x y α : Fin r → ℝ) (c c' : ℝ) :
    dot (fun i => x i + α i * c) (fun i => y i + α i * c') =
      dot x y + c' * dot α x + c * dot α y + c * c' * dot α α := by
  simp only [dot]
  rw [show ∑ i, (x i + α i * c) * (y i + α i * c') = ∑ i, (x i * y i + c' * (α i * x i) +
      c * (α i * y i) + c * c' * (α i * α i)) from sum_congr rfl fun i _ => by ring]
  simp only [sum_add_distrib, ← mul_sum]

/-- The level function of a feature map (independent of the tags). -/
def gramF {r : ℕ} (Φ : ℝ → Fin r → ℝ) : TFun Θ := fun _ _ s s' => dot (Φ s) (Φ s')

/-- The two-level state of the feature maps `Φ₀`, `Φ₁`. -/
def stateL {r₀ r₁ : ℕ} (Φ₀ : ℝ → Fin r₀ → ℝ) (Φ₁ : ℝ → Fin r₁ → ℝ) : List (TFun Θ) :=
  [gramF Φ₀, gramF Φ₁]

/-- The new level-0 amplitude `(s B + (n² - s²) V) / n`. -/
noncomputable def newB (n s B V : ℝ) : ℝ := (s * B + n ^ 2 * V - s * (s * V)) / n

/-- The new level-1 amplitude `(B - s V) / n`. -/
noncomputable def newV (n s B V : ℝ) : ℝ := (B - s * V) / n

/-- The layer on level 0. -/
noncomputable def lay0 {r₀ r₁ : ℕ} (n : ℝ) (α : Fin r₀ → ℝ) (β : Fin r₁ → ℝ) (ν s : ℝ)
    (x : Fin r₀ → ℝ) (y : Fin r₁ → ℝ) : Fin r₀ → ℝ :=
  fun i => x i + α i * ((newB n s (dot α x) (dot β y) - dot α x) / ν)

/-- The layer on level 1. -/
noncomputable def lay1 {r₀ r₁ : ℕ} (n : ℝ) (α : Fin r₀ → ℝ) (β : Fin r₁ → ℝ) (ν s : ℝ)
    (x : Fin r₀ → ℝ) (y : Fin r₁ → ℝ) : Fin r₁ → ℝ :=
  fun j => y j + β j * ((newV n s (dot α x) (dot β y) - dot β y) / ν)

/-- The reflection keeps the bilinear form `B B' + (n² - s²) V V'`. -/
theorem newBV_form {n : ℝ} (hn : n ≠ 0) (s B V B' V' : ℝ) :
    newB n s B V * newB n s B' V' + (n ^ 2 - s ^ 2) * (newV n s B V * newV n s B' V') =
      B * B' + (n ^ 2 - s ^ 2) * (V * V') := by
  simp only [newB, newV]
  field_simp
  ring

/-- The level-0 Gram identity of the layer. -/
theorem dot_lay0 {r₀ r₁ : ℕ} {n : ℝ} {α : Fin r₀ → ℝ} {β : Fin r₁ → ℝ} {ν : ℝ}
    (hν : ν ≠ 0) (hα : dot α α = ν) (s s' : ℝ) (x z : Fin r₀ → ℝ) (y w : Fin r₁ → ℝ) :
    dot (lay0 n α β ν s x y) (lay0 n α β ν s' z w) =
      dot x z - dot α x * dot α z / ν +
        newB n s (dot α x) (dot β y) * newB n s' (dot α z) (dot β w) / ν := by
  unfold lay0
  rw [dot_upd, hα]
  field_simp
  ring

/-- The level-1 Gram identity of the layer. -/
theorem dot_lay1 {r₀ r₁ : ℕ} {n : ℝ} {α : Fin r₀ → ℝ} {β : Fin r₁ → ℝ} {ν : ℝ}
    (hν : ν ≠ 0) (hβ : dot β β = ν) (s s' : ℝ) (x z : Fin r₀ → ℝ) (y w : Fin r₁ → ℝ) :
    dot (lay1 n α β ν s x y) (lay1 n α β ν s' z w) =
      dot y w - dot β y * dot β w / ν +
        newV n s (dot α x) (dot β y) * newV n s' (dot α z) (dot β w) / ν := by
  unfold lay1
  rw [dot_upd, hβ]
  field_simp
  ring

/-- **The layer keeps the pairing** `f · Φ₀ + (n² - s²) h · Φ₁`. -/
theorem pair_layer {r₀ r₁ : ℕ} {n : ℝ} (hn : n ≠ 0) {α : Fin r₀ → ℝ} {β : Fin r₁ → ℝ} {ν : ℝ}
    (hν : ν ≠ 0) (hα : dot α α = ν) (hβ : dot β β = ν) (s : ℝ) (x z : Fin r₀ → ℝ)
    (y w : Fin r₁ → ℝ) :
    dot (lay0 n α β ν s x y) (lay0 n α β ν s z w) +
        (n ^ 2 - s ^ 2) * dot (lay1 n α β ν s x y) (lay1 n α β ν s z w) =
      dot x z + (n ^ 2 - s ^ 2) * dot y w := by
  rw [dot_lay0 hν hα, dot_lay1 hν hβ]
  have h := newBV_form hn s (dot α x) (dot β y) (dot α z) (dot β w)
  linear_combination h / ν

/-- At `s = n` the layer is the identity on level 0. -/
theorem lay0_top {r₀ r₁ : ℕ} {n : ℝ} (hn : n ≠ 0) (α : Fin r₀ → ℝ) (β : Fin r₁ → ℝ) (ν : ℝ)
    (x : Fin r₀ → ℝ) (y : Fin r₁ → ℝ) : lay0 n α β ν n x y = x := by
  funext i
  unfold lay0 newB
  rw [show (n * dot α x + n ^ 2 * dot β y - n * (n * dot β y)) / n - dot α x = 0 by
    field_simp; ring]
  simp

/-! ### One query as a tagged step -/

/-- The query of the layer `(α, β, ν)` from the state `Φ₀`, `Φ₁`. -/
noncomputable def stepL (n : ℕ) {r₀ r₁ : ℕ} (α : Fin r₀ → ℝ) (β : Fin r₁ → ℝ) (ν : ℝ)
    (Φ₀ : ℝ → Fin r₀ → ℝ) (Φ₁ : ℝ → Fin r₁ → ℝ) : TStep Θ where
  N := [fun _ _ s s' => dot (Φ₀ s) (Φ₀ s') - dot α (Φ₀ s) * dot α (Φ₀ s') / ν,
    fun _ _ s s' => dot (Φ₁ s) (Φ₁ s') - dot β (Φ₁ s) * dot β (Φ₁ s') / ν]
  Pp := []
  Pq := []
  W := [[((n : ℝ) / ν, fun _ s => (dot α (Φ₀ s) - s * dot β (Φ₁ s)) / n, fun _ s => dot β (Φ₁ s))]]

/-- The idle query. -/
def stepI {r₀ r₁ : ℕ} (Φ₀ : ℝ → Fin r₀ → ℝ) (Φ₁ : ℝ → Fin r₁ → ℝ) : TStep Θ where
  N := stateL Φ₀ Φ₁
  Pp := []
  Pq := []
  W := []

theorem preS_stepL (n : ℕ) (hn : (n : ℝ) ≠ 0) {r₀ r₁ : ℕ} (α : Fin r₀ → ℝ) (β : Fin r₁ → ℝ)
    {ν : ℝ} (hν : ν ≠ 0) (Φ₀ : ℝ → Fin r₀ → ℝ) (Φ₁ : ℝ → Fin r₁ → ℝ) :
    preS n (stepL (Θ := Θ) n α β ν Φ₀ Φ₁) = stateL Φ₀ Φ₁ := by
  simp only [preS, stepL, preT, addL, stateL, tzero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  congr 1
  · funext θ θ' s s'
    unfold gramF
    field_simp
    ring
  · congr 1
    funext θ θ' s s'
    unfold gramF
    field_simp
    ring

theorem postS_stepL (n : ℕ) (hn : (n : ℝ) ≠ 0) (cp cq : Θ → ℝ) {r₀ r₁ : ℕ} (α : Fin r₀ → ℝ)
    (β : Fin r₁ → ℝ) {ν : ℝ} (hν : ν ≠ 0) (hα : dot α α = ν) (hβ : dot β β = ν)
    (Φ₀ : ℝ → Fin r₀ → ℝ) (Φ₁ : ℝ → Fin r₁ → ℝ) :
    postS n cp cq (stepL (Θ := Θ) n α β ν Φ₀ Φ₁) =
      stateL (fun s => lay0 n α β ν s (Φ₀ s) (Φ₁ s)) (fun s => lay1 n α β ν s (Φ₀ s) (Φ₁ s)) := by
  simp only [postS, stepL, swapT, preT, addL, stateL, tzero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  congr 1
  · funext θ θ' s s'
    unfold gramF
    rw [dot_lay0 hν hα]
    simp only [newB]
    field_simp
    ring
  · congr 1
    funext θ θ' s s'
    unfold gramF
    rw [dot_lay1 hν hβ]
    simp only [newV]
    field_simp
    ring

theorem preS_stepI (n : ℕ) {r₀ r₁ : ℕ} (Φ₀ : ℝ → Fin r₀ → ℝ) (Φ₁ : ℝ → Fin r₁ → ℝ) :
    AgreeOn n (stateL Φ₀ Φ₁) (preS n (stepI (Θ := Θ) Φ₀ Φ₁)) := by
  intro j θ θ' s s' _ _
  rcases j with _ | _ | j <;> simp [preS, stepI, preT, addL, stateL, tzero]

theorem postS_stepI (n : ℕ) (cp cq : Θ → ℝ) {r₀ r₁ : ℕ} (Φ₀ : ℝ → Fin r₀ → ℝ)
    (Φ₁ : ℝ → Fin r₁ → ℝ) :
    AgreeOn n (postS n cp cq (stepI (Θ := Θ) Φ₀ Φ₁)) (stateL Φ₀ Φ₁) := by
  intro j θ θ' s s' _ _
  rcases j with _ | _ | j <;> simp [postS, stepI, preT, addL, stateL, tzero]

theorem levelGram_gramF {r : ℕ} (Φ : ℝ → Fin r → ℝ) : LevelGram (gramF (Θ := Θ) Φ) :=
  ⟨Fin r, inferInstance, fun z i => Φ z.2 i, fun _ _ => rfl⟩

theorem valid_stepI {r₀ r₁ : ℕ} (Φ₀ : ℝ → Fin r₀ → ℝ) (Φ₁ : ℝ → Fin r₁ → ℝ) :
    (stepI (Θ := Θ) Φ₀ Φ₁).Valid := by
  refine ⟨?_, by simp [stepI], by simp [stepI], by simp [stepI]⟩
  intro P hP
  simp only [stepI, stateL, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl <;> exact levelGram_gramF _

theorem levelGram_proj {r : ℕ} (Φ : ℝ → Fin r → ℝ) (α : Fin r → ℝ) {ν : ℝ} (hν : ν ≠ 0)
    (hα : dot α α = ν) :
    LevelGram (Θ := Θ) fun _ _ s s' => dot (Φ s) (Φ s') - dot α (Φ s) * dot α (Φ s') / ν := by
  refine ⟨Fin r, inferInstance, fun z i => Φ z.2 i + α i * (-(dot α (Φ z.2)) / ν), fun z w => ?_⟩
  change _ = dot (fun i => Φ z.2 i + α i * (-(dot α (Φ z.2)) / ν))
    (fun i => Φ w.2 i + α i * (-(dot α (Φ w.2)) / ν))
  rw [dot_upd, hα]
  field_simp
  ring

theorem valid_stepL (n : ℕ) {r₀ r₁ : ℕ} (α : Fin r₀ → ℝ) (β : Fin r₁ → ℝ) {ν : ℝ} (hν : 0 < ν)
    (hα : dot α α = ν) (hβ : dot β β = ν) (Φ₀ : ℝ → Fin r₀ → ℝ) (Φ₁ : ℝ → Fin r₁ → ℝ) :
    (stepL (Θ := Θ) n α β ν Φ₀ Φ₁).Valid := by
  refine ⟨?_, by simp [stepL], by simp [stepL], ?_⟩
  · intro P hP
    simp only [stepL, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact levelGram_proj Φ₀ α hν.ne' hα
    · exact levelGram_proj Φ₁ β hν.ne' hβ
  · intro W hW a ha
    simp only [stepL, List.mem_cons, List.not_mem_nil, or_false] at hW
    subst hW
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    positivity

/-! ### Polynomial layers -/

/-- The evaluation of a vector of polynomials. -/
noncomputable def evalV {r : ℕ} (f : Fin r → ℝ[X]) (s : ℝ) : Fin r → ℝ := fun i => (f i).eval s

/-- The pairing `f(s) · Φ₀(s) + (n² - s²) h(s) · Φ₁(s)`. -/
noncomputable def pair {r₀ r₁ : ℕ} (n : ℝ) (f : Fin r₀ → ℝ[X]) (h : Fin r₁ → ℝ[X])
    (Φ₀ : ℝ → Fin r₀ → ℝ) (Φ₁ : ℝ → Fin r₁ → ℝ) (s : ℝ) : ℝ :=
  dot (evalV f s) (Φ₀ s) + (n ^ 2 - s ^ 2) * dot (evalV h s) (Φ₁ s)

/-- `B = Σ αᵢ fᵢ`. -/
noncomputable def bP {r : ℕ} (α : Fin r → ℝ) (f : Fin r → ℝ[X]) : ℝ[X] := ∑ i, C (α i) * f i

/-- The level-0 polynomial layer. -/
noncomputable def layP0 {r₀ r₁ : ℕ} (n : ℝ) (α : Fin r₀ → ℝ) (β : Fin r₁ → ℝ) (ν : ℝ)
    (f : Fin r₀ → ℝ[X]) (h : Fin r₁ → ℝ[X]) : Fin r₀ → ℝ[X] :=
  fun i => f i + C (α i / ν) * (C (1 / n) * (X * bP α f + C (n ^ 2) * bP β h -
    X * (X * bP β h)) - bP α f)

/-- The level-1 polynomial layer. -/
noncomputable def layP1 {r₀ r₁ : ℕ} (n : ℝ) (α : Fin r₀ → ℝ) (β : Fin r₁ → ℝ) (ν : ℝ)
    (f : Fin r₀ → ℝ[X]) (h : Fin r₁ → ℝ[X]) : Fin r₁ → ℝ[X] :=
  fun j => h j + C (β j / ν) * (C (1 / n) * (bP α f - X * bP β h) - bP β h)

theorem eval_bP {r : ℕ} (α : Fin r → ℝ) (f : Fin r → ℝ[X]) (s : ℝ) :
    (bP α f).eval s = dot α (evalV f s) := by
  simp [bP, dot, evalV, eval_finsetSum]

theorem evalV_layP0 {r₀ r₁ : ℕ} (n : ℝ) (α : Fin r₀ → ℝ) (β : Fin r₁ → ℝ) (ν : ℝ)
    (f : Fin r₀ → ℝ[X]) (h : Fin r₁ → ℝ[X]) (s : ℝ) :
    evalV (layP0 n α β ν f h) s = lay0 n α β ν s (evalV f s) (evalV h s) := by
  funext i
  unfold evalV layP0 lay0 newB
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]
  rw [eval_bP, eval_bP]
  unfold evalV
  ring

theorem evalV_layP1 {r₀ r₁ : ℕ} (n : ℝ) (α : Fin r₀ → ℝ) (β : Fin r₁ → ℝ) (ν : ℝ)
    (f : Fin r₀ → ℝ[X]) (h : Fin r₁ → ℝ[X]) (s : ℝ) :
    evalV (layP1 n α β ν f h) s = lay1 n α β ν s (evalV f s) (evalV h s) := by
  funext j
  unfold evalV layP1 lay1 newV
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]
  rw [eval_bP, eval_bP]
  unfold evalV
  ring

/-- The form `Σ fᵢ² + (n² - X²) Σ hⱼ²`. -/
noncomputable def formP {r₀ r₁ : ℕ} (n : ℝ) (f : Fin r₀ → ℝ[X]) (h : Fin r₁ → ℝ[X]) : ℝ[X] :=
  ∑ i, f i ^ 2 + (C (n ^ 2) - X ^ 2) * ∑ j, h j ^ 2

theorem eval_formP {r₀ r₁ : ℕ} (n : ℝ) (f : Fin r₀ → ℝ[X]) (h : Fin r₁ → ℝ[X]) (s : ℝ) :
    (formP n f h).eval s = dot (evalV f s) (evalV f s) + (n ^ 2 - s ^ 2) *
      dot (evalV h s) (evalV h s) := by
  simp [formP, dot, evalV, eval_finsetSum, sq]

theorem formP_layP {r₀ r₁ : ℕ} {n : ℝ} (hn : n ≠ 0) {α : Fin r₀ → ℝ} {β : Fin r₁ → ℝ} {ν : ℝ}
    (hν : ν ≠ 0) (hα : dot α α = ν) (hβ : dot β β = ν) (f : Fin r₀ → ℝ[X]) (h : Fin r₁ → ℝ[X]) :
    formP n (layP0 n α β ν f h) (layP1 n α β ν f h) = formP n f h := by
  refine Polynomial.funext fun s => ?_
  rw [eval_formP, eval_formP, evalV_layP0, evalV_layP1]
  exact pair_layer hn hν hα hβ s _ _ _ _

/-! ### Coefficients -/

theorem coeff_sq_top {p : ℝ[X]} {e : ℕ} (hp : p.natDegree ≤ e) :
    (p ^ 2).coeff (e + e) = p.coeff e ^ 2 := by
  rw [pow_two, coeff_mul, Finset.sum_eq_single (e, e)]
  · ring
  · rintro ⟨a, b⟩ hab hne
    rw [HasAntidiagonal.mem_antidiagonal] at hab
    rcases lt_or_ge e a with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h), zero_mul]
    · have hb : e < b := by
        by_contra hb
        exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hb), mul_zero]
  · intro h
    exact (h (by simp)).elim

theorem coeff_sq_next {p : ℝ[X]} {d : ℕ} (hp : p.natDegree ≤ d + 1) :
    (p ^ 2).coeff (d + 1 + d) = 2 * (p.coeff (d + 1) * p.coeff d) := by
  rw [pow_two, coeff_mul, Finset.sum_eq_add (d + 1, d) (d, d + 1)]
  · ring
  · intro h
    simp only [Prod.mk.injEq] at h
    omega
  · rintro ⟨a, b⟩ hab ⟨h1, h2⟩
    rw [HasAntidiagonal.mem_antidiagonal] at hab
    rcases lt_or_ge (d + 1) a with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h), zero_mul]
    · have hb : d + 1 < b := by
        by_contra hb
        rcases Nat.lt_or_ge a (d + 1) with ha | ha
        · exact h2 (Prod.ext (by simp only; omega) (by simp only; omega))
        · exact h1 (Prod.ext (by simp only; omega) (by simp only; omega))
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hb), mul_zero]
  · intro h
    exact (h (by simp)).elim
  · intro h
    exact (h (by simp; omega)).elim

theorem coeff_sq_high {p : ℝ[X]} {e : ℕ} (hp : p.natDegree ≤ e) {k : ℕ} (hk : e + e < k) :
    (p ^ 2).coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_pow_le.trans (by omega)) hk)

theorem coeff_bP {r : ℕ} (α : Fin r → ℝ) (f : Fin r → ℝ[X]) (k : ℕ) :
    (bP α f).coeff k = ∑ i, α i * (f i).coeff k := by
  simp [bP, finsetSum_coeff, coeff_C_mul]

theorem natDegree_X_mul_le {p : ℝ[X]} {d : ℕ} (hp : p.natDegree ≤ d) :
    (X * p).natDegree ≤ d + 1 :=
  natDegree_mul_le.trans (by have := natDegree_X_le (R := ℝ); omega)

/-- The two top coefficients of the identity: `|α|² = |β|²` and `α · f_d = β · (X h)_d`. -/
theorem top_coeffs {r₀ r₁ : ℕ} {n : ℝ} {f : Fin r₀ → ℝ[X]} {h : Fin r₁ → ℝ[X]} {lam : ℝ} {d : ℕ}
    (hid : formP n f h = C lam) (hf : ∀ i, (f i).natDegree ≤ d + 1)
    (hh : ∀ j, (h j).natDegree ≤ d) :
    dot (fun j => (h j).coeff d) (fun j => (h j).coeff d) =
        dot (fun i => (f i).coeff (d + 1)) (fun i => (f i).coeff (d + 1)) ∧
      (bP (fun i => (f i).coeff (d + 1)) f).coeff d =
        (bP (fun j => (h j).coeff d) (fun j => X * h j)).coeff d := by
  have hX : ∀ j, (X * h j).natDegree ≤ d + 1 := fun j => natDegree_X_mul_le (hh j)
  have hsplit : formP n f h =
      ∑ i, f i ^ 2 + C (n ^ 2) * ∑ j, h j ^ 2 - ∑ j, (X * h j) ^ 2 := by
    simp only [formP, sub_mul, mul_pow, Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  have hc : ∀ k, (formP n f h).coeff k = ∑ i, (f i ^ 2).coeff k +
      n ^ 2 * ∑ j, (h j ^ 2).coeff k - ∑ j, ((X * h j) ^ 2).coeff k := by
    intro k
    rw [hsplit, coeff_sub, coeff_add, coeff_C_mul, finsetSum_coeff, finsetSum_coeff,
      finsetSum_coeff]
  refine ⟨?_, ?_⟩
  · have e := hc (d + 1 + (d + 1))
    rw [hid, coeff_C, if_neg (by omega)] at e
    simp only [coeff_sq_top (hf _), coeff_sq_top (hX _),
      coeff_sq_high (hh _) (show d + d < d + 1 + (d + 1) by omega), sum_const_zero,
      mul_zero, add_zero] at e
    unfold dot
    simp only [← sq]
    have hx : ∀ j, (X * h j).coeff (d + 1) = (h j).coeff d := fun j => coeff_X_mul _ _
    simp only [hx] at e
    linarith
  · have e := hc (d + 1 + d)
    rw [hid, coeff_C, if_neg (by omega)] at e
    simp only [coeff_sq_next (hf _), coeff_sq_next (hX _),
      coeff_sq_high (hh _) (show d + d < d + 1 + d by omega), sum_const_zero,
      mul_zero, add_zero] at e
    have hx : ∀ j, (X * h j).coeff (d + 1) = (h j).coeff d := fun j => coeff_X_mul _ _
    simp only [hx] at e
    rw [coeff_bP, coeff_bP]
    rw [← Finset.mul_sum, ← Finset.mul_sum] at e
    linarith

end RowChain

end ExactGapFamilyTwo
