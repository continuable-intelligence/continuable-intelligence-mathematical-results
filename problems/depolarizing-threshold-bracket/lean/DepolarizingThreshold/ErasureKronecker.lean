import DepolarizingThreshold.ErasureClosedForm

/-! Kronecker forms on two sites, and the Schwarz form of a channel whose kernel is a product.

For a Kraus family `K` on `ℂ² ⊗ ℂ³` whose kernel is a product
`χ_K(y, y', a, b) = κ_D(y₁, y'₁, a₁, b₁) κ_E(y₂, y'₂, a₂, b₂)` of real site kernels, the Schwarz
form `F(x, L) = xᴴ (Φ(L Lᴴ + Lᴴ L) - 2 Φ(L) Φ(L)ᴴ) x` is a Hermitian form in `z = x ⊗ conj L`,
written on the product of the site point sets `(a, y, w)` of the two sites:
`F = zᴴ (S₁(κ_D) ⊗ S₁(κ_E)) z + zᴴ (S₂(κ_D) ⊗ S₂(κ_E)) z - 2 zᴴ (S₃(κ_D) ⊗ S₃(κ_E)) z`
with the site matrices `S₁(κ)(σ, τ) = [w = w'] κ(y, y', a, b)`,
`S₂(κ)(σ, τ) = [y = y'] κ(w', w, a, b)`,
`S₃(κ)(σ, τ) = Σ_c κ(y, w, a, c) κ(y', w', b, c)` (`schwarzForm_eq`).

Tools for a certificate of positivity of such a form: the expansion of a Kronecker form in site
bases (`kronForm_expand`), the Gram expansion of a square of a label combination of Kronecker
products of site maps (`labelMap_gram`), the exchange of the matrix indices between the sides
`x ⊗ conj L` and `x ⊗ L` (`kronForm_swap`), the collapse of a double label sum on the pairs of one
type (`sum_sum_collapse`), and the arithmetic of the cubic field `ℚ(e)`, `e³ + 3e² - e - 1 = 0`, on
triples of rationals with a positivity test on a rational bracket (`ceval_cmul`,
`ceval_pos_of_lowerBound`).

Tactic marks: `decide`: none; `fin_cases`: none; `omega`: none.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

namespace HalfErasure

/-! ### The cubic field `ℚ(e)`, `e³ + 3e² - e - 1 = 0` -/

/-- Elements `a + b e + c e²` of `ℚ(e)`, `e³ + 3e² - e - 1 = 0`, as triples. -/
abbrev CubicExt := ℚ × ℚ × ℚ

/-- The product in `ℚ(e)`, reduced by `e³ = 1 + e - 3e²` and `e⁴ = -3 - 2e + 10e²`. -/
def cmul (a b : CubicExt) : CubicExt :=
  (a.1 * b.1 + (a.2.1 * b.2.2 + a.2.2 * b.2.1) - 3 * (a.2.2 * b.2.2),
    (a.1 * b.2.1 + a.2.1 * b.1) + (a.2.1 * b.2.2 + a.2.2 * b.2.1) - 2 * (a.2.2 * b.2.2),
    (a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1) - 3 * (a.2.1 * b.2.2 + a.2.2 * b.2.1) +
      10 * (a.2.2 * b.2.2))

/-- A rational multiple in `ℚ(e)`. -/
def cscale (c : ℚ) (a : CubicExt) : CubicExt := (c * a.1, c * a.2.1, c * a.2.2)

/-- The value `a + b η + c η²` at a real `η`. -/
noncomputable def ceval (η : ℝ) (a : CubicExt) : ℝ :=
  (a.1 : ℝ) + (a.2.1 : ℝ) * η + (a.2.2 : ℝ) * η ^ 2

theorem ceval_add (η : ℝ) (a b : CubicExt) : ceval η (a + b) = ceval η a + ceval η b := by
  simp only [ceval, Prod.fst_add, Prod.snd_add, Rat.cast_add]
  ring

theorem ceval_zero (η : ℝ) : ceval η 0 = 0 := by
  simp [ceval]

theorem ceval_cscale (η : ℝ) (c : ℚ) (a : CubicExt) : ceval η (cscale c a) = c * ceval η a := by
  simp only [ceval, cscale, Rat.cast_mul]
  ring

theorem ceval_sum {ι : Type*} (s : Finset ι) (η : ℝ) (f : ι → CubicExt) :
    ceval η (∑ i ∈ s, f i) = ∑ i ∈ s, ceval η (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ceval_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ceval_add, ih]

/-- Evaluation at a root of `η³ + 3η² - η - 1` is multiplicative. -/
theorem ceval_cmul {η : ℝ} (hη : η ^ 3 + 3 * η ^ 2 - η - 1 = 0) (a b : CubicExt) :
    ceval η (cmul a b) = ceval η a * ceval η b := by
  simp only [ceval, cmul]
  push_cast
  linear_combination (-((a.2.1 : ℝ) * b.2.2 + (a.2.2 : ℝ) * b.2.1) -
    (a.2.2 : ℝ) * b.2.2 * (η - 3)) * hη

/-- A lower bound of `a + b η + c η²` on `[lo, hi]` for `0 ≤ lo`. -/
def lowerBound (lo hi : ℚ) (a : CubicExt) : ℚ :=
  a.1 + min (a.2.1 * lo) (a.2.1 * hi) + min (a.2.2 * lo ^ 2) (a.2.2 * hi ^ 2)

theorem ceval_pos_of_lowerBound {lo hi : ℚ} {η : ℝ} (h0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ η)
    (hhi : η ≤ hi) {a : CubicExt} (ha : 0 < lowerBound lo hi a) : 0 < ceval η a := by
  have h0' : (0 : ℝ) ≤ lo := by exact_mod_cast h0
  have hb : min ((a.2.1 : ℝ) * lo) ((a.2.1 : ℝ) * hi) ≤ (a.2.1 : ℝ) * η := by
    rcases le_total 0 (a.2.1 : ℝ) with h | h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hlo h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hhi h)
  have hsq1 : (lo : ℝ) ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ h0' hlo 2
  have hsq2 : η ^ 2 ≤ (hi : ℝ) ^ 2 := pow_le_pow_left₀ (h0'.trans hlo) hhi 2
  have hc : min ((a.2.2 : ℝ) * lo ^ 2) ((a.2.2 : ℝ) * hi ^ 2) ≤ (a.2.2 : ℝ) * η ^ 2 := by
    rcases le_total 0 (a.2.2 : ℝ) with h | h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hsq1 h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hsq2 h)
  have ha' : (0 : ℝ) < ((lowerBound lo hi a : ℚ) : ℝ) := by exact_mod_cast ha
  simp only [lowerBound, Rat.cast_add, Rat.cast_min, Rat.cast_mul, Rat.cast_pow] at ha'
  simp only [ceval]
  linarith

/-! ### Kronecker forms on two sites -/

/-- The Hermitian form `zᴴ (X ⊗ Y) z` of a Kronecker product of site matrices. -/
noncomputable def kronForm {P Q : Type*} [Fintype P] [Fintype Q] (X : P → P → ℂ)
    (Y : Q → Q → ℂ) (z : P × Q → ℂ) : ℂ :=
  star z ⬝ᵥ ((of X ⊗ₖ of Y) *ᵥ z)

theorem kronForm_eq {P Q : Type*} [Fintype P] [Fintype Q] (X : P → P → ℂ) (Y : Q → Q → ℂ)
    (z : P × Q → ℂ) :
    kronForm X Y z = ∑ s, ∑ t, star (z s) * (X s.1 t.1 * Y s.2 t.2) * z t := by
  simp only [kronForm, dotProduct, mulVec, kroneckerMap_apply, of_apply, Pi.star_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  ring

/-- Reordering four sums: `Σ_s Σ_t Σ_g Σ_h = Σ_g Σ_h Σ_s Σ_t`. -/
theorem sum_comm_four {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℂ) :
    ∑ s, ∑ t, ∑ g, ∑ h, f s t g h = ∑ g, ∑ h, ∑ s, ∑ t, f s t g h := by
  calc ∑ s, ∑ t, ∑ g, ∑ h, f s t g h = ∑ s, ∑ g, ∑ t, ∑ h, f s t g h :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ s, ∑ g, ∑ h, ∑ t, f s t g h :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun g _ => Finset.sum_comm
    _ = ∑ g, ∑ s, ∑ h, ∑ t, f s t g h := Finset.sum_comm
    _ = ∑ g, ∑ h, ∑ s, ∑ t, f s t g h := Finset.sum_congr rfl fun g _ => Finset.sum_comm

/-- Expansion of a Kronecker form in site bases: `c_X X = Σ_g a_g B_g` and `c_Y Y = Σ_h b_h C_h`
give `c_X c_Y zᴴ (X ⊗ Y) z = Σ_{g,h} a_g b_h zᴴ (B_g ⊗ C_h) z`. -/
theorem kronForm_expand {P Q G H : Type*} [Fintype P] [Fintype Q] [Fintype G] [Fintype H]
    (cX cY : ℂ) (X : P → P → ℂ) (Y : Q → Q → ℂ) (a : G → ℂ) (B : G → P → P → ℂ) (b : H → ℂ)
    (C : H → Q → Q → ℂ) (hX : ∀ σ τ, cX * X σ τ = ∑ g, a g * B g σ τ)
    (hY : ∀ σ τ, cY * Y σ τ = ∑ h, b h * C h σ τ) (z : P × Q → ℂ) :
    cX * cY * kronForm X Y z = ∑ g, ∑ h, a g * b h * kronForm (B g) (C h) z := by
  have e : ∀ s t : P × Q, cX * cY * (star (z s) * (X s.1 t.1 * Y s.2 t.2) * z t) =
      ∑ g, ∑ h, a g * b h * (star (z s) * (B g s.1 t.1 * C h s.2 t.2) * z t) := by
    intro s t
    have e1 : cX * cY * (star (z s) * (X s.1 t.1 * Y s.2 t.2) * z t) =
        star (z s) * ((cX * X s.1 t.1) * (cY * Y s.2 t.2)) * z t := by ring
    rw [e1, hX, hY, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun h _ => by ring
  simp only [kronForm_eq, Finset.mul_sum, e]
  rw [sum_comm_four]

/-- `(A z)ᴴ (B z) = zᴴ (Aᴴ B) z`. -/
theorem star_mulVec_dot_mulVec' {κ ρ : Type*} [Fintype κ] [Fintype ρ] (A B : Matrix ρ κ ℂ)
    (z : κ → ℂ) : star (A *ᵥ z) ⬝ᵥ (B *ᵥ z) = star z ⬝ᵥ ((Aᴴ * B) *ᵥ z) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- The label combination `Σ_{a,b} l(a, b) V_a ⊗ W_b` of Kronecker products of site maps. -/
noncomputable def labelMap {P Q OD OE Λ M : Type*} [Fintype Λ] [Fintype M]
    (VD : Λ → OD → P → ℂ) (VE : M → OE → Q → ℂ) (l : Λ → M → ℂ) :
    Matrix (OD × OE) (P × Q) ℂ :=
  ∑ a, ∑ b, l a b • (of (VD a) ⊗ₖ of (VE b))

theorem conjTranspose_of_mul_of {P O : Type*} [Fintype O] (V W : O → P → ℂ) :
    (of V)ᴴ * of W = of fun σ τ => ∑ o, star (V o σ) * W o τ := by
  ext σ τ
  simp only [mul_apply, conjTranspose_apply, of_apply]

/-- The Gram expansion of the square of a label combination. -/
theorem labelMap_gram {P Q OD OE Λ M : Type*} [Fintype P] [Fintype Q] [Fintype OD]
    [Fintype OE] [Fintype Λ] [Fintype M] (VD : Λ → OD → P → ℂ) (VE : M → OE → Q → ℂ)
    (l : Λ → M → ℂ) (z : P × Q → ℂ) :
    star (labelMap VD VE l *ᵥ z) ⬝ᵥ (labelMap VD VE l *ᵥ z) =
      ∑ a, ∑ b, ∑ a', ∑ b', star (l a b) * l a' b' *
        kronForm (fun σ τ => ∑ o, star (VD a o σ) * VD a' o τ)
          (fun σ τ => ∑ o, star (VE b o σ) * VE b' o τ) z := by
  rw [star_mulVec_dot_mulVec']
  simp only [labelMap, conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, conjTranspose_kronecker, ← mul_kronecker_mul,
    conjTranspose_of_mul_of, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
    smul_eq_mul, kronForm]
  simp only [Finset.mul_sum]
  refine (sum_comm_four _).trans ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
  ring

/-- Collapse of a double label sum on the pairs of one type: if `F a b = 0` whenever the types of
`a` and `b` differ, and `g ↦ (p₁ g, p₂ g)` is a bijection onto the pairs of one type, then
`Σ_{a,b} F a b = Σ_g F (p₁ g) (p₂ g)`. -/
theorem sum_sum_collapse {n m r : ℕ} (ty : Fin n → Fin r) (p₁ p₂ : Fin m → Fin n)
    (idx : Fin n → Fin n → Fin m) (hidx : ∀ g, idx (p₁ g) (p₂ g) = g)
    (hp : ∀ a b, ty a = ty b → p₁ (idx a b) = a ∧ p₂ (idx a b) = b)
    (hty : ∀ g, ty (p₁ g) = ty (p₂ g)) (F : Fin n → Fin n → ℂ)
    (hF : ∀ a b, ty a ≠ ty b → F a b = 0) :
    ∑ a, ∑ b, F a b = ∑ g, F (p₁ g) (p₂ g) := by
  have h1 : ∑ a, ∑ b, F a b =
      ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => ty q.1 = ty q.2), F q.1 q.2 := by
    rw [Finset.sum_filter_of_ne fun q _ hq => by_contra fun h => hq (hF q.1 q.2 h)]
    exact (Fintype.sum_prod_type' F).symm
  rw [h1]
  refine Finset.sum_nbij' (fun q => idx q.1 q.2) (fun g => (p₁ g, p₂ g)) (fun _ _ =>
    Finset.mem_univ _) (fun g _ => by simp [hty g]) (fun q hq => ?_) (fun g _ => hidx g)
    (fun q hq => ?_)
  · obtain ⟨e1, e2⟩ := hp q.1 q.2 (by simpa using hq)
    exact Prod.ext e1 e2
  · obtain ⟨e1, e2⟩ := hp q.1 q.2 (by simpa using hq)
    simp only [e1, e2]

/-! ### Two sites: `ℂ²` and `ℂ³` -/

/-- A point `(a, y, w)` of the qubit site: an input index and the row and column of a matrix
entry. -/
abbrev DepPoint := Fin 2 × Fin 2 × Fin 2

/-- A point `(a, y, w)` of the qutrit site. -/
abbrev FlagPoint := Fin 3 × Fin 3 × Fin 3

/-- The vector `x ⊗ conj L` on the product of the site points. -/
noncomputable def liftConj (x : Fin 2 × Fin 3 → ℂ) (L : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ)
    (s : DepPoint × FlagPoint) : ℂ :=
  x (s.1.1, s.2.1) * star (L (s.1.2.1, s.2.2.1) (s.1.2.2, s.2.2.2))

/-- The vector `x ⊗ L` on the product of the site points. -/
noncomputable def liftPlain (x : Fin 2 × Fin 3 → ℂ)
    (L : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) (s : DepPoint × FlagPoint) : ℂ :=
  x (s.1.1, s.2.1) * L (s.1.2.1, s.2.2.1) (s.1.2.2, s.2.2.2)

/-- A sum over pairs of site points as a sum over the three coordinates `(a, y, w)`. -/
theorem sum_points (h : DepPoint × FlagPoint → ℂ) :
    ∑ s, h s = ∑ a : Fin 2 × Fin 3, ∑ y : Fin 2 × Fin 3, ∑ w : Fin 2 × Fin 3,
      h ((a.1, y.1, w.1), (a.2, y.2, w.2)) := by
  let e : DepPoint × FlagPoint ≃ (Fin 2 × Fin 3) × (Fin 2 × Fin 3) × (Fin 2 × Fin 3) :=
    { toFun := fun s => ((s.1.1, s.2.1), (s.1.2.1, s.2.2.1), (s.1.2.2, s.2.2.2))
      invFun := fun p => ((p.1.1, p.2.1.1, p.2.2.1), (p.1.2, p.2.1.2, p.2.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e h (fun p => h ((p.1.1, p.2.1.1, p.2.2.1), (p.1.2, p.2.1.2, p.2.2.2)))
    fun _ => rfl, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _

/-- The same with the last two coordinates exchanged. -/
theorem sum_points' (h : DepPoint × FlagPoint → ℂ) :
    ∑ s, h s = ∑ a : Fin 2 × Fin 3, ∑ w : Fin 2 × Fin 3, ∑ y : Fin 2 × Fin 3,
      h ((a.1, y.1, w.1), (a.2, y.2, w.2)) := by
  rw [sum_points]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The involution `(s, t) ↦ ((a_s, (y, w)_t), (a_t, (y, w)_s))` on both sites at once. -/
theorem sum_swap_points (h : DepPoint × FlagPoint → DepPoint × FlagPoint → ℂ) :
    ∑ s, ∑ t, h s t = ∑ s : DepPoint × FlagPoint, ∑ t : DepPoint × FlagPoint,
      h ((s.1.1, t.1.2), (s.2.1, t.2.2)) ((t.1.1, s.1.2), (t.2.1, s.2.2)) := by
  let e : (DepPoint × FlagPoint) × (DepPoint × FlagPoint) ≃
      (DepPoint × FlagPoint) × (DepPoint × FlagPoint) :=
    { toFun := fun p => (((p.1.1.1, p.2.1.2), (p.1.2.1, p.2.2.2)),
        ((p.2.1.1, p.1.1.2), (p.2.2.1, p.1.2.2)))
      invFun := fun p => (((p.1.1.1, p.2.1.2), (p.1.2.1, p.2.2.2)),
        ((p.2.1.1, p.1.1.2), (p.2.2.1, p.1.2.2)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- The form on the side `x ⊗ L` is the form on the side `x ⊗ conj L` with the site matrices
exchanged: `Γ X (σ, τ) = X ((a_σ, (y, w)_τ), (a_τ, (y, w)_σ))`. -/
theorem kronForm_swap (x : Fin 2 × Fin 3 → ℂ) (L : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ)
    (X : DepPoint → DepPoint → ℂ) (Y : FlagPoint → FlagPoint → ℂ) :
    kronForm X Y (liftPlain x L) =
      kronForm (fun σ τ => X (σ.1, τ.2) (τ.1, σ.2)) (fun σ τ => Y (σ.1, τ.2) (τ.1, σ.2))
        (liftConj x L) := by
  rw [kronForm_eq, kronForm_eq, sum_swap_points]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [liftConj, liftPlain, star_mul', star_star]
  ring

/-! ### Site matrices of a kernel -/

section Sites

variable {R : Type*} {n : ℕ}

/-- `S₁(κ)(σ, τ) = [w = w'] κ(y, y', a, b)`, the site matrix of `xᴴ Φ(L Lᴴ) x`. -/
def siteOne [Zero R] (κ : Fin n → Fin n → Fin n → Fin n → R) (σ τ : Fin n × Fin n × Fin n) : R :=
  if σ.2.2 = τ.2.2 then κ σ.2.1 τ.2.1 σ.1 τ.1 else 0

/-- `S₂(κ)(σ, τ) = [y = y'] κ(w', w, a, b)`, the site matrix of `xᴴ Φ(Lᴴ L) x`. -/
def siteTwo [Zero R] (κ : Fin n → Fin n → Fin n → Fin n → R) (σ τ : Fin n × Fin n × Fin n) : R :=
  if σ.2.1 = τ.2.1 then κ τ.2.2 σ.2.2 σ.1 τ.1 else 0

/-- `S₃(κ, κ')(σ, τ) = Σ_c κ(y, w, a, c) κ'(y', w', b, c)`, the site matrix of `|Φ(L)ᴴ x|²`. -/
def siteThree [CommSemiring R] (κ κ' : Fin n → Fin n → Fin n → Fin n → R)
    (σ τ : Fin n × Fin n × Fin n) : R :=
  ∑ c, κ σ.2.1 σ.2.2 σ.1 c * κ' τ.2.1 τ.2.2 τ.1 c

end Sites

/-! ### The Schwarz form of a product kernel -/

section ProductKernel

variable {ι : Type*} [Fintype ι] (K : ι → Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ)

/-- The quadratic form of `Φ(X)` in kernel form. -/
theorem dot_adjointMap (X : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) (x : Fin 2 × Fin 3 → ℂ) :
    star x ⬝ᵥ (adjointMap K X *ᵥ x) =
      ∑ a, ∑ b, ∑ y, ∑ y', star (x a) * x b * X y y' * heisKernel K y y' a b := by
  simp only [dotProduct, mulVec, adjointMap_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- Reordering four sums, first pattern. -/
theorem sum_perm_one {A : Type*} [Fintype A] (g : A → A → A → A → ℂ) :
    ∑ y, ∑ w, ∑ b, ∑ y', g y w b y' = ∑ b, ∑ y, ∑ y', ∑ w, g y w b y' := by
  calc ∑ y, ∑ w, ∑ b, ∑ y', g y w b y' = ∑ y, ∑ b, ∑ w, ∑ y', g y w b y' :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ b, ∑ y, ∑ w, ∑ y', g y w b y' := Finset.sum_comm
    _ = ∑ b, ∑ y, ∑ y', ∑ w, g y w b y' :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm

/-- Reordering four sums, second pattern. -/
theorem sum_perm_two {A : Type*} [Fintype A] (g : A → A → A → A → ℂ) :
    ∑ w, ∑ y, ∑ b, ∑ w', g w y b w' = ∑ b, ∑ w', ∑ w, ∑ y, g w y b w' := by
  calc ∑ w, ∑ y, ∑ b, ∑ w', g w y b w' = ∑ w, ∑ b, ∑ y, ∑ w', g w y b w' :=
        Finset.sum_congr rfl fun w _ => Finset.sum_comm
    _ = ∑ b, ∑ w, ∑ y, ∑ w', g w y b w' := Finset.sum_comm
    _ = ∑ b, ∑ w', ∑ w, ∑ y, g w y b w' := Finset.sum_congr rfl fun b _ => by
        calc ∑ w, ∑ y, ∑ w', g w y b w' = ∑ w, ∑ w', ∑ y, g w y b w' :=
              Finset.sum_congr rfl fun w _ => Finset.sum_comm
          _ = ∑ w', ∑ w, ∑ y, g w y b w' := Finset.sum_comm

variable (κD : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) (κE : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ)

/-- The form of `S₁(κ_D) ⊗ S₁(κ_E)` is `xᴴ Φ(L Lᴴ) x` for the product kernel, in kernel form. -/
theorem form_siteOne (x : Fin 2 × Fin 3 → ℂ) (L : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) :
    kronForm (siteOne κD) (siteOne κE) (liftConj x L) =
      ∑ a, ∑ b, ∑ y, ∑ y', star (x a) * x b * (L * Lᴴ) y y' *
        (κD y.1 y'.1 a.1 b.1 * κE y.2 y'.2 a.2 b.2) := by
  have hp : ∀ a y w b y' w' : Fin 2 × Fin 3,
      siteOne κD (a.1, y.1, w.1) (b.1, y'.1, w'.1) * siteOne κE (a.2, y.2, w.2) (b.2, y'.2, w'.2) =
        if w = w' then κD y.1 y'.1 a.1 b.1 * κE y.2 y'.2 a.2 b.2 else 0 := by
    intro a y w b y' w'
    simp only [siteOne]
    by_cases h1 : w.1 = w'.1 <;> by_cases h2 : w.2 = w'.2 <;> simp [h1, h2, Prod.ext_iff]
  simp only [kronForm_eq, sum_points, liftConj, hp]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [mul_apply, conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_perm_one]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun w _ => ?_
  simp only [star_mul', star_star, Prod.mk.eta]
  ring

/-- The form of `S₂(κ_D) ⊗ S₂(κ_E)` is `xᴴ Φ(Lᴴ L) x` for the product kernel, in kernel form. -/
theorem form_siteTwo (x : Fin 2 × Fin 3 → ℂ) (L : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) :
    kronForm (siteTwo κD) (siteTwo κE) (liftConj x L) =
      ∑ a, ∑ b, ∑ y, ∑ y', star (x a) * x b * (Lᴴ * L) y y' *
        (κD y.1 y'.1 a.1 b.1 * κE y.2 y'.2 a.2 b.2) := by
  have hp : ∀ a y w b y' w' : Fin 2 × Fin 3,
      siteTwo κD (a.1, y.1, w.1) (b.1, y'.1, w'.1) * siteTwo κE (a.2, y.2, w.2) (b.2, y'.2, w'.2) =
        if y = y' then κD w'.1 w.1 a.1 b.1 * κE w'.2 w.2 a.2 b.2 else 0 := by
    intro a y w b y' w'
    simp only [siteTwo]
    by_cases h1 : y.1 = y'.1 <;> by_cases h2 : y.2 = y'.2 <;> simp [h1, h2, Prod.ext_iff]
  simp only [kronForm_eq, sum_points', liftConj, hp]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [mul_apply, conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_perm_two]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun w' _ =>
    Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [star_mul', star_star, Prod.mk.eta]
  ring

/-- The product kernel from a site point to an output `c`. -/
def pointKernel (s : DepPoint × FlagPoint) (c : Fin 2 × Fin 3) : ℂ :=
  κD s.1.2.1 s.1.2.2 s.1.1 c.1 * κE s.2.2.1 s.2.2.2 s.2.1 c.2

/-- The form of `S₃(κ_D, κ_D) ⊗ S₃(κ_E, κ_E)` is `Σ_c |Σ_s z_s k(s, c)|²` for real kernels. -/
theorem form_siteThree (hD : ∀ y y' a b, star (κD y y' a b) = κD y y' a b)
    (hE : ∀ y y' a b, star (κE y y' a b) = κE y y' a b) (z : DepPoint × FlagPoint → ℂ) :
    kronForm (siteThree κD κD) (siteThree κE κE) z =
      ∑ c, star (∑ s, z s * pointKernel κD κE s c) * ∑ t, z t * pointKernel κD κE t c := by
  have hk : ∀ s t : DepPoint × FlagPoint, siteThree κD κD s.1 t.1 * siteThree κE κE s.2 t.2 =
      ∑ c, pointKernel κD κE s c * pointKernel κD κE t c := by
    intro s t
    simp only [siteThree, pointKernel, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    ring
  have hs : ∀ s c, star (pointKernel κD κE s c) = pointKernel κD κE s c := by
    intro s c
    simp only [pointKernel, star_mul', hD, hE]
  have hr : ∀ c, star (∑ s, z s * pointKernel κD κE s c) * ∑ t, z t * pointKernel κD κE t c =
      ∑ s, ∑ t, star (z s) * (pointKernel κD κE s c * pointKernel κD κE t c) * z t := by
    intro c
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [star_mul', hs]
    ring
  simp only [hr]
  simp only [kronForm_eq, hk, Finset.mul_sum, Finset.sum_mul]
  calc ∑ s, ∑ t, ∑ c, star (z s) * (pointKernel κD κE s c * pointKernel κD κE t c) * z t =
        ∑ s, ∑ c, ∑ t, star (z s) * (pointKernel κD κE s c * pointKernel κD κE t c) * z t :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- `Φ(L)ᴴ x = Σ_s z_s k(s, ·)` for a real product kernel. -/
theorem conjTranspose_adjointMap_mulVec
    (hK : ∀ y y' a b, heisKernel K y y' a b = κD y.1 y'.1 a.1 b.1 * κE y.2 y'.2 a.2 b.2)
    (hD : ∀ y y' a b, star (κD y y' a b) = κD y y' a b)
    (hE : ∀ y y' a b, star (κE y y' a b) = κE y y' a b)
    (x : Fin 2 × Fin 3 → ℂ) (L : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) (c : Fin 2 × Fin 3) :
    ((adjointMap K L)ᴴ *ᵥ x) c = ∑ s, liftConj x L s * pointKernel κD κE s c := by
  simp only [mulVec, dotProduct, conjTranspose_apply, adjointMap_apply, hK, star_sum, star_mul',
    hD, hE, Finset.sum_mul, sum_points, liftConj, pointKernel, Prod.mk.eta]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun w _ => ?_
  ring

/-- The Schwarz form of a channel with a real product kernel as a combination of Kronecker
forms in `x ⊗ conj L`. -/
theorem schwarzForm_eq
    (hK : ∀ y y' a b, heisKernel K y y' a b = κD y.1 y'.1 a.1 b.1 * κE y.2 y'.2 a.2 b.2)
    (hD : ∀ y y' a b, star (κD y y' a b) = κD y y' a b)
    (hE : ∀ y y' a b, star (κE y y' a b) = κE y y' a b)
    (x : Fin 2 × Fin 3 → ℂ) (L : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) :
    star x ⬝ᵥ ((adjointMap K (L * Lᴴ + Lᴴ * L) -
        (2 : ℂ) • (adjointMap K L * (adjointMap K L)ᴴ)) *ᵥ x) =
      kronForm (siteOne κD) (siteOne κE) (liftConj x L) +
        kronForm (siteTwo κD) (siteTwo κE) (liftConj x L) -
          2 * kronForm (siteThree κD κD) (siteThree κE κE) (liftConj x L) := by
  have e3 : star x ⬝ᵥ ((adjointMap K L * (adjointMap K L)ᴴ) *ᵥ x) =
      star ((adjointMap K L)ᴴ *ᵥ x) ⬝ᵥ ((adjointMap K L)ᴴ *ᵥ x) := by
    rw [star_mulVec_dot_mulVec', conjTranspose_conjTranspose]
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, adjointMap_add, add_mulVec,
    dotProduct_add, e3, dot_adjointMap, dot_adjointMap, form_siteOne, form_siteTwo,
    form_siteThree κD κE hD hE]
  simp only [hK, dotProduct, Pi.star_apply,
    conjTranspose_adjointMap_mulVec K κD κE hK hD hE, smul_eq_mul]

end ProductKernel

end HalfErasure

end DepolarizingThreshold
