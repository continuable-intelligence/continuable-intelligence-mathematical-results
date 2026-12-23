import CasasAlveroThreeTerm.Lines

set_option autoImplicit false

/-!
# The normal form of the stratum (scale fixed at the condition-1 root)

A Casas-Alvero polynomial of the stratum has nonzero roots `θ₁, θ₂, θ₃`, `θ_k` realising the
condition of index `m_k` (`hasCasasAlveroProperty_threeTerm_iff_lin`). The condition of index `m₁`
is a binomial, so it fixes `a θ₁^(-m₁) = -C(d, m₁)`. Dividing every equation at `θ_k` by `θ_k^d` and
writing `λ_k = θ₁ / θ_k`, `β' = b θ₁^(-m₂)`, `γ' = c θ₁^(-m₃)`, the whole stratum becomes one system
of five equations in four unknowns `β', γ', λ₂, λ₃` with integer (binomial) coefficients
(`NormalForm`), and `Statement` is exactly its unsolvability (`statement_iff_normalForm`).
The scenarios are the coincidences of `1, λ₂, λ₃`: `T1` is `λ₂ = λ₃ = 1`,
`T2a` is `λ₂ = 1`, `T2b` is `λ₃ = 1`, `T2c` is `λ₂ = λ₃`, `T3` is `1, λ₂, λ₃` pairwise distinct.
-/

namespace CasasAlveroThreeTerm

open Polynomial

/-- The normal form of the stratum: `β' + γ' = c01 - 1`; at `λ₂` the condition of index `m₂` and
the root equation; at `λ₃` the condition of index `m₃` and the root equation
(`c0k = C(d, m_k)`, `cjk = C(d - m_j, m_k - m_j)`, written as `C(·, d - m_k)`). -/
def NormalForm (K : Type) [Field K] (d m₁ m₂ m₃ : ℕ) : Prop :=
  ∃ β' γ' l₂ l₃ : K, β' ≠ 0 ∧ γ' ≠ 0 ∧ l₂ ≠ 0 ∧ l₃ ≠ 0 ∧
    β' + γ' = (d.choose (d - m₁) : K) - 1 ∧
    (d.choose (d - m₂) : K) - ((d - m₁).choose (d - m₂) : K) * d.choose (d - m₁) * l₂ ^ m₁
      + β' * l₂ ^ m₂ = 0 ∧
    1 - (d.choose (d - m₁) : K) * l₂ ^ m₁ + β' * l₂ ^ m₂ + γ' * l₂ ^ m₃ = 0 ∧
    (d.choose (d - m₃) : K) - ((d - m₁).choose (d - m₃) : K) * d.choose (d - m₁) * l₃ ^ m₁
      + ((d - m₂).choose (d - m₃) : K) * β' * l₃ ^ m₂ + γ' * l₃ ^ m₃ = 0 ∧
    1 - (d.choose (d - m₁) : K) * l₃ ^ m₁ + β' * l₃ ^ m₂ + γ' * l₃ ^ m₃ = 0

variable {K : Type} [Field K] {d : ℕ}

/-- `x θ^(d-m) = θ^d · (x θ₁^(-m)) · (θ₁/θ)^m` for nonzero `θ₁, θ` and `m ≤ d`. -/
lemma mul_pow_sub_eq {θ₁ θ : K} (h₁ : θ₁ ≠ 0) (h : θ ≠ 0) {m : ℕ} (hm : m ≤ d) (x : K) :
    x * θ ^ (d - m) = θ ^ d * ((x / θ₁ ^ m) * (θ₁ / θ) ^ m) := by
  rw [div_pow, pow_sub₀ θ h hm]
  field_simp

/-- `θ^(d-m) = θ^d · l^m` for `θ = l⁻¹` and `m ≤ d`. -/
lemma inv_pow_sub_eq {l : K} (h : l ≠ 0) {m : ℕ} (hm : m ≤ d) :
    l⁻¹ ^ (d - m) = l⁻¹ ^ d * l ^ m := by
  rw [pow_sub₀ _ (inv_ne_zero h) hm, inv_pow, inv_pow, inv_inv]

variable {m₁ m₂ m₃ : ℕ}

/-- A Casas-Alvero polynomial of the stratum gives a solution of the normal form. -/
theorem normalForm_of_hasCA [CharZero K] {a b c : K} (h1 : 2 ≤ m₁) (h12 : m₁ < m₂)
    (h23 : m₂ < m₃) (h3 : m₃ ≤ d - 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hCA : HasCasasAlveroProperty (threeTerm d m₁ m₂ m₃ a b c)) : NormalForm K d m₁ m₂ m₃ := by
  obtain ⟨⟨θ₁, h₁, F₁, D₁⟩, ⟨θ₂, h₂, F₂, D₂⟩, ⟨θ₃, h₃, F₃, D₃⟩⟩ :=
    (hasCasasAlveroProperty_threeTerm_iff_lin h1 h12 h23 h3 ha hb hc).1 hCA
  have hm₁ : m₁ ≤ d := by omega
  have hm₂ : m₂ ≤ d := by omega
  have hm₃ : m₃ ≤ d := by omega
  set A : K := a / θ₁ ^ m₁ with hA
  set β' : K := b / θ₁ ^ m₂ with hβ'
  set γ' : K := c / θ₁ ^ m₃ with hγ'
  set c01 : K := (d.choose (d - m₁) : K)
  have hAc : A = -c01 := by
    rw [mul_pow_sub_eq h₁ h₁ hm₁ a, div_self h₁, one_pow, mul_one] at D₁
    have : θ₁ ^ d * (c01 + A) = 0 := by linear_combination D₁
    have h0 := (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ h₁)
    linear_combination h0
  -- the root equation at `θ`, divided by `θ^d`
  have hF : ∀ θ : K, θ ≠ 0 →
      θ ^ d + a * θ ^ (d - m₁) + b * θ ^ (d - m₂) + c * θ ^ (d - m₃) = 0 →
      1 - c01 * (θ₁ / θ) ^ m₁ + β' * (θ₁ / θ) ^ m₂ + γ' * (θ₁ / θ) ^ m₃ = 0 := by
    intro θ hθ hFθ
    rw [mul_pow_sub_eq h₁ hθ hm₁ a, mul_pow_sub_eq h₁ hθ hm₂ b,
      mul_pow_sub_eq h₁ hθ hm₃ c] at hFθ
    have : θ ^ d * (1 - c01 * (θ₁ / θ) ^ m₁ + β' * (θ₁ / θ) ^ m₂ + γ' * (θ₁ / θ) ^ m₃) = 0 := by
      rw [← hA, ← hβ', ← hγ'] at hFθ
      linear_combination hFθ - θ ^ d * (θ₁ / θ) ^ m₁ * hAc
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hθ)
  refine ⟨β', γ', θ₁ / θ₂, θ₁ / θ₃, div_ne_zero hb (pow_ne_zero _ h₁),
    div_ne_zero hc (pow_ne_zero _ h₁), div_ne_zero h₁ h₂, div_ne_zero h₁ h₃, ?_, ?_,
    hF θ₂ h₂ F₂, ?_, hF θ₃ h₃ F₃⟩
  · have := hF θ₁ h₁ F₁
    simp only [div_self h₁, one_pow, mul_one] at this
    linear_combination this
  · rw [mul_pow_sub_eq h₁ h₂ hm₁ a, mul_pow_sub_eq h₁ h₂ hm₂ b] at D₂
    have : θ₂ ^ d * ((d.choose (d - m₂) : K) - ((d - m₁).choose (d - m₂) : K) * c01
        * (θ₁ / θ₂) ^ m₁ + β' * (θ₁ / θ₂) ^ m₂) = 0 := by
      rw [← hA, ← hβ'] at D₂
      linear_combination D₂ - ((d - m₁).choose (d - m₂) : K) * θ₂ ^ d * (θ₁ / θ₂) ^ m₁ * hAc
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ h₂)
  · rw [mul_pow_sub_eq h₁ h₃ hm₁ a, mul_pow_sub_eq h₁ h₃ hm₂ b,
      mul_pow_sub_eq h₁ h₃ hm₃ c] at D₃
    have : θ₃ ^ d * ((d.choose (d - m₃) : K) - ((d - m₁).choose (d - m₃) : K) * c01
        * (θ₁ / θ₃) ^ m₁ + ((d - m₂).choose (d - m₃) : K) * β' * (θ₁ / θ₃) ^ m₂
        + γ' * (θ₁ / θ₃) ^ m₃) = 0 := by
      rw [← hA, ← hβ', ← hγ'] at D₃
      linear_combination D₃ - ((d - m₁).choose (d - m₃) : K) * θ₃ ^ d * (θ₁ / θ₃) ^ m₁ * hAc
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ h₃)

/-- A solution of the normal form gives a Casas-Alvero polynomial of the stratum:
`threeTerm d m₁ m₂ m₃ (-C(d, m₁)) β' γ'` with roots `1, l₂⁻¹, l₃⁻¹`. -/
theorem hasCA_of_normalForm [CharZero K] (h1 : 2 ≤ m₁) (h12 : m₁ < m₂) (h23 : m₂ < m₃)
    (h3 : m₃ ≤ d - 1) {β' γ' l₂ l₃ : K} (hβ' : β' ≠ 0) (hγ' : γ' ≠ 0) (hl₂ : l₂ ≠ 0)
    (hl₃ : l₃ ≠ 0) (N1 : β' + γ' = (d.choose (d - m₁) : K) - 1)
    (N2a : (d.choose (d - m₂) : K) - ((d - m₁).choose (d - m₂) : K) * d.choose (d - m₁) * l₂ ^ m₁
      + β' * l₂ ^ m₂ = 0)
    (N2b : 1 - (d.choose (d - m₁) : K) * l₂ ^ m₁ + β' * l₂ ^ m₂ + γ' * l₂ ^ m₃ = 0)
    (N3a : (d.choose (d - m₃) : K) - ((d - m₁).choose (d - m₃) : K) * d.choose (d - m₁) * l₃ ^ m₁
      + ((d - m₂).choose (d - m₃) : K) * β' * l₃ ^ m₂ + γ' * l₃ ^ m₃ = 0)
    (N3b : 1 - (d.choose (d - m₁) : K) * l₃ ^ m₁ + β' * l₃ ^ m₂ + γ' * l₃ ^ m₃ = 0) :
    HasCasasAlveroProperty
      (threeTerm d m₁ m₂ m₃ (-(d.choose (d - m₁) : K)) β' γ') := by
  have hm₁ : m₁ ≤ d := by omega
  have hm₂ : m₂ ≤ d := by omega
  have hm₃ : m₃ ≤ d := by omega
  have hc01 : (d.choose (d - m₁) : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hF : ∀ l : K, l ≠ 0 →
      1 - (d.choose (d - m₁) : K) * l ^ m₁ + β' * l ^ m₂ + γ' * l ^ m₃ = 0 →
      l⁻¹ ^ d + -(d.choose (d - m₁) : K) * l⁻¹ ^ (d - m₁) + β' * l⁻¹ ^ (d - m₂)
        + γ' * l⁻¹ ^ (d - m₃) = 0 := by
    intro l hl e
    rw [inv_pow_sub_eq hl hm₁, inv_pow_sub_eq hl hm₂, inv_pow_sub_eq hl hm₃]
    linear_combination l⁻¹ ^ d * e
  refine (hasCasasAlveroProperty_threeTerm_iff_lin h1 h12 h23 h3 (neg_ne_zero.2 hc01) hβ'
    hγ').2 ⟨⟨1, one_ne_zero, ?_, ?_⟩, ⟨l₂⁻¹, inv_ne_zero hl₂, hF l₂ hl₂ N2b, ?_⟩,
    ⟨l₃⁻¹, inv_ne_zero hl₃, hF l₃ hl₃ N3b, ?_⟩⟩
  · simp only [one_pow, mul_one]; linear_combination N1
  · simp only [one_pow, mul_one]; ring
  · rw [inv_pow_sub_eq hl₂ hm₁, inv_pow_sub_eq hl₂ hm₂]
    linear_combination l₂⁻¹ ^ d * N2a
  · rw [inv_pow_sub_eq hl₃ hm₁, inv_pow_sub_eq hl₃ hm₂, inv_pow_sub_eq hl₃ hm₃]
    linear_combination l₃⁻¹ ^ d * N3a

/-- **Normal form of the statement.** `Statement` holds exactly when the normal form has no
solution for any tuple `2 ≤ m₁ < m₂ < m₃ ≤ d - 1` over any algebraically closed field of
characteristic zero. -/
theorem statement_iff_normalForm :
    Statement ↔ ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (d m₁ m₂ m₃ : ℕ),
      2 ≤ m₁ → m₁ < m₂ → m₂ < m₃ → m₃ ≤ d - 1 → ¬ NormalForm K d m₁ m₂ m₃ := by
  constructor
  · intro hS K _ _ _ d m₁ m₂ m₃ h1 h12 h23 h3 ⟨β', γ', l₂, l₃, hβ', hγ', hl₂, hl₃, N1, N2a, N2b,
      N3a, N3b⟩
    have hc01 : (d.choose (d - m₁) : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    exact hS K d m₁ m₂ m₃ _ β' γ' h1 h12 h23 h3 (neg_ne_zero.2 hc01) hβ' hγ'
      (hasCA_of_normalForm h1 h12 h23 h3 hβ' hγ' hl₂ hl₃ N1 N2a N2b N3a N3b)
  · intro hN K _ _ _ d m₁ m₂ m₃ a b c h1 h12 h23 h3 ha hb hc hCA
    exact hN K d m₁ m₂ m₃ h1 h12 h23 h3 (normalForm_of_hasCA h1 h12 h23 h3 ha hb hc hCA)

/-- `W(λ) = c12 c01 λ^(m₁) - c02`: the value of `β' λ^(m₂)` forced by the condition of index `m₂`
at `λ`. -/
def w2 {K : Type} [Field K] (d m₁ m₂ : ℕ) (l : K) : K :=
  ((d - m₁).choose (d - m₂) : K) * d.choose (d - m₁) * l ^ m₁ - d.choose (d - m₂)

/-- `V(λ) = (c13 - 1) c01 λ^(m₁) - (c03 - 1)`: the value of `(c23 - 1) β' λ^(m₂)` forced by the
condition of index `m₃` and the root equation at `λ`. -/
def v3 {K : Type} [Field K] (d m₁ m₃ : ℕ) (l : K) : K :=
  (((d - m₁).choose (d - m₃) : K) - 1) * d.choose (d - m₁) * l ^ m₁ - ((d.choose (d - m₃) : K) - 1)

/-- `Φ₂(λ)`: the root equation at `λ` times `λ^(m₂)`, after `β' λ^(m₂) = W(λ)` and
`γ' = c01 - 1 - β'`; a polynomial in `λ` depending only on the tuple, with `Φ₂(1) = 0`. -/
def phi2 {K : Type} [Field K] (d m₁ m₂ m₃ : ℕ) (l : K) : K :=
  l ^ m₂ * (1 - (d.choose (d - m₁) : K) * l ^ m₁) + w2 d m₁ m₂ l * (l ^ m₂ - l ^ m₃)
    + ((d.choose (d - m₁) : K) - 1) * (l ^ m₂ * l ^ m₃)

/-- `Φ₃(λ)`: the root equation at `λ` times `(c23 - 1) λ^(m₂)`, after `(c23 - 1) β' λ^(m₂) = V(λ)`
and `γ' = c01 - 1 - β'`; a polynomial in `λ` depending only on the tuple, with `Φ₃(1) = 0`. -/
def phi3 {K : Type} [Field K] (d m₁ m₂ m₃ : ℕ) (l : K) : K :=
  (((d - m₂).choose (d - m₃) : K) - 1) * l ^ m₂ * (1 - (d.choose (d - m₁) : K) * l ^ m₁)
    + v3 d m₁ m₃ l * (l ^ m₂ - l ^ m₃)
    + (((d - m₂).choose (d - m₃) : K) - 1) * ((d.choose (d - m₁) : K) - 1) * (l ^ m₂ * l ^ m₃)

lemma phi2_one : phi2 d m₁ m₂ m₃ (1 : K) = 0 := by simp [phi2]

lemma phi3_one : phi3 d m₁ m₂ m₃ (1 : K) = 0 := by simp [phi3]; ring

/-- **Decoupling of the normal form.** A solution of the normal form gives a root `λ₂` of the
fixed polynomial `Φ₂` and a root `λ₃` of the fixed polynomial `Φ₃` whose two values of `β'` agree:
`W(λ₂) · (c23 - 1) λ₃^(m₂) = V(λ₃) · λ₂^(m₂)`; moreover `β' ≠ 0` and `γ' ≠ 0` read
`W(λ₂) ≠ 0` and `W(λ₂) ≠ (c01 - 1) λ₂^(m₂)`. -/
theorem decoupled_of_normalForm (hN : NormalForm K d m₁ m₂ m₃) :
    ∃ l₂ l₃ : K, l₂ ≠ 0 ∧ l₃ ≠ 0 ∧ phi2 d m₁ m₂ m₃ l₂ = 0 ∧ phi3 d m₁ m₂ m₃ l₃ = 0 ∧
      w2 d m₁ m₂ l₂ * ((((d - m₂).choose (d - m₃) : K) - 1) * l₃ ^ m₂)
        = v3 d m₁ m₃ l₃ * l₂ ^ m₂ ∧
      w2 d m₁ m₂ l₂ ≠ 0 ∧ w2 d m₁ m₂ l₂ ≠ ((d.choose (d - m₁) : K) - 1) * l₂ ^ m₂ := by
  obtain ⟨β', γ', l₂, l₃, hβ', hγ', hl₂, hl₃, N1, N2a, N2b, N3a, N3b⟩ := hN
  have hW : w2 d m₁ m₂ l₂ = β' * l₂ ^ m₂ := by
    simp only [w2]; linear_combination -N2a
  have hV : v3 d m₁ m₃ l₃ = (((d - m₂).choose (d - m₃) : K) - 1) * β' * l₃ ^ m₂ := by
    simp only [v3]; linear_combination N3b - N3a
  refine ⟨l₂, l₃, hl₂, hl₃, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [phi2]; rw [hW]
    linear_combination l₂ ^ m₂ * N2b - l₂ ^ m₂ * l₂ ^ m₃ * N1
  · simp only [phi3]; rw [hV]
    linear_combination (((d - m₂).choose (d - m₃) : K) - 1) * l₃ ^ m₂ * N3b
      - (((d - m₂).choose (d - m₃) : K) - 1) * l₃ ^ m₂ * l₃ ^ m₃ * N1
  · rw [hW, hV]; ring
  · rw [hW]; exact mul_ne_zero hβ' (pow_ne_zero _ hl₂)
  · rw [hW]
    intro h
    have : γ' * l₂ ^ m₂ = 0 := by linear_combination -h + l₂ ^ m₂ * N1
    exact mul_ne_zero hγ' (pow_ne_zero _ hl₂) this

end CasasAlveroThreeTerm
