import ExactGapFamilyTwo.Virtual

/-!
# The split "C first" of the sum parts `ES_k(m)` at a fixed weight `a`

`BaseES k m` (Virtual.lean) chooses the weight `a` of the reference for every instance. The split
of `ES_k(m)` by one more query uniform over `C` and the reference produces pair parts that are
other instances (`C \ {i, j}`, the amplitude `g (x_i - x_j)`), and the identity

`K (α x_r y_r + β/m ∑_j x_j y_j)`
`  = K (α x_r y_r + β s s'/m²) + β/m² K ½ ∑_{i,j} (x_i - x_j)(y_i - y_j)`

with `K = g g' (a x_r y_r + s s')` closes only when every pair part is solved with the same `a`.
So the split is stated at a fixed weight:

* `BaseESa k m a`: on every instance of `E_k(m)`, the kernel `g g' (a x_r y_r + s_C s_C')` is
  decided with `m - k` queries.
* `BaseESD k m a`: on every instance of `E_k(m)` there are `α, β ≥ 0`, `α + β = 1`, such that
  the degree-two kernel `g g' (a x_r y_r + s s') (α x_r y_r + β s s'/m²)` is decided with
  `m - k - 1` queries.
* `ES_split` (`k ≥ 1`, `k + 1 ≤ m`): `ES_k(m) ← ES_{k-1}(m - 2) ∧ ESD_k(m)` at the same `a`.
* `ESa_zero_of_D` (`m ≥ 1`): `ES_0(m) ← ESD_0(m)`; the pair parts of the row `k = 0` live on
  inputs where one of `x_i, x_j` differs from `x_r`, so `f` is false there and they need no query.
* `baseGSAll_of_D`, `statement_of_D`: `GS(d)` and `Statement` from the three rows
  `ESD_2(d)`, `ESD_1(d - 2)`, `ESD_0(d - 4)` on one common weight `a`.

`BaseESa`, `BaseESD` and `BaseESDAll` are subjects of implications here, not premises of
`Statement`; `es_split_hyps_witness` is a regression guard on one fixed instance.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

variable {X ι : Type}

/-- **The subject `ES_k(m)` at a fixed weight `a`.** -/
def BaseESa [Fintype ι] (χ : X → ι → ℝ) (f : X → Bool) (k m : ℕ) (a : ℝ) : Prop :=
  ∀ (C : Finset ι) (p q r : ι) (g : X → ℝ), C.card = m → p ∉ C → q ∉ C → r ∉ C → p ≠ q →
    r ≠ p → r ≠ q →
    (∀ x, g x ≠ 0 → χ x p = χ x r ∨ χ x q = χ x r) →
    (∀ x, g x ≠ 0 → (f x = true ↔
      χ x r * (χ x p + χ x q + sA χ C x) = (m : ℝ) + 2 - 2 * (k : ℝ))) →
    Solv χ f (m - k) fun x y =>
      g x * g y * (a * (χ x r * χ y r) + sA χ C x * sA χ C y)

/-- **The degree-two subject `ESD_k(m)` at a fixed weight `a`**: the sum part of `ES_k(m)`
after one query with weight `α` on the reference and `β / m` on every variable of `C`. -/
def BaseESD [Fintype ι] (χ : X → ι → ℝ) (f : X → Bool) (k m : ℕ) (a : ℝ) : Prop :=
  ∀ (C : Finset ι) (p q r : ι) (g : X → ℝ), C.card = m → p ∉ C → q ∉ C → r ∉ C → p ≠ q →
    r ≠ p → r ≠ q →
    (∀ x, g x ≠ 0 → χ x p = χ x r ∨ χ x q = χ x r) →
    (∀ x, g x ≠ 0 → (f x = true ↔
      χ x r * (χ x p + χ x q + sA χ C x) = (m : ℝ) + 2 - 2 * (k : ℝ))) →
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧ Solv χ f (m - k - 1) fun x y =>
      g x * g y * (a * (χ x r * χ y r) + sA χ C x * sA χ C y) *
        (α * (χ x r * χ y r) + β / (m : ℝ) ^ 2 * (sA χ C x * sA χ C y))

/-- `ESD_k(m)` at the weight `a` in every model of signs. -/
def BaseESDAll (k m : ℕ) (a : ℝ) : Prop :=
  ∀ (X ι : Type) [Fintype ι] (χ : X → ι → ℝ) (f : X → Bool), IsSign χ → BaseESD χ f k m a

/-- The kernel `g g' (a x_r y_r + s s')` is a Gram kernel. -/
theorem isGram_ES (χ : X → ι → ℝ) (C : Finset ι) (r : ι) (g : X → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    IsGram fun x y => g x * g y * (a * (χ x r * χ y r) + sA χ C x * sA χ C y) := by
  have h := ((isGram_rank_one fun x => g x * χ x r).smul ha).add
    (isGram_rank_one fun x => g x * sA χ C x)
  have e : (fun x y => g x * g y * (a * (χ x r * χ y r) + sA χ C x * sA χ C y)) =
      fun x y => a * (g x * χ x r * (g y * χ y r)) + g x * sA χ C x * (g y * sA χ C y) := by
    funext x y
    ring
  rw [e]
  exact h

/-- The degree-two kernel `g g' (a x_r y_r + s s') (α x_r y_r + c s s')` is a Gram kernel. -/
theorem isGram_ESD (χ : X → ι → ℝ) (C : Finset ι) (r : ι) (g : X → ℝ) {a α c : ℝ}
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hc : 0 ≤ c) :
    IsGram fun x y => g x * g y * (a * (χ x r * χ y r) + sA χ C x * sA χ C y) *
      (α * (χ x r * χ y r) + c * (sA χ C x * sA χ C y)) := by
  have h := ((((isGram_rank_one fun x => g x * χ x r * χ x r).smul (mul_nonneg ha hα)).add
    ((isGram_rank_one fun x => g x * χ x r * sA χ C x).smul (mul_nonneg ha hc))).add
    ((isGram_rank_one fun x => g x * sA χ C x * χ x r).smul hα)).add
    ((isGram_rank_one fun x => g x * sA χ C x * sA χ C x).smul hc)
  convert h using 1
  funext x y
  ring

/-- A kernel is decided with any number of queries when `f` is constant. -/
theorem solv_of_const [Fintype ι] {χ : X → ι → ℝ} {f : X → Bool} (hf : ∀ x y, f x = f y) (T : ℕ)
    {K : X → X → ℝ} (hK : IsGram K) : Solv χ f T K :=
  Solv.mono (Nat.zero_le T) ⟨hK, fun x y h => absurd (hf x y) h⟩

/-- **The split "C first" of `ES_k(m)`** at a fixed weight `a`:
`ES_k(m) ← ES_{k-1}(m - 2) ∧ ESD_k(m)` for every `k ≥ 1`, `k + 1 ≤ m`. -/
theorem ES_split [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {k m : ℕ} {a : ℝ}
    (ha : 0 ≤ a) (hk : 1 ≤ k) (hkm : k + 1 ≤ m) (hE : BaseESa χ f (k - 1) (m - 2) a)
    (hD : BaseESD χ f k m a) : BaseESa χ f k m a := by
  classical
  intro C p q r g hC hpC hqC hrC hpq hrp hrq hprom hacc
  obtain ⟨α, β, hα, hβ, hαβ, hDS⟩ := hD C p q r g hC hpC hqC hrC hpq hrp hrq hprom hacc
  have hm : 2 ≤ m := by omega
  -- the parts of the pairs `i, j` of `C`: `ES_{k-1}(m - 2)` on `C \ {i, j}` at the same `a`
  have hpairs : Solv χ f (m - k - 1) fun x y =>
      g x * g y * (a * (χ x r * χ y r) + sA χ C x * sA χ C y) *
        (1 / 2 * ∑ i ∈ C, ∑ j ∈ C, (χ x i - χ x j) * (χ y i - χ y j)) := by
    have hs1 : Solv χ f (m - k - 1) fun x y => ∑ i ∈ C, ∑ j ∈ C,
        g x * (χ x i - χ x j) * (g y * (χ y i - χ y j)) *
          (a * (χ x r * χ y r) +
            sA χ ((C.erase i).erase j) x * sA χ ((C.erase i).erase j) y) := by
      refine solv_sum C (m - k - 1) _ fun i hi => solv_sum C (m - k - 1) _ fun j hj => ?_
      by_cases hij : i = j
      · subst hij
        exact (solv_zero (m - k - 1)).of_eq fun x y => by ring
      · have hDC : ∀ {l : ι}, l ∉ C → l ∉ (C.erase i).erase j := fun hl h =>
          hl (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        have h := hE ((C.erase i).erase j) p q r (fun x => g x * (χ x i - χ x j))
          (by rw [card_erase_erase hi hj hij, hC]) (hDC hpC) (hDC hqC) (hDC hrC) hpq hrp hrq
          (fun x hx => hprom x (left_ne_zero_of_mul hx)) fun x hx => by
            have hx1 := left_ne_zero_of_mul hx
            have hx2 := right_ne_zero_of_mul hx
            rw [hacc x hx1, sA_erase hχ hi hj hx2, Nat.cast_sub hm, Nat.cast_sub hk]
            push_cast
            constructor <;> intro h <;> linarith
        rw [show m - 2 - (k - 1) = m - k - 1 by omega] at h
        exact h
    refine (hs1.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).of_eq fun x y => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    by_cases hx : χ x i - χ x j = 0
    · rw [hx]
      ring
    by_cases hy : χ y i - χ y j = 0
    · rw [hy]
      ring
    rw [sA_erase hχ hi hj hx, sA_erase hχ hi hj hy]
    ring
  -- the first query: weight `α` on `r`, `β / m` on every `c ∈ C`
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hCne : C.Nonempty := by
    rw [← Finset.card_pos, hC]
    omega
  have key : ∀ x y, g x * g y * (a * (χ x r * χ y r) + sA χ C x * sA χ C y) *
      (α * (χ x r * χ y r) + β / (C.card : ℝ) * ∑ j ∈ C, χ x j * χ y j) =
      g x * g y * (a * (χ x r * χ y r) + sA χ C x * sA χ C y) *
          (α * (χ x r * χ y r) + β / (m : ℝ) ^ 2 * (sA χ C x * sA χ C y)) +
        β / (m : ℝ) ^ 2 * (g x * g y * (a * (χ x r * χ y r) + sA χ C x * sA χ C y) *
          (1 / 2 * ∑ i ∈ C, ∑ j ∈ C, (χ x i - χ x j) * (χ y i - χ y j))) := by
    intro x y
    rw [pair_sum C (χ x) (χ y), hC]
    simp only [sA]
    field_simp
    ring
  have h := Solv.refUnif (isGram_ES χ C r g ha) r C hα hβ hαβ hCne
    ((hDS.add (hpairs.smul (by positivity))).of_eq key)
  rwa [show m - k - 1 + 1 = m - k by omega] at h

/-- On an instance of `E_0(m)`, an input of the support with `x_i ≠ x_j` (`i, j ∈ C`) is
rejected. -/
theorem f_false_of_pair {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {C : Finset ι}
    {p q r i j : ι} {m : ℕ} (hC : C.card = m)
    (hi : i ∈ C) (hj : j ∈ C) {x : X}
    (hacc : f x = true ↔ χ x r * (χ x p + χ x q + sA χ C x) = (m : ℝ) + 2 - 2 * ((0 : ℕ) : ℝ))
    (hx : χ x i - χ x j ≠ 0) : f x = false := by
  classical
  have hij : i ≠ j := by
    rintro rfl
    exact hx (sub_self _)
  have h2 : 2 ≤ C.card := Finset.one_lt_card.2 ⟨i, hi, j, hj, hij⟩
  have hs := ref_sA_le hχ ((C.erase i).erase j) r x
  rw [sA_erase hχ hi hj hx, card_erase_erase hi hj hij, Nat.cast_sub h2, hC] at hs
  have hp := ref_mul_le hχ x r p
  have hq := ref_mul_le hχ x r q
  cases hfx : f x with
  | false => rfl
  | true =>
    have e := hacc.1 hfx
    push_cast at hs e
    nlinarith

/-- **The row `k = 0`**: `ES_0(m) ← ESD_0(m)` for every `m ≥ 1`; the pair parts need no query. -/
theorem ESa_zero_of_D [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {m : ℕ}
    {a : ℝ} (ha : 0 ≤ a) (hm : 1 ≤ m) (hD : BaseESD χ f 0 m a) : BaseESa χ f 0 m a := by
  classical
  intro C p q r g hC hpC hqC hrC hpq hrp hrq hprom hacc
  obtain ⟨α, β, hα, hβ, hαβ, hDS⟩ := hD C p q r g hC hpC hqC hrC hpq hrp hrq hprom hacc
  have hpairs : Solv χ f (m - 0 - 1) fun x y =>
      g x * g y * (a * (χ x r * χ y r) + sA χ C x * sA χ C y) *
        (1 / 2 * ∑ i ∈ C, ∑ j ∈ C, (χ x i - χ x j) * (χ y i - χ y j)) := by
    have hs1 : Solv χ f (m - 0 - 1) fun x y => ∑ i ∈ C, ∑ j ∈ C,
        (χ x i - χ x j) * (χ y i - χ y j) *
          (g x * g y * (a * (χ x r * χ y r) + sA χ C x * sA χ C y)) := by
      refine solv_sum C (m - 0 - 1) _ fun i hi => solv_sum C (m - 0 - 1) _ fun j hj => ?_
      refine Solv.mono (Nat.zero_le _) ⟨(isGram_ES χ C r g ha).congr fun x => χ x i - χ x j,
        fun x y hxy => ?_⟩
      beta_reduce
      by_contra hne
      have hx : χ x i - χ x j ≠ 0 := fun h => hne (by rw [h]; ring)
      have hy : χ y i - χ y j ≠ 0 := fun h => hne (by rw [h]; ring)
      have hgx : g x ≠ 0 := fun h => hne (by rw [h]; ring)
      have hgy : g y ≠ 0 := fun h => hne (by rw [h]; ring)
      exact hxy ((f_false_of_pair hχ hC hi hj (hacc x hgx) hx).trans
        (f_false_of_pair hχ hC hi hj (hacc y hgy) hy).symm)
    refine (hs1.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).of_eq fun x y => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hCne : C.Nonempty := by
    rw [← Finset.card_pos, hC]
    omega
  have key : ∀ x y, g x * g y * (a * (χ x r * χ y r) + sA χ C x * sA χ C y) *
      (α * (χ x r * χ y r) + β / (C.card : ℝ) * ∑ j ∈ C, χ x j * χ y j) =
      g x * g y * (a * (χ x r * χ y r) + sA χ C x * sA χ C y) *
          (α * (χ x r * χ y r) + β / (m : ℝ) ^ 2 * (sA χ C x * sA χ C y)) +
        β / (m : ℝ) ^ 2 * (g x * g y * (a * (χ x r * χ y r) + sA χ C x * sA χ C y) *
          (1 / 2 * ∑ i ∈ C, ∑ j ∈ C, (χ x i - χ x j) * (χ y i - χ y j))) := by
    intro x y
    rw [pair_sum C (χ x) (χ y), hC]
    simp only [sA]
    field_simp
    ring
  have h := Solv.refUnif (isGram_ES χ C r g ha) r C hα hβ hαβ hCne
    ((hDS.add (hpairs.smul (by positivity))).of_eq key)
  rwa [show m - 0 - 1 + 1 = m - 0 by omega] at h

/-- `GS(d)` is the row `k = 2` of `ES` at any fixed weight `a ≥ 0`. -/
theorem baseGS_of_ESa [Fintype ι] {χ : X → ι → ℝ} {f : X → Bool} {d : ℕ} {a : ℝ}
    (ha : 0 ≤ a) (h : BaseESa χ f 2 d a) : BaseGS χ f d := by
  intro C p q r g hC hpC hqC hrC hpq hrp hrq hprom hacc
  refine ⟨a, ha, h C p q r g hC hpC hqC hrC hpq hrp hrq hprom fun x hx => ?_⟩
  rw [hacc x hx]
  push_cast
  constructor <;> intro h <;> linarith

/-- **`GS(d)` from the three degree-two rows on one weight** (`d ≥ 5`):
`ESD_2(d)`, `ESD_1(d - 2)`, `ESD_0(d - 4)`. -/
theorem baseGSAll_of_D {d : ℕ} (hd : 5 ≤ d)
    (h : ∃ a : ℝ, 0 ≤ a ∧ BaseESDAll 2 d a ∧ BaseESDAll 1 (d - 2) a ∧ BaseESDAll 0 (d - 4) a) :
    BaseGSAll d := by
  intro X ι _ χ f hχ
  obtain ⟨a, ha, h2, h1, h0⟩ := h
  have e0 : BaseESa χ f 0 (d - 4) a :=
    ESa_zero_of_D hχ ha (by omega) (h0 X ι χ f hχ)
  have e1 : BaseESa χ f 1 (d - 2) a := by
    refine ES_split hχ ha le_rfl (by omega) ?_ (h1 X ι χ f hχ)
    rw [show d - 2 - 2 = d - 4 by omega]
    exact e0
  exact baseGS_of_ESa ha (ES_split hχ ha (by norm_num) (by omega) e1 (h2 X ι χ f hχ))

/-- **`Statement` from the split of `GS`**: `G(5)`, `H(3)`, `H(4)` and, for every `d ≥ 6`, the
three degree-two rows on one weight. -/
theorem statement_of_D (hG5 : BaseGAll 5) (h3 : BaseEAll 1 3) (h4 : BaseEAll 1 4)
    (hS : ∀ d, 6 ≤ d →
      ∃ a : ℝ, 0 ≤ a ∧ BaseESDAll 2 d a ∧ BaseESDAll 1 (d - 2) a ∧ BaseESDAll 0 (d - 4) a) :
    Statement :=
  statement_of_split hG5 h3 h4 fun d hd => baseGSAll_of_D (by omega) (hS d hd)

/-- Regression guard (satisfiability witness of the hypotheses of `ES_split` and
`ESa_zero_of_D` on one fixed instance): with `f` constant every subject holds. -/
theorem es_split_hyps_witness :
    BaseESa (fun (_ : Unit) (_ : Fin 9) => (1 : ℝ)) (fun _ => true) 1 4 0 ∧
      BaseESD (fun (_ : Unit) (_ : Fin 9) => (1 : ℝ)) (fun _ => true) 2 6 0 ∧
      BaseESD (fun (_ : Unit) (_ : Fin 9) => (1 : ℝ)) (fun _ => true) 0 2 0 := by
  refine ⟨fun C p q r g _ _ _ _ _ _ _ _ _ =>
      solv_of_const (fun _ _ => rfl) _
        (isGram_ES (fun (_ : Unit) (_ : Fin 9) => (1 : ℝ)) C r g le_rfl),
    fun C p q r g _ _ _ _ _ _ _ _ _ => ⟨1, 0, zero_le_one, le_rfl, by norm_num,
      solv_of_const (fun _ _ => rfl) _
        (isGram_ESD (c := 0 / ((6 : ℕ) : ℝ) ^ 2) (fun (_ : Unit) (_ : Fin 9) => (1 : ℝ)) C r g
          le_rfl zero_le_one (by norm_num))⟩,
    fun C p q r g _ _ _ _ _ _ _ _ _ => ⟨1, 0, zero_le_one, le_rfl, by norm_num,
      solv_of_const (fun _ _ => rfl) _
        (isGram_ESD (c := 0 / ((2 : ℕ) : ℝ) ^ 2) (fun (_ : Unit) (_ : Fin 9) => (1 : ℝ)) C r g
          le_rfl zero_le_one (by norm_num))⟩⟩

end ExactGapFamilyTwo
