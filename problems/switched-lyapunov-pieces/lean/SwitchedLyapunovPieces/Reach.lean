import SwitchedLyapunovPieces.Operators

set_option autoImplicit false

/-!
# Limits of transitions and the vertices of the cube

For a family of systems depending on a parameter `M → ∞`, a matrix is a short limit if it is the
limit of transitions whose durations tend to zero. Short limits multiply. Products of the operators
`op` carry a constant vector on the first `k` coordinates to every sign vector whose last sign is
`+`; if all operators are short limits, so are the products.
-/

namespace SwitchedLyapunovPieces

open Matrix Filter Topology

variable {n N k : ℕ}

/-- `X` is the limit of transitions of duration `d M → τ` of the systems `A M`. -/
def IsLimit (A : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  ∃ (d : ℝ → ℝ) (Φ : ℝ → Matrix (Fin n) (Fin n) ℝ),
    (∀ᶠ M in atTop, Transition (A M) (d M) (Φ M)) ∧ Tendsto d atTop (𝓝 τ) ∧
      Tendsto Φ atTop (𝓝 X)

theorem IsLimit.one (A : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ) : IsLimit A 0 1 :=
  ⟨fun _ => 0, fun _ => 1, Eventually.of_forall fun _ => Transition.nil, tendsto_const_nhds,
    tendsto_const_nhds⟩

theorem IsLimit.mul {A : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ} {τ σ : ℝ}
    {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : IsLimit A τ X) (hY : IsLimit A σ Y) :
    IsLimit A (σ + τ) (X * Y) := by
  obtain ⟨d, Φ, h1, h2, h3⟩ := hX
  obtain ⟨d', Φ', h1', h2', h3'⟩ := hY
  exact ⟨fun M => d' M + d M, fun M => Φ M * Φ' M, by
    filter_upwards [h1, h1'] with M hM hM' using hM.comp hM', h2'.add h2, h3.mul h3'⟩

theorem IsLimit.mul_short {A : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : IsLimit A 0 X) (hY : IsLimit A 0 Y) :
    IsLimit A 0 (X * Y) := by
  have := hX.mul hY
  rwa [add_zero] at this

/-- The products of operators with index between `1` and `j`. -/
def words (n k j : ℕ) : Submonoid (Matrix (Fin n) (Fin n) ℝ) :=
  Submonoid.closure {Y | ∃ s i, 1 ≤ i ∧ i ≤ j ∧ Y = op n k s i}

theorem op_mem_words (s : Bool) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : op n k s i ∈ words n k j :=
  Submonoid.subset_closure ⟨s, i, hi, hij, rfl⟩

theorem words_mono {i j : ℕ} (hij : i ≤ j) : words n k i ≤ words n k j :=
  Submonoid.closure_mono fun _ ⟨s, l, h1, h2, h3⟩ => ⟨s, l, h1, h2.trans hij, h3⟩

/-- Products of operators with index between `1` and `j` produce every sign vector on the
coordinates up to `j` whose last sign is `+`, and do not touch the later coordinates. -/
theorem exists_word (hk : k ≤ n) (v : ℕ → ℝ) (j : ℕ) (hj : j < k)
    (hv : ∀ i, v i = 1 ∨ v i = -1) (hvj : v j = 1) :
    ∃ g ∈ words n k j, ∀ (x : Fin n → ℝ) (c : ℝ), (∀ l : Fin n, (l : ℕ) ≤ j → x l = c) →
      ∀ l : Fin n, (g *ᵥ x) l = if (l : ℕ) ≤ j then c * v l else x l := by
  induction j generalizing v with
  | zero =>
    refine ⟨1, one_mem _, fun x c hx l => ?_⟩
    rw [one_mulVec]
    split_ifs with hl
    · have hl0 : (l : ℕ) = 0 := by omega
      rw [hx l hl, hl0, hvj, mul_one]
    · rfl
  | succ j ih =>
    rcases hv j with h1 | h1
    · -- the sign at `j` is `+`
      obtain ⟨g, hg, hgx⟩ := ih v (by omega) hv h1
      refine ⟨g, words_mono (Nat.le_succ j) hg, fun x c hx l => ?_⟩
      rw [hgx x c (fun l hl => hx l (by omega)) l]
      by_cases hl : (l : ℕ) ≤ j
      · rw [if_pos hl, if_pos (by omega)]
      · rw [if_neg hl]
        split_ifs with hl'
        · have : (l : ℕ) = j + 1 := by omega
          rw [hx l hl', this, hvj, mul_one]
        · rfl
    · -- a vector with the constant `-c` up to `j` and `c` at `j + 1`
      have hflip : ∃ f ∈ words n k (j + 1), ∀ (x : Fin n → ℝ) (c : ℝ),
          (∀ l : Fin n, (l : ℕ) ≤ j + 1 → x l = c) →
          ∀ l : Fin n, (f *ᵥ x) l = if (l : ℕ) ≤ j then -c else x l := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · refine ⟨op n k false 1 * (op n k true 1 * op n k false 1),
            mul_mem (op_mem_words _ le_rfl le_rfl) (mul_mem (op_mem_words _ le_rfl le_rfl)
              (op_mem_words _ le_rfl le_rfl)), fun x c hx l => ?_⟩
          have h0 : x ⟨0, by omega⟩ = c := hx _ (by simp)
          rw [← mulVec_mulVec, ← mulVec_mulVec, op_false_mulVec hk hj, op_true_mulVec hk hj,
            op_true_mulVec hk hj, op_false_mulVec hk hj, op_false_mulVec hk hj, h0]
          by_cases hl : (l : ℕ) ≤ 0
          · have hl0 : (l : ℕ) = 0 := by omega
            simp [hl0]
          · by_cases hl1 : (l : ℕ) ≤ 1
            · have hl2 : (l : ℕ) = 1 := by omega
              have := hx l (by omega)
              simp [hl2, this]
            · simp only [if_neg hl1, if_neg hl]
              have hmax : max (l : ℕ) 1 = l := by omega
              simp [hl1, hmax]
        · let z : ℕ → ℝ := fun i => if i = 0 then (-1) ^ (j + 1) else 1
          have hz : ∀ i, z i = 1 ∨ z i = -1 := fun i => by
            by_cases hi : i = 0
            · simp only [z, if_pos hi]
              exact neg_one_pow_eq_or ℝ _
            · simp [z, hi]
          obtain ⟨g, hg, hgx⟩ := ih z (by omega) hz (by simp [z, hj0.ne'])
          have hj' : j < k := by omega
          refine ⟨op n k true j * (op n k false (j + 1) * g),
            mul_mem (op_mem_words _ hj0 (Nat.le_succ j)) (mul_mem (op_mem_words _ (by omega) le_rfl)
              (words_mono (Nat.le_succ j) hg)), fun x c hx l => ?_⟩
          have hgx' := hgx x c fun l hl => hx l (by omega)
          have hg0 : (g *ᵥ x) ⟨0, by omega⟩ = c * (-1) ^ (j + 1) := by
            rw [hgx']
            simp [z]
          rw [← mulVec_mulVec, ← mulVec_mulVec, op_true_mulVec hk hj', op_false_mulVec hk hj, hg0]
          by_cases hl : (l : ℕ) ≤ j
          · have hmax : max (l : ℕ) j = j := max_eq_right hl
            simp only [hmax]
            rw [if_pos (by omega), if_pos hl, pow_succ]
            have hsq : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by
              rw [← pow_add, Even.neg_one_pow ⟨j, rfl⟩]
            linear_combination (-c) * hsq
          · have hmax : max (l : ℕ) j = l := max_eq_left (by omega)
            simp only [hmax]
            by_cases hl1 : (l : ℕ) ≤ j + 1
            · have hl2 : (l : ℕ) = j + 1 := by omega
              rw [if_pos hl1, if_neg hl, hx l hl1, hl2]
              have hsq : ((-1 : ℝ) ^ (j + 1)) * (-1) ^ (j + 1) = 1 := by
                rw [← pow_add, Even.neg_one_pow ⟨j + 1, rfl⟩]
              linear_combination c * hsq
            · rw [if_neg hl1, if_neg hl, hgx', if_neg hl]
      obtain ⟨f, hf, hfx⟩ := hflip
      obtain ⟨g, hg, hgx⟩ := ih (fun i => -v i) (by omega)
        (fun i => by
          rcases hv i with h | h
          · exact Or.inr (by rw [h])
          · exact Or.inl (by rw [h, neg_neg])) (by rw [h1, neg_neg])
      refine ⟨g * f, mul_mem (words_mono (Nat.le_succ j) hg) hf, fun x c hx l => ?_⟩
      rw [← mulVec_mulVec, hgx _ (-c) (fun l hl => by rw [hfx x c hx, if_pos hl]) l]
      by_cases hl : (l : ℕ) ≤ j
      · rw [if_pos hl, if_pos (by omega), neg_mul_neg]
      · rw [if_neg hl, hfx x c hx, if_neg hl]
        split_ifs with hl'
        · have : (l : ℕ) = j + 1 := by omega
          rw [hx l hl', this, hvj, mul_one]
        · rfl

/-- Products of short limits are short limits. -/
theorem isLimit_of_mem_words {A : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ s, ∀ j < k, IsLimit A 0 (op n k s j)) {j : ℕ} (hj : j < k)
    {g : Matrix (Fin n) (Fin n) ℝ} (hg : g ∈ words n k j) : IsLimit A 0 g := by
  refine Submonoid.closure_induction ?_ (IsLimit.one A) (fun x y _ _ hx hy => hx.mul_short hy) hg
  rintro _ ⟨s, i, _, hij, rfl⟩
  exact hA s i (by omega)

theorem op_true_single (hk : k ≤ n) (i : Fin n) (hi : (i : ℕ) < k) (l : Fin n) :
    (op n k true i *ᵥ Pi.single i 1) l = if (l : ℕ) ≤ i then (1 : ℝ) else 0 := by
  rw [op_true_mulVec hk hi, Pi.single_apply]
  refine if_congr ⟨fun h => ?_, fun h => Fin.ext (max_eq_right h)⟩ rfl rfl
  have := congrArg Fin.val h
  simp only at this
  omega

/-- Three operators carry every unit vector below `k` to the constant vector, up to sign. -/
theorem op_word_single (hk : k ≤ n) (i : Fin n) (hi : (i : ℕ) < k) (l : Fin n) :
    ((op n k true (k - 1) * (op n k false (k - 1) * op n k true i)) *ᵥ Pi.single i 1) l =
      if (l : ℕ) < k then (-1 : ℝ) ^ (k - 1) else 0 := by
  have hkl : k - 1 < k := by omega
  have h2 : ∀ l : Fin n, (op n k false (k - 1) *ᵥ (op n k true i *ᵥ Pi.single i 1)) l =
      if (l : ℕ) ≤ k - 1 then (-1) ^ (l : ℕ) else 0 := fun l => by
    rw [op_false_mulVec hk hkl, op_true_single hk i hi, op_true_single hk i hi]
    by_cases hl : (l : ℕ) ≤ k - 1
    · simp [hl]
    · rw [if_neg hl, if_neg hl, if_neg (by omega)]
  rw [← mulVec_mulVec, ← mulVec_mulVec, op_true_mulVec hk hkl, h2]
  by_cases hl : (l : ℕ) ≤ k - 1
  · rw [if_pos (by omega : (l : ℕ) < k)]
    simp [hl]
  · have hmax : max (l : ℕ) (k - 1) = l := max_eq_left (by omega)
    simp only [hmax]
    rw [if_neg hl, if_neg (by omega)]

/-- If the top operator is a limit of duration `τ` up to the factor `r`, every unit vector below `k`
is carried to every sign vector, up to a common sign. -/
theorem exists_limit_sign (hk0 : 0 < k) (hk : k ≤ n) {A : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ s, ∀ j < k, IsLimit A 0 (op n k s j)) {τ r : ℝ}
    (htop : IsLimit A τ (r • op n k true (k - 1))) (i : Fin n) (hi : (i : ℕ) < k) (v : ℕ → ℝ)
    (hv : ∀ i, v i = 1 ∨ v i = -1) :
    ∃ X, IsLimit A τ X ∧ ∃ c : ℝ, c ^ 2 = 1 ∧
      ∀ l : Fin n, (X *ᵥ Pi.single i 1) l = if (l : ℕ) < k then r * (c * v l) else 0 := by
  -- the sign vector normalized at the last coordinate
  have hlast : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ε * v (k - 1) = 1 := by
    rcases hv (k - 1) with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, neg_mul_neg, one_mul]⟩
  obtain ⟨ε, hε, hεv⟩ := hlast
  have hkl : k - 1 < k := by omega
  obtain ⟨g, hg, hgx⟩ := exists_word hk (fun i => ε * v i) (k - 1) hkl
    (fun i => by
      rcases hε with h | h <;> rcases hv i with h' | h' <;> simp [h, h']) hεv
  refine ⟨g * (r • op n k true (k - 1) * (op n k false (k - 1) * op n k true i)), ?_,
    ε * (-1) ^ (k - 1), ?_, fun l => ?_⟩
  · have h1 := (isLimit_of_mem_words hA hkl hg).mul
      (htop.mul ((hA false _ hkl).mul_short (hA true _ hi)))
    rwa [add_zero, zero_add] at h1
  · rw [mul_pow, ← pow_mul, mul_comm (k - 1), pow_mul, neg_one_sq, one_pow, mul_one]
    rcases hε with h | h <;> rw [h] <;> norm_num
  · have h3 := op_word_single hk i hi
    rw [smul_mul_assoc, mul_smul_comm, smul_mulVec, Pi.smul_apply, smul_eq_mul, ← mulVec_mulVec,
      hgx _ ((-1) ^ (k - 1)) (fun l hl => by rw [h3, if_pos (by omega)]) l, h3]
    by_cases hl : (l : ℕ) ≤ k - 1
    · rw [if_pos hl, if_pos (by omega)]
      ring
    · rw [if_neg hl, if_neg (by omega), if_neg (by omega), mul_zero]

end SwitchedLyapunovPieces
