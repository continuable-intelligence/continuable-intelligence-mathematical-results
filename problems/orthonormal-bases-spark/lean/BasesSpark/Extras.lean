import BasesSpark.Sanity

set_option autoImplicit false

/-!
# The lower bound

The inequality of R. Gribonval and M. Nielsen for a union of `L` orthonormal bases, in which the
statement gives equality.
-/

namespace BasesSpark

open scoped InnerProductSpace

variable {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {ι : Type} [Fintype ι] {L : ℕ}

/-- The generalized uncertainty principle: for a nonzero vector `G` in the kernel of the dictionary,
with `m l` nonzero entries in the block of the basis `l`. -/
theorem uncertainty (B : Fin L → OrthonormalBasis ι 𝕜 E) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : ∀ l l' i i', l ≠ l' → ‖⟪B l i, B l' i'⟫_𝕜‖ ≤ μ) {G : Fin L → ι → 𝕜}
    (hker : ∑ l, ∑ i, G l i • B l i = 0) (hne : ∃ l i, G l i ≠ 0) {m : Fin L → ℕ}
    (hm : ∀ l, ∃ s : Finset ι, s.card ≤ m l ∧ ∀ i, i ∉ s → G l i = 0) :
    ∑ l, 1 / (1 + μ * m l) ≤ (L : ℝ) - 1 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : Fin L → ℝ, a = fun l => ∑ i, ‖G l i‖ := ⟨_, rfl⟩
  have ha0 : ∀ l, 0 ≤ a l := fun l => by rw [ha]; positivity
  have hS : 0 < ∑ l, a l := by
    obtain ⟨l, i, h⟩ := hne
    refine Finset.sum_pos' (fun l _ => ha0 l) ⟨l, Finset.mem_univ l, ?_⟩
    rw [ha]
    exact Finset.sum_pos' (fun i _ => norm_nonneg _) ⟨i, Finset.mem_univ i, norm_pos_iff.2 h⟩
  -- one coefficient
  have hcoef : ∀ l i, ‖G l i‖ ≤ μ * (∑ k, a k - a l) := by
    intro l i
    have h1 : ⟪B l i, ∑ k, ∑ j, G k j • B k j⟫_𝕜 = 0 := by rw [hker, inner_zero_right]
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at h1
    have h2 : ⟪B l i, ∑ j, G l j • B l j⟫_𝕜 = G l i := by
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, (B l).orthonormal.1 i]
        simp
      · intro j _ hj
        rw [inner_smul_right, (B l).orthonormal.2 (Ne.symm hj), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ i) h
    rw [h2] at h1
    have h3 : G l i = -∑ k ∈ Finset.univ.erase l, ⟪B l i, ∑ j, G k j • B k j⟫_𝕜 :=
      eq_neg_of_add_eq_zero_left h1
    have h4 : ∀ k ∈ Finset.univ.erase l, ‖⟪B l i, ∑ j, G k j • B k j⟫_𝕜‖ ≤ μ * a k := by
      intro k hk
      rw [inner_sum, ha, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [inner_smul_right, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hμ _ _ _ _ (Finset.ne_of_mem_erase hk).symm)
        (norm_nonneg _)
    rw [h3, norm_neg]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h4).trans (le_of_eq ?_))
    rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ l), add_sub_cancel_left]
  -- one block
  have hblock : ∀ l, 1 / (1 + μ * m l) ≤ 1 - a l / ∑ k, a k := by
    intro l
    obtain ⟨s, hs, hs0⟩ := hm l
    have hle : a l ≤ ∑ k, a k := Finset.single_le_sum (fun k _ => ha0 k) (Finset.mem_univ l)
    have h1 : a l = ∑ i ∈ s, ‖G l i‖ := by
      rw [ha]
      refine (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => ?_).symm
      rw [hs0 i hi, norm_zero]
    have h2 : a l ≤ m l * (μ * (∑ k, a k - a l)) := by
      have h3 : a l ≤ s.card * (μ * (∑ k, a k - a l)) := by
        rw [h1]
        refine (Finset.sum_le_sum fun i _ => hcoef l i).trans (le_of_eq ?_)
        rw [Finset.sum_const, nsmul_eq_mul, ← h1]
      refine h3.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) ?_)
      exact mul_nonneg hμ0 (by linarith)
    have hd : 0 < 1 + μ * m l := by positivity
    rw [div_le_iff₀ hd, sub_mul, one_mul, div_mul_eq_mul_div, le_sub_iff_add_le,
      ← le_sub_iff_add_le', add_sub_cancel_left, div_le_iff₀ hS]
    nlinarith
  refine (Finset.sum_le_sum fun l _ => hblock l).trans (le_of_eq ?_)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, div_self hS.ne']
  simp

/-- The product of the coherence and the spark of a union of `L ≥ 2` orthonormal bases is at
least `1 + 1 / (L - 1)`. -/
theorem le_coherence_mul_spark (hL : 2 ≤ L) (B : Fin L → OrthonormalBasis ι 𝕜 E) {z : ℕ} {μ : ℝ}
    (hz : IsSpark 𝕜 (union B) z) (hμ : IsCoherence 𝕜 (union B) μ) :
    1 + 1 / ((L : ℝ) - 1) ≤ μ * z := by
  classical
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hμ0 : 0 ≤ μ := by
    obtain ⟨c, c', -, h⟩ := hμ.1
    rw [h]; positivity
  have hμle : ∀ l l' i i', l ≠ l' → ‖⟪B l i, B l' i'⟫_𝕜‖ ≤ μ := fun l l' i i' h =>
    hμ.2 ⟨(l, i), (l', i'), fun h' => h (congrArg Prod.fst h'), rfl⟩
  obtain ⟨s, hs, hdep⟩ := hz.1
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨g, hg, ⟨c0, hc0⟩⟩ := hdep
  let G : Fin L → ι → 𝕜 := fun l i => if h : (l, i) ∈ s then g ⟨(l, i), h⟩ else 0
  have hker : ∑ l, ∑ i, G l i • B l i = 0 := by
    have h1 : ∑ c : s, g c • union B c = ∑ p ∈ s, G p.1 p.2 • B p.1 p.2 := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach s]
      refine Finset.sum_congr rfl fun c _ => ?_
      have : G c.1.1 c.1.2 = g c := dif_pos c.2
      rw [this]
      rfl
    rw [← Fintype.sum_prod_type' (f := fun l i => G l i • B l i), ← hg, h1]
    refine (Finset.sum_subset (Finset.subset_univ s) fun p _ hp => ?_).symm
    have : G p.1 p.2 = 0 := dif_neg hp
    rw [this, zero_smul]
  let m : Fin L → ℕ := fun l => (Finset.univ.filter fun i => (l, i) ∈ s).card
  have hsum : ∑ l, m l = z := by
    have h1 : s.card = ∑ p : Fin L × ι, if p ∈ s then 1 else 0 := by
      rw [← Finset.card_filter]
      congr 1
      ext p
      simp
    rw [← hs, h1, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun l _ => Finset.card_filter _ _
  have hne : ∃ l i, G l i ≠ 0 := by
    refine ⟨c0.1.1, c0.1.2, ?_⟩
    have : G c0.1.1 c0.1.2 = g c0 := dif_pos c0.2
    rw [this]
    exact hc0
  have hmain := uncertainty B hμ0 hμle hker (m := m) hne fun l =>
    ⟨Finset.univ.filter fun i => (l, i) ∈ s, le_rfl, fun i hi =>
      dif_neg fun h => hi (by simpa using h)⟩
  -- the inequality between the harmonic and the arithmetic mean
  have hpos : ∀ l, 0 < 1 + μ * m l := fun l => by positivity
  have hcs : (L : ℝ) ^ 2 ≤ (∑ l, 1 / (1 + μ * m l)) * ∑ l, (1 + μ * m l) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => √(1 / (1 + μ * m l)))
      fun l => √(1 + μ * m l)
    have h1 : ∀ l, √(1 / (1 + μ * m l)) * √(1 + μ * m l) = 1 := fun l => by
      rw [← Real.sqrt_mul (by have := hpos l; positivity), one_div_mul_cancel (hpos l).ne',
        Real.sqrt_one]
    have h2 : ∀ l, √(1 / (1 + μ * m l)) ^ 2 = 1 / (1 + μ * m l) := fun l =>
      Real.sq_sqrt (by have := hpos l; positivity)
    have h3 : ∀ l, √(1 + μ * m l) ^ 2 = 1 + μ * m l := fun l => Real.sq_sqrt (hpos l).le
    simp only [h1, h2, h3] at h
    simpa using h
  have hs2 : ∑ l, (1 + μ * m l) = L + μ * z := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hsum]
    push_cast
    simp
  rw [hs2] at hcs
  have hd : 0 < (L : ℝ) - 1 := by linarith
  have hz0 : 0 ≤ μ * z := by positivity
  have h4 : (L : ℝ) ^ 2 ≤ (L - 1) * (L + μ * z) :=
    hcs.trans (mul_le_mul_of_nonneg_right hmain (by positivity))
  have h5 : 1 + 1 / ((L : ℝ) - 1) = L / (L - 1) := by
    field_simp
    ring
  rw [h5, div_le_iff₀ hd]
  nlinarith

/-- The coherence of a union of at least two orthonormal bases of dimension `N` is at least
`1 / √N`. -/
theorem one_le_card_mul_sq {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {ι : Type} [Fintype ι] {L : ℕ} (hL : 2 ≤ L)
    (B : Fin L → OrthonormalBasis ι 𝕜 E) {μ : ℝ} (hμ : IsCoherence 𝕜 (union B) μ) :
    1 ≤ (Fintype.card ι : ℝ) * μ ^ 2 := by
  obtain ⟨⟨_, i⟩, -, -, -⟩ := hμ.1
  have h01 : (⟨0, by omega⟩ : Fin L) ≠ ⟨1, by omega⟩ := by simp
  have h := (B ⟨0, by omega⟩).sum_sq_norm_inner_right (B ⟨1, by omega⟩ i)
  rw [(B ⟨1, by omega⟩).orthonormal.1 i, one_pow] at h
  rw [← h, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact hμ.2 ⟨(⟨0, by omega⟩, j), (⟨1, by omega⟩, i), fun h' => h01 (congrArg Prod.fst h'), rfl⟩

/-- No smaller dimension than `(L - 1) ^ 2` is possible. -/
theorem sq_le_of_extremal {𝕜 : Type} [RCLike 𝕜] {L N : ℕ} (hL : 3 ≤ L) (h : Extremal 𝕜 L N) :
    (L - 1) ^ 2 ≤ N := by
  obtain ⟨ι, _, B, z, μ, hN, -, hμ, -, hμe, -⟩ := h
  have h1 := one_le_card_mul_sq (by omega) B hμ
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hpos : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  rw [hN, hμe, div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity), one_mul] at h1
  have h2 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [← h2] at h1
  exact_mod_cast h1

/-- The bound for unions of bases is better than the general one exactly for small coherence. -/
theorem general_lt_iff {x μ : ℝ} (_hx : 1 < x) (hμ : 0 < μ) :
    1 + 1 / μ < (1 + 1 / (x - 1)) / μ ↔ μ < 1 / (x - 1) := by
  have h : (1 + 1 / (x - 1)) / μ - (1 + 1 / μ) = (1 / (x - 1) - μ) / μ := by
    field_simp
    ring
  rw [← sub_pos, h, div_pos_iff_of_pos_right hμ, sub_pos]

/-- The two bounds are equal exactly for the coherence `1 / (L - 1)`. -/
theorem general_eq_iff {x μ : ℝ} (_hx : 1 < x) (hμ : 0 < μ) :
    1 + 1 / μ = (1 + 1 / (x - 1)) / μ ↔ μ = 1 / (x - 1) := by
  have h : (1 + 1 / (x - 1)) / μ - (1 + 1 / μ) = (1 / (x - 1) - μ) / μ := by
    field_simp
    ring
  rw [eq_comm, ← sub_eq_zero, h, div_eq_zero_iff, or_iff_left hμ.ne', sub_eq_zero, eq_comm]

end BasesSpark
