import BThreeBlockLaw.Triples
import BThreeBlockLaw.Divergence
import BThreeBlockLaw.Helm

set_option autoImplicit false

namespace BThreeBlockLaw

open Finset Filter Topology

/-! ### The block law

One parameter `t ∈ (0, min l 1)` carries both the slack `ε` of the eventual bounds and the slack
`δ` of `(i + 1) ℓ - 1 ≥ (i + 1 - t) ℓ`; at each `t` the proof is one finite inequality at one block
length `ℓ`, and `t → 0⁺` is the continuity of a finite expression in `t`. -/

/-- The lower block profile at slack `t`:
`g_t(i) = max(0, (l - t) (i + 1 - t) ^ (1/3) - (L + t) i ^ (1/3))`. -/
noncomputable def lowProfile (l L t : ℝ) (i : ℕ) : ℝ :=
  max 0 ((l - t) * ((i : ℝ) + 1 - t) ^ (1 / 3 : ℝ) - (L + t) * (i : ℝ) ^ (1 / 3 : ℝ))

/-- The truncated block sum of the lower profile. -/
noncomputable def lowSum (l L t : ℝ) (I : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 I, ∑ j ∈ Icc 1 I,
    lowProfile l L t i * lowProfile l L t j * lowProfile l L t (i + j)

theorem lowProfile_nonneg (l L t : ℝ) (i : ℕ) : 0 ≤ lowProfile l L t i :=
  le_max_left _ _

/-- Every truncated block sum is nonnegative. -/
theorem blockSum_nonneg' (r : ℝ) (I : ℕ) : 0 ≤ blockSum r I :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (profile_nonneg _ _) (profile_nonneg _ _)) (profile_nonneg _ _)

/-- Counting part of the block bound: `A((i + 1) ℓ - 1) ≤ n_i + A(i ℓ)`. -/
theorem count_split (A : Set ℕ) (ℓ i : ℕ) :
    (A ∩ Set.Icc 1 ((i + 1) * ℓ - 1)).ncard ≤
      (blk A ℓ i).card + (A ∩ Set.Icc 1 (i * ℓ)).ncard := by
  have hsub : A ∩ Set.Icc 1 ((i + 1) * ℓ - 1) ⊆
      (blk A ℓ i : Set ℕ) ∪ (A ∩ Set.Icc 1 (i * ℓ)) := by
    rintro x ⟨hx, hx1, hx2⟩
    by_cases h : x ≤ i * ℓ
    · exact Or.inr ⟨hx, hx1, h⟩
    · left
      rw [Finset.mem_coe, mem_blk]
      exact ⟨⟨by omega, by omega⟩, hx⟩
  have hfin : ((blk A ℓ i : Set ℕ) ∪ (A ∩ Set.Icc 1 (i * ℓ))).Finite :=
    (blk A ℓ i).finite_toSet.union ((Set.finite_Icc 1 (i * ℓ)).inter_of_right A)
  calc (A ∩ Set.Icc 1 ((i + 1) * ℓ - 1)).ncard
      ≤ ((blk A ℓ i : Set ℕ) ∪ (A ∩ Set.Icc 1 (i * ℓ))).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ (blk A ℓ i : Set ℕ).ncard + (A ∩ Set.Icc 1 (i * ℓ)).ncard := Set.ncard_union_le _ _
    _ = (blk A ℓ i).card + (A ∩ Set.Icc 1 (i * ℓ)).ncard := by rw [Set.ncard_coe_finset]

/-- For `t > 0`, eventually
`(l - t) N ^ (1/3) ≤ A(N) ≤ (L + t) N ^ (1/3)`; the upper half uses U (boundedness). -/
theorem eventual_bounds {A : Set ℕ} (hA : IsBThree A) {t : ℝ} (ht : 0 < t) :
    ∃ x₀ : ℕ, 1 ≤ x₀ ∧ ∀ N : ℕ, x₀ ≤ N →
      (lowerLimit A - t) * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (A ∩ Set.Icc 1 N).ncard ∧
      ((A ∩ Set.Icc 1 N).ncard : ℝ) ≤ (upperLimit A + t) * (N : ℝ) ^ (1 / 3 : ℝ) := by
  have h1 : ∀ᶠ N in atTop, lowerLimit A - t < ratio A N :=
    eventually_lt_of_lt_liminf (u := ratio A) (f := atTop) (b := lowerLimit A - t)
      (sub_lt_self _ ht) (isBoundedUnder_ge A)
  have h2 : ∀ᶠ N in atTop, ratio A N < upperLimit A + t :=
    eventually_lt_of_limsup_lt (u := ratio A) (f := atTop) (b := upperLimit A + t)
      (lt_add_of_pos_right _ ht) (isBoundedUnder_le hA)
  obtain ⟨x₀, hx⟩ := eventually_atTop.1 ((h1.and h2).and (eventually_ge_atTop 1))
  refine ⟨max x₀ 1, le_max_right _ _, fun N hN => ?_⟩
  obtain ⟨⟨hl, hu⟩, hN1⟩ := hx N (le_of_max_le_left hN)
  have hpos : (0 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hN1) _
  rw [ratio] at hl hu
  exact ⟨((lt_div_iff₀ hpos).1 hl).le, ((div_lt_iff₀ hpos).1 hu).le⟩

/-- The block bound: with the eventual bounds above at slack `t ≤ l`, `t < 1`, and a block length
`ℓ ≥ x₀` with `t ℓ ≥ 1`, every block `i ≥ 1` has `n_i ≥ ℓ ^ (1/3) g_t(i)`. -/
theorem block_lower {A : Set ℕ} {l L t : ℝ} (htl : t ≤ l) (ht1 : t < 1) {x₀ ℓ : ℕ}
    (hE : ∀ N : ℕ, x₀ ≤ N →
      (l - t) * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (A ∩ Set.Icc 1 N).ncard ∧
      ((A ∩ Set.Icc 1 N).ncard : ℝ) ≤ (L + t) * (N : ℝ) ^ (1 / 3 : ℝ))
    (hℓ : x₀ ≤ ℓ) (hℓ1 : 1 ≤ ℓ) (htℓ : 1 ≤ t * ℓ) {i : ℕ} (hi : 1 ≤ i) :
    (ℓ : ℝ) ^ (1 / 3 : ℝ) * lowProfile l L t i ≤ (blk A ℓ i).card := by
  have hiℓ : ℓ ≤ i * ℓ := Nat.le_mul_of_pos_left ℓ (by omega)
  have e1 : (i + 1) * ℓ = i * ℓ + ℓ := by ring
  have hN1 : x₀ ≤ (i + 1) * ℓ - 1 := by omega
  have hN2 : x₀ ≤ i * ℓ := by omega
  have hc1 : (((i + 1) * ℓ - 1 : ℕ) : ℝ) = ((i : ℝ) + 1) * ℓ - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hc2 : ((i * ℓ : ℕ) : ℝ) = (i : ℝ) * ℓ := by push_cast; ring
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hb0 : (0 : ℝ) ≤ (i : ℝ) + 1 - t := by linarith
  -- the lower bound at `(i + 1) ℓ - 1`
  have hlow := (hE _ hN1).1
  rw [hc1] at hlow
  have hmono : (((i : ℝ) + 1 - t) * ℓ) ^ (1 / 3 : ℝ) ≤ (((i : ℝ) + 1) * ℓ - 1) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (mul_nonneg hb0 hℓ0) (by nlinarith) (by norm_num)
  rw [Real.mul_rpow hb0 hℓ0] at hmono
  have hlow' : (l - t) * (((i : ℝ) + 1 - t) ^ (1 / 3 : ℝ) * (ℓ : ℝ) ^ (1 / 3 : ℝ)) ≤
      ((A ∩ Set.Icc 1 ((i + 1) * ℓ - 1)).ncard : ℝ) :=
    (mul_le_mul_of_nonneg_left hmono (by linarith)).trans hlow
  -- the upper bound at `i ℓ`
  have hup := (hE _ hN2).2
  rw [hc2, Real.mul_rpow hi0 hℓ0] at hup
  -- the split
  have hsplit : ((A ∩ Set.Icc 1 ((i + 1) * ℓ - 1)).ncard : ℝ) ≤
      (blk A ℓ i).card + (A ∩ Set.Icc 1 (i * ℓ)).ncard := by exact_mod_cast count_split A ℓ i
  rw [lowProfile, mul_max_of_nonneg _ _ (Real.rpow_nonneg hℓ0 _), mul_zero]
  refine max_le (Nat.cast_nonneg _) ?_
  nlinarith

/-- At one slack: `lowSum l L t I ≤ 6` for `0 < t`, `t ≤ l`, `t < 1`. -/
theorem lowSum_le {A : Set ℕ} (hA : IsBThree A) {t : ℝ} (ht : 0 < t) (htl : t ≤ lowerLimit A)
    (ht1 : t < 1) (I : ℕ) : lowSum (lowerLimit A) (upperLimit A) t I ≤ 6 := by
  obtain ⟨x₀, hx₀, hE⟩ := eventual_bounds hA ht
  set ℓ := max x₀ ⌈1 / t⌉₊ with hℓdef
  have hℓ : x₀ ≤ ℓ := le_max_left _ _
  have hℓ1 : 1 ≤ ℓ := hx₀.trans hℓ
  have htℓ : 1 ≤ t * ℓ := by
    have h1 : 1 / t ≤ (ℓ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right x₀ ⌈1 / t⌉₊)
    rw [div_le_iff₀ ht] at h1
    linarith
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  set s := (ℓ : ℝ) ^ (1 / 3 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hℓpos.le _
  have hs3 : s ^ 3 = ℓ := cbrt_cube hℓpos.le
  set g := lowProfile (lowerLimit A) (upperLimit A) t with hg
  have hlow : ∀ i : ℕ, 1 ≤ i → s * g i ≤ (blk A ℓ i).card := fun i hi =>
    block_lower htl ht1 hE hℓ hℓ1 htℓ hi
  have hterm : ∀ i ∈ Icc 1 I, ∀ j ∈ Icc 1 I, (ℓ : ℝ) * (g i * g j * g (i + j)) ≤
      ((blk A ℓ i).card : ℝ) * (blk A ℓ j).card * (blk A ℓ (i + j)).card := by
    intro i hi j hj
    rw [mem_Icc] at hi hj
    have hgi := lowProfile_nonneg (lowerLimit A) (upperLimit A) t i
    have hgj := lowProfile_nonneg (lowerLimit A) (upperLimit A) t j
    have e : (ℓ : ℝ) * (g i * g j * g (i + j)) = s * g i * (s * g j) * (s * g (i + j)) := by
      rw [← hs3]; ring
    rw [e]
    refine mul_le_mul (mul_le_mul (hlow i hi.1) (hlow j hj.1) (by positivity)
      (Nat.cast_nonneg _)) (hlow (i + j) (by omega))
      (mul_nonneg hs0 (lowProfile_nonneg _ _ _ _)) (by positivity)
  have hsum : (ℓ : ℝ) * lowSum (lowerLimit A) (upperLimit A) t I ≤ 6 * ℓ := by
    rw [lowSum, mul_sum]
    refine le_trans (sum_le_sum fun i hi => ?_) (block_triples hA ℓ I)
    rw [mul_sum]
    exact sum_le_sum fun j hj => hterm i hi j hj
  nlinarith

/-- The lower profile is continuous in the slack. -/
theorem continuous_lowSum (l L : ℝ) (I : ℕ) : Continuous fun t => lowSum l L t I := by
  have hg : ∀ i : ℕ, Continuous fun t => lowProfile l L t i := by
    intro i
    refine continuous_const.max (Continuous.sub ?_ ?_)
    · exact (continuous_const.sub continuous_id).mul
        ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr (by norm_num))
    · exact (continuous_const.add continuous_id).mul continuous_const
  unfold lowSum
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((hg i).mul (hg j)).mul (hg (i + j))

/-- At slack `0` the lower profile is `l h_{L/l}`. -/
theorem lowProfile_zero {l : ℝ} (hl : 0 < l) (L : ℝ) (i : ℕ) :
    lowProfile l L 0 i = l * blockProfile (L / l) i := by
  rw [lowProfile, blockProfile, mul_max_of_nonneg _ _ hl.le, mul_zero, sub_zero, sub_zero,
    add_zero]
  congr 1
  field_simp

/-- At slack `0` the lower block sum is `l ^ 3 S_I(L / l)`. -/
theorem lowSum_zero {l : ℝ} (hl : 0 < l) (L : ℝ) (I : ℕ) :
    lowSum l L 0 I = l ^ 3 * blockSum (L / l) I := by
  simp only [lowSum, blockSum, lowProfile_zero hl, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- `main`: the block law of an infinite `B₃` set. -/
theorem main : Statement := by
  intro A hA _ I
  rcases le_or_gt (lowerLimit A) 0 with hl | hl
  · have h3 : lowerLimit A ^ 3 ≤ 0 := Odd.pow_nonpos ⟨1, by norm_num⟩ hl
    have := blockSum_nonneg' (upperLimit A / lowerLimit A) I
    nlinarith
  rw [← lowSum_zero hl]
  have hlim : Tendsto (fun t => lowSum (lowerLimit A) (upperLimit A) t I) (𝓝[>] 0)
      (𝓝 (lowSum (lowerLimit A) (upperLimit A) 0 I)) :=
    ((continuous_lowSum _ _ I).tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hl one_pos)] with t ht
  exact lowSum_le hA ht.1 ((ht.2.trans_le (min_le_left _ _)).le) (ht.2.trans_le (min_le_right _ _))
    I

/-- Helm's theorem (1996), a Lean proof of a published theorem credited to Helm: from `main`,
`main_divergence` and the bound on the normalised count. -/
theorem helm : HelmStatement :=
  helm_of_statements main main_divergence

end BThreeBlockLaw
