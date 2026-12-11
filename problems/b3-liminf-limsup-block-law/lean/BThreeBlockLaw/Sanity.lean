import BThreeBlockLaw.Helm

set_option autoImplicit false

namespace BThreeBlockLaw

/-! ### Satisfiability of the hypotheses: the powers of four

Adapted from the published note on the lower limit of a B3 set (library BThreeLowerLimit),
with the same definition of a `B₃` set. -/

/-- Comparison of powers of four. -/
theorem four_pow_eq {i j : ℕ} (h1 : 4 ^ i ≤ 3 * 4 ^ j) (h2 : 4 ^ j ≤ 3 * 4 ^ i) : i = j := by
  have key : ∀ a b : ℕ, a < b → ¬ 4 ^ b ≤ 3 * 4 ^ a := by
    intro a b hab h
    have h3 : 4 ^ (a + 1) ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) hab
    have h4 : 0 < 4 ^ a := by positivity
    rw [pow_succ] at h3
    omega
  rcases lt_trichotomy i j with h | h | h
  · exact absurd h2 (key _ _ h)
  · exact h
  · exact absurd h1 (key _ _ h)

/-- Sums of at most three powers of four determine the summands. -/
theorem powers_unique (n : ℕ) (hn : n ≤ 3) : ∀ I J : Multiset ℕ,
    (∀ i ∈ I, i ∈ Set.range fun k : ℕ => 4 ^ k) → (∀ j ∈ J, j ∈ Set.range fun k : ℕ => 4 ^ k) →
    I.card = n → J.card = n → I.sum = J.sum → I = J := by
  induction n with
  | zero =>
    intro I J _ _ hI hJ _
    rw [Multiset.card_eq_zero.1 hI, Multiset.card_eq_zero.1 hJ]
  | succ n ih =>
    intro I J hI hJ cI cJ hs
    have nI : I ≠ 0 := by rintro rfl; simp at cI
    have nJ : J ≠ 0 := by rintro rfl; simp at cJ
    obtain ⟨a, ha, hamax⟩ := Multiset.exists_max_image id nI
    obtain ⟨b, hb, hbmax⟩ := Multiset.exists_max_image id nJ
    have h1 : I.sum ≤ (n + 1) * a := by
      have := Multiset.sum_le_card_nsmul I a hamax
      rwa [cI, smul_eq_mul] at this
    have h2 : J.sum ≤ (n + 1) * b := by
      have := Multiset.sum_le_card_nsmul J b hbmax
      rwa [cJ, smul_eq_mul] at this
    have h3 : a ≤ I.sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) a ha
    have h4 : b ≤ J.sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) b hb
    have h5 : (n + 1) * a ≤ 3 * a := Nat.mul_le_mul_right _ hn
    have h6 : (n + 1) * b ≤ 3 * b := Nat.mul_le_mul_right _ hn
    obtain ⟨i, rfl⟩ := hI a ha
    obtain ⟨j, rfl⟩ := hJ b hb
    have hij : i = j := four_pow_eq (by simp only at *; omega) (by simp only at *; omega)
    subst hij
    obtain ⟨I', rfl⟩ := Multiset.exists_cons_of_mem ha
    obtain ⟨J', rfl⟩ := Multiset.exists_cons_of_mem hb
    congr 1
    refine ih (by omega) I' J' (fun x hx => hI x (Multiset.mem_cons_of_mem hx))
      (fun x hx => hJ x (Multiset.mem_cons_of_mem hx)) ?_ ?_ ?_
    · simpa using cI
    · simpa using cJ
    · simpa using hs

/-- The powers of four form a `B₃` set. -/
theorem isBThree_powers : IsBThree (Set.range fun k : ℕ => 4 ^ k) :=
  powers_unique 3 le_rfl

/-- The powers of four form an infinite set. -/
theorem infinite_powers : (Set.range fun k : ℕ => 4 ^ k).Infinite :=
  Set.infinite_range_of_injective (Nat.pow_right_injective (le_refl 4 |>.trans' (by norm_num)))

/-- The hypotheses of `Statement` are satisfiable: the powers of four form an infinite `B₃` set. -/
theorem witness : ∃ A : Set ℕ, ∃ _ : IsBThree A, ∃ _ : A.Infinite, ∃ _ : ℕ, True :=
  ⟨_, isBThree_powers, infinite_powers, 0, trivial⟩

/-! ### Degenerate objects -/

/-- The empty set is a `B₃` set (it is finite, so `Statement` says nothing about it). -/
theorem isBThree_empty : IsBThree (∅ : Set ℕ) := by
  intro I _ hI _ cI _ _
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < Multiset.card I)
  exact absurd (hI a ha) (Set.notMem_empty a)

/-- The empty set is not infinite. -/
theorem not_infinite_empty : ¬ (∅ : Set ℕ).Infinite :=
  Set.not_infinite.2 Set.finite_empty

/-- At `N = 0` the normalised count is `0` (Lean's division by `0 ^ (1/3) = 0`). -/
theorem ratio_zero (A : Set ℕ) : ratio A 0 = 0 := by
  simp [ratio]

/-- The block profile is nonnegative. -/
theorem blockProfile_nonneg (r : ℝ) (i : ℕ) : 0 ≤ blockProfile r i :=
  le_max_left _ _

/-- The empty truncation: `S_0(r) = 0`. -/
theorem blockSum_zero (r : ℝ) : blockSum r 0 = 0 := by
  simp [blockSum]

/-- Every truncated block sum is nonnegative. -/
theorem blockSum_nonneg (r : ℝ) (I : ℕ) : 0 ≤ blockSum r I :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (blockProfile_nonneg _ _) (blockProfile_nonneg _ _))
      (blockProfile_nonneg _ _)

/-! ### The cubes: Helm's corollary fails without `B₃`

The positive cubes are infinite, not `B₃`, and their normalised count tends to `1`; so the
conclusion of `HelmStatement` fails for them. The count lemmas are reused below. -/

/-- The positive cubes `1, 8, 27, …`. -/
def cubes : Set ℕ := Set.range fun k : ℕ => (k + 1) ^ 3

/-- The cubes are not a `B₃` set: `1 + 1 + 12³ = 1 + 9³ + 10³`. -/
theorem not_isBThree_cubes : ¬ IsBThree cubes := by
  intro h
  have hmem : ∀ k : ℕ, (k + 1) ^ 3 ∈ cubes := fun k => ⟨k, rfl⟩
  have h1 : (1 : ℕ) ∈ cubes := hmem 0
  have h12 : (1728 : ℕ) ∈ cubes := hmem 11
  have h9 : (729 : ℕ) ∈ cubes := hmem 8
  have h10 : (1000 : ℕ) ∈ cubes := hmem 9
  have := h {1, 1, 1728} {1, 729, 1000} (by simp [h1, h12]) (by simp [h1, h9, h10])
    (by simp) (by simp) (by simp)
  have h2 : (1728 : ℕ) ∈ ({1, 729, 1000} : Multiset ℕ) := by rw [← this]; simp
  simp at h2

/-- The cubes form an infinite set. -/
theorem infinite_cubes : cubes.Infinite :=
  Set.infinite_range_of_injective fun a b hab =>
    Nat.succ_injective (Nat.pow_left_injective (by norm_num : (3 : ℕ) ≠ 0) hab)

/-- The number of cubes in `[1, N]` is the largest `m ≤ N` with `m ^ 3 ≤ N`. -/
theorem cubes_inter_eq (N : ℕ) :
    cubes ∩ Set.Icc 1 N =
      ((Finset.Icc 1 (Nat.findGreatest (fun k => k ^ 3 ≤ N) N)).image fun k => k ^ 3 : Set ℕ) := by
  set m := Nat.findGreatest (fun k => k ^ 3 ≤ N) N with hm
  have hm3 : m ^ 3 ≤ N := Nat.findGreatest_spec (P := fun k => k ^ 3 ≤ N) (Nat.zero_le N)
    (by simp)
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.coe_image, Finset.coe_Icc, Set.mem_image]
  constructor
  · rintro ⟨⟨j, rfl⟩, -, hx⟩
    refine ⟨j + 1, ⟨by omega, ?_⟩, rfl⟩
    have hj : j + 1 ≤ (j + 1) ^ 3 := by
      calc j + 1 = (j + 1) ^ 1 := (pow_one _).symm
        _ ≤ (j + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hx' : (j + 1) ^ 3 ≤ N := hx
    exact Nat.le_findGreatest (by omega) hx'
  · rintro ⟨k, ⟨hk1, hkm⟩, rfl⟩
    refine ⟨⟨k - 1, show (k - 1 + 1) ^ 3 = k ^ 3 by rw [Nat.sub_add_cancel hk1]⟩,
      Nat.one_le_pow _ _ hk1, ?_⟩
    exact (Nat.pow_le_pow_left hkm 3).trans hm3

/-- The count of cubes in `[1, N]`. -/
theorem ncard_cubes_inter (N : ℕ) :
    (cubes ∩ Set.Icc 1 N).ncard = Nat.findGreatest (fun k => k ^ 3 ≤ N) N := by
  rw [cubes_inter_eq, Set.ncard_coe_finset, Finset.card_image_of_injective _
    (Nat.pow_left_injective (by norm_num : (3 : ℕ) ≠ 0)), Nat.card_Icc, Nat.add_sub_cancel]

/-- The cube of the real cube root. -/
theorem rpow_third_cube (N : ℕ) : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = N := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

/-- `m ≤ N ^ (1/3) < m + 1` for the count `m` of cubes in `[1, N]`. -/
theorem count_bounds (N : ℕ) :
    ((Nat.findGreatest (fun k => k ^ 3 ≤ N) N : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) ∧
      (N : ℝ) ^ (1 / 3 : ℝ) < (Nat.findGreatest (fun k => k ^ 3 ≤ N) N : ℕ) + 1 := by
  set m := Nat.findGreatest (fun k => k ^ 3 ≤ N) N with hm
  have hm3 : m ^ 3 ≤ N := Nat.findGreatest_spec (P := fun k => k ^ 3 ≤ N) (Nat.zero_le N)
    (by simp)
  have hm4 : N < (m + 1) ^ 3 := by
    by_cases h : m + 1 ≤ N
    · have h' : ¬ (m + 1) ^ 3 ≤ N :=
        Nat.findGreatest_is_greatest (P := fun k => k ^ 3 ≤ N) (Nat.lt_succ_self _) h
      omega
    · have : m + 1 ≤ (m + 1) ^ 3 := by
        calc m + 1 = (m + 1) ^ 1 := (pow_one _).symm
          _ ≤ (m + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
  have ht : 0 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hc := rpow_third_cube N
  constructor
  · refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg m) ht (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
    rw [hc]
    exact_mod_cast hm3
  · refine (pow_lt_pow_iff_left₀ ht (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
    rw [hc]
    exact_mod_cast hm4

/-- The normalised count of the cubes tends to `1`. -/
theorem tendsto_ratio_cubes : Filter.Tendsto (ratio cubes) Filter.atTop (nhds 1) := by
  have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 3 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlow : Filter.Tendsto (fun N : ℕ => 1 - ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹) Filter.atTop
      (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    obtain ⟨-, h2⟩ := count_bounds N
    have hpos : 0 < (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
    rw [ratio, ncard_cubes_inter, le_div_iff₀ hpos, sub_mul, inv_mul_cancel₀ hpos.ne']
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    obtain ⟨h1, -⟩ := count_bounds N
    have hpos : 0 < (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
    rw [ratio, ncard_cubes_inter, div_le_one hpos]
    exact h1

/-- Both limits of the cubes equal `1`. -/
theorem limits_cubes : lowerLimit cubes = 1 ∧ upperLimit cubes = 1 :=
  ⟨tendsto_ratio_cubes.liminf_eq, tendsto_ratio_cubes.limsup_eq⟩

/-- The conclusion of `HelmStatement` fails for the cubes. -/
theorem cubes_fail : ¬ (lowerLimit cubes = 0 ∨ lowerLimit cubes < upperLimit cubes) := by
  rw [limits_cubes.1, limits_cubes.2]
  norm_num

/-! ### Negative witness for `Statement`: ten points after each cube

`blocks10 = {(k + 2) ^ 3 + j : k ∈ ℕ, j < 10}` is infinite and not `B₃`; its normalised count tends
to `10`, so `l = L = 10` and already `l ^ 3 S_1(1) = 1000 h_1(1) ^ 2 h_1(2) > 6`: the block law
fails at the first truncation. A fixed exact certificate (three cube-root bounds), no divergence. -/

/-- Ten consecutive integers after each cube `≥ 8`. -/
def blocks10 : Set ℕ := Set.range fun p : ℕ × Fin 10 => (p.1 + 2) ^ 3 + (p.2 : ℕ)

/-- Consecutive cubes from `8` on are at least `10` apart. -/
theorem cube_gap (k : ℕ) : (k + 2) ^ 3 + 10 ≤ (k + 3) ^ 3 := by
  nlinarith [Nat.zero_le k, sq_nonneg (k + 2)]

/-- The map defining `blocks10` is injective. -/
theorem blocks10_injective :
    Function.Injective fun p : ℕ × Fin 10 => (p.1 + 2) ^ 3 + (p.2 : ℕ) := by
  have key : ∀ k k' : ℕ, k < k' → ∀ j j' : Fin 10,
      (k + 2) ^ 3 + (j : ℕ) < (k' + 2) ^ 3 + (j' : ℕ) := by
    intro k k' hk j j'
    have h1 := cube_gap k
    have h2 : (k + 3) ^ 3 ≤ (k' + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have := j.isLt
    omega
  rintro ⟨k, j⟩ ⟨k', j'⟩ h
  simp only at h
  rcases lt_trichotomy k k' with hk | rfl | hk
  · exact absurd h (key k k' hk j j').ne
  · have : (j : ℕ) = j' := by omega
    rw [Fin.ext this]
  · exact absurd h (key k' k hk j' j).ne'

/-- `blocks10` is infinite. -/
theorem infinite_blocks10 : blocks10.Infinite :=
  Set.infinite_range_of_injective blocks10_injective

/-- `blocks10` is not a `B₃` set: `8 + 8 + 10 = 8 + 9 + 9`. -/
theorem not_isBThree_blocks10 : ¬ IsBThree blocks10 := by
  intro h
  have h8 : (8 : ℕ) ∈ blocks10 := ⟨(0, 0), rfl⟩
  have h9 : (9 : ℕ) ∈ blocks10 := ⟨(0, 1), rfl⟩
  have h10 : (10 : ℕ) ∈ blocks10 := ⟨(0, 2), rfl⟩
  have := h {8, 8, 10} {8, 9, 9} (by simp [h8, h10]) (by simp [h8, h9]) (by simp) (by simp)
    (by simp)
  have h2 : (10 : ℕ) ∈ ({8, 9, 9} : Multiset ℕ) := by rw [← this]; simp
  simp at h2

/-- The count of `blocks10` in `[1, N]` lies between `10 (m - 2)` and `10 m`, where `m` is the
number of cubes in `[1, N]`. -/
theorem ncard_blocks10_bounds (N : ℕ) :
    10 * (Nat.findGreatest (fun k => k ^ 3 ≤ N) N - 2) ≤ (blocks10 ∩ Set.Icc 1 N).ncard ∧
      (blocks10 ∩ Set.Icc 1 N).ncard ≤ 10 * Nat.findGreatest (fun k => k ^ 3 ≤ N) N := by
  set m := Nat.findGreatest (fun k => k ^ 3 ≤ N) N with hm
  have hm3 : m ^ 3 ≤ N := Nat.findGreatest_spec (P := fun k => k ^ 3 ≤ N) (Nat.zero_le N)
    (by simp)
  set f : ℕ × Fin 10 → ℕ := fun p => (p.1 + 2) ^ 3 + (p.2 : ℕ) with hf
  have hinj : Set.InjOn f Set.univ := blocks10_injective.injOn
  constructor
  · have hsub : (((Finset.range (m - 2)) ×ˢ Finset.univ).image f : Set ℕ) ⊆
        blocks10 ∩ Set.Icc 1 N := by
      intro x hx
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
        Finset.mem_range, Finset.mem_univ, and_true] at hx
      obtain ⟨⟨k, j⟩, hk, rfl⟩ := hx
      refine ⟨⟨(k, j), rfl⟩, ?_, ?_⟩
      · simp only [hf]
        have : 1 ≤ (k + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
        omega
      · have h1 := cube_gap k
        have h2 : (k + 3) ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left (by omega) 3
        have := j.isLt
        simp only [hf]
        omega
    have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ blocks10_injective,
      Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin] at hcard
    linarith
  · have hsub : blocks10 ∩ Set.Icc 1 N ⊆
        (((Finset.range m) ×ˢ Finset.univ).image f : Set ℕ) := by
      rintro x ⟨⟨⟨k, j⟩, rfl⟩, -, hx⟩
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
        Finset.mem_range, Finset.mem_univ, and_true]
      refine ⟨(k, j), ?_, rfl⟩
      have hk3 : (k + 2) ^ 3 ≤ N := by simp only at hx; omega
      have hkN : k + 2 ≤ N := by
        have : k + 2 ≤ (k + 2) ^ 3 := by
          calc k + 2 = (k + 2) ^ 1 := (pow_one _).symm
            _ ≤ (k + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
        omega
      have := Nat.le_findGreatest (P := fun k => k ^ 3 ≤ N) hkN hk3
      omega
    have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at hcard
    refine hcard.trans ((Finset.card_image_le).trans ?_)
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- The normalised count of `blocks10` tends to `10`. -/
theorem tendsto_ratio_blocks10 : Filter.Tendsto (ratio blocks10) Filter.atTop (nhds 10) := by
  have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 3 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlow : Filter.Tendsto (fun N : ℕ => 10 - 30 * ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹) Filter.atTop
      (nhds 10) := by
    simpa using tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp ht).const_mul 30)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    obtain ⟨h1, h2⟩ := count_bounds N
    obtain ⟨c1, -⟩ := ncard_blocks10_bounds N
    set m := Nat.findGreatest (fun k => k ^ 3 ≤ N) N
    have hpos : 0 < (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
    have hm2 : (m : ℝ) ≤ ((m - 2 : ℕ) : ℝ) + 2 := by
      have : m ≤ (m - 2) + 2 := by omega
      exact_mod_cast this
    have hc : (10 : ℝ) * ((m - 2 : ℕ) : ℝ) ≤ ((blocks10 ∩ Set.Icc 1 N).ncard : ℝ) := by
      exact_mod_cast c1
    rw [ratio, le_div_iff₀ hpos, sub_mul, mul_assoc, inv_mul_cancel₀ hpos.ne']
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    obtain ⟨h1, -⟩ := count_bounds N
    obtain ⟨-, c2⟩ := ncard_blocks10_bounds N
    have hpos : 0 < (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
    have hc : ((blocks10 ∩ Set.Icc 1 N).ncard : ℝ) ≤
        10 * ((Nat.findGreatest (fun k => k ^ 3 ≤ N) N : ℕ) : ℝ) := by
      exact_mod_cast c2
    rw [ratio, div_le_iff₀ hpos]
    linarith

/-- Both limits of `blocks10` equal `10`. -/
theorem limits_blocks10 : lowerLimit blocks10 = 10 ∧ upperLimit blocks10 = 10 :=
  ⟨tendsto_ratio_blocks10.liminf_eq, tendsto_ratio_blocks10.limsup_eq⟩

/-- The cube of a real cube root. -/
theorem rpow_third_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- `a < x ^ (1/3)` from `a ^ 3 < x`. -/
theorem lt_rpow_third {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (h : a ^ 3 < x) :
    a < x ^ (1 / 3 : ℝ) :=
  (pow_lt_pow_iff_left₀ ha (Real.rpow_nonneg hx _) (by norm_num : (3 : ℕ) ≠ 0)).1
    (by rw [rpow_third_pow hx]; exact h)

/-- `x ^ (1/3) < a` from `x < a ^ 3`. -/
theorem rpow_third_lt {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (h : x < a ^ 3) :
    x ^ (1 / 3 : ℝ) < a :=
  (pow_lt_pow_iff_left₀ (Real.rpow_nonneg hx _) ha (by norm_num : (3 : ℕ) ≠ 0)).1
    (by rw [rpow_third_pow hx]; exact h)

/-- `S_1(1) = h_1(1) ^ 2 h_1(2) > 9/800`, from `5/4 < 2 ^ (1/3) < 63/50 < 36/25 < 3 ^ (1/3)`. -/
theorem blockSum_one_one : 9 / 800 < blockSum 1 1 := by
  have a1 : (5 / 4 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := lt_rpow_third (by norm_num) (by norm_num)
    (by norm_num)
  have a2 : (2 : ℝ) ^ (1 / 3 : ℝ) < 63 / 50 := rpow_third_lt (by norm_num) (by norm_num)
    (by norm_num)
  have a3 : (36 / 25 : ℝ) < (3 : ℝ) ^ (1 / 3 : ℝ) := lt_rpow_third (by norm_num) (by norm_num)
    (by norm_num)
  have e1 : blockProfile 1 1 = max 0 ((2 : ℝ) ^ (1 / 3 : ℝ) - 1) := by
    simp only [blockProfile, Nat.cast_one, one_mul, Real.one_rpow, one_add_one_eq_two]
  have e2 : blockProfile 1 2 = max 0 ((3 : ℝ) ^ (1 / 3 : ℝ) - (2 : ℝ) ^ (1 / 3 : ℝ)) := by
    simp only [blockProfile, Nat.cast_ofNat, one_mul]
    rw [show (2 : ℝ) + 1 = 3 by norm_num]
  have p1 : 1 / 4 < blockProfile 1 1 := by
    rw [e1]
    exact lt_max_of_lt_right (by linarith)
  have p2 : 9 / 50 < blockProfile 1 2 := by
    rw [e2]
    exact lt_max_of_lt_right (by linarith)
  have hs : blockSum 1 1 = blockProfile 1 1 * blockProfile 1 1 * blockProfile 1 (1 + 1) := by
    simp [blockSum]
  rw [hs]
  have : (1 / 4 : ℝ) * (1 / 4) * (9 / 50) < blockProfile 1 1 * blockProfile 1 1 *
      blockProfile 1 2 := by
    apply mul_lt_mul'' (mul_lt_mul'' p1 p1 (by norm_num) (by norm_num)) p2 (by norm_num)
      (by norm_num)
  norm_num at this ⊢
  linarith

/-- The block law fails for `blocks10` at the first truncation: `10 ^ 3 S_1(10 / 10) > 6`. -/
theorem not_law_blocks10 :
    ¬ ∀ I : ℕ, lowerLimit blocks10 ^ 3 * blockSum (upperLimit blocks10 / lowerLimit blocks10) I
      ≤ 6 := by
  intro h
  have h1 := h 1
  rw [limits_blocks10.1, limits_blocks10.2, div_self (by norm_num : (10 : ℝ) ≠ 0)] at h1
  have := blockSum_one_one
  nlinarith

/-! ### The boundary of `DivergenceStatement`: at ratio `2` every block sum is `0` -/

/-- `h_2(i) = 0` for `i ≥ 1`, since `i + 1 ≤ 8 i`. -/
theorem blockProfile_two {i : ℕ} (hi : 1 ≤ i) : blockProfile 2 i = 0 := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hx : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
  have hy : 0 ≤ (2 : ℝ) * (i : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hle : ((i : ℝ) + 1) ^ (1 / 3 : ℝ) ≤ 2 * (i : ℝ) ^ (1 / 3 : ℝ) := by
    refine (pow_le_pow_iff_left₀ (Real.rpow_nonneg hx _) hy (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
    rw [rpow_third_pow hx, mul_pow, rpow_third_pow (by positivity)]
    linarith
  rw [blockProfile]
  exact max_eq_left (by linarith)

/-- At ratio `2` all block sums vanish: the divergence is a property of the ratio `1`. -/
theorem blockSum_two (I : ℕ) : blockSum 2 I = 0 := by
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
  rw [blockProfile_two (Finset.mem_Icc.1 hi).1]
  ring

end BThreeBlockLaw
