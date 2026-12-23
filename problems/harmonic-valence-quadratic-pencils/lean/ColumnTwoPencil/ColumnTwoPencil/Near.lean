import ColumnTwoPencil.FarCount
import ColumnTwoPencil.Critical

set_option autoImplicit false

/-!
# The near zeros: real roots, critical points and imaginary-axis crossings

The base points of the near count are
* the `n` real roots `(k + 1, 0)` of `T_n`, zeros of the member for every `ε`;
* the `n − 1` points `(c_k, 0)` at the critical points `c_k ∈ (k + 1, k + 2)` (
  `crit_persist`);
* the `2⌊(n − 1)/2⌋` points `(0, ±y)` at the crossings `Im T_n(iy) = 0`, `y > 0` (
  `axis_persist`; the count is `ncard_crossings`, the negative ones by `phi_neg`).

They are pairwise distinct, and each persists for small `ε > 0`; `near_piece` gathers them
(`eventually_exists_subset`) inside one disc `‖z‖ < R`.
-/

open Polynomial Filter Topology

namespace ColumnTwoPencil

/-- The crossings `y > 0` of `Im T_n(iy) = 0`. -/
def crossPos (n : ℕ) : Set ℝ := {y : ℝ | 0 < y ∧ ((Tn n).eval (Complex.I * y)).im = 0}

/-- The real roots `(k + 1, 0)`, `k < n`. -/
noncomputable def realPts (n : ℕ) : Finset (ℝ × ℝ) :=
  (Finset.range n).image fun k : ℕ => ((k : ℝ) + 1, (0 : ℝ))

/-- The critical points `(c_k, 0)`, `k < n − 1`. -/
noncomputable def critPts (n : ℕ) : Finset (ℝ × ℝ) :=
  (Finset.range (n - 1)).image fun k => (crit n k, (0 : ℝ))

/-- The crossings `(0, ±y)`. -/
def crossPts (n : ℕ) : Set (ℝ × ℝ) :=
  (fun y => ((0 : ℝ), y)) '' crossPos n ∪ (fun y => ((0 : ℝ), -y)) '' crossPos n

/-- All base points of the near count. -/
def nearPts (n : ℕ) : Set (ℝ × ℝ) := (realPts n : Set (ℝ × ℝ)) ∪ (critPts n : Set (ℝ × ℝ)) ∪
  crossPts n

theorem ncard_crossPos {n : ℕ} (hn : 1 ≤ n) : (crossPos n).ncard = (n - 1) / 2 :=
  ncard_crossings hn

theorem crossPos_finite {n : ℕ} (hn : 3 ≤ n) : (crossPos n).Finite :=
  Set.finite_of_ncard_ne_zero (by rw [ncard_crossPos (by omega)]; omega)

theorem card_realPts (n : ℕ) : (realPts n).card = n := by
  rw [realPts, Finset.card_image_of_injective, Finset.card_range]
  intro a b h
  have := congrArg Prod.fst h
  simp only [add_left_inj, Nat.cast_inj] at this
  exact this

theorem card_critPts (n : ℕ) : (critPts n).card = n - 1 := by
  rw [critPts, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb h
  exact crit_injOn ha hb (congrArg Prod.fst h)

theorem ncard_crossPts {n : ℕ} (hn : 3 ≤ n) : (crossPts n).ncard = 2 * ((n - 1) / 2) := by
  have hf := crossPos_finite hn
  have hd : Disjoint ((fun y => ((0 : ℝ), y)) '' crossPos n)
      ((fun y => ((0 : ℝ), -y)) '' crossPos n) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have := congrArg Prod.snd hab
    simp only at this
    linarith [ha.1, hb.1]
  have i1 : Function.Injective fun y : ℝ => ((0 : ℝ), y) := fun a b h => congrArg Prod.snd h
  have i2 : Function.Injective fun y : ℝ => ((0 : ℝ), -y) := fun a b h => by
    simpa using congrArg Prod.snd h
  rw [crossPts, Set.ncard_union_eq hd (hf.image _) (hf.image _),
    Set.ncard_image_of_injective _ i1, Set.ncard_image_of_injective _ i2,
    ncard_crossPos (by omega)]
  ring

theorem nearPts_finite {n : ℕ} (hn : 3 ≤ n) : (nearPts n).Finite :=
  (((realPts n).finite_toSet).union (critPts n).finite_toSet).union
    (((crossPos_finite hn).image _).union ((crossPos_finite hn).image _))

theorem ncard_nearPts {n : ℕ} (hn : 3 ≤ n) :
    (nearPts n).ncard = n + (n - 1) + 2 * ((n - 1) / 2) := by
  have hf := crossPos_finite hn
  have hRC : Disjoint (realPts n : Set (ℝ × ℝ)) (critPts n : Set (ℝ × ℝ)) := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hq
    simp only [realPts, critPts, Finset.coe_image, Finset.coe_range, Set.mem_image,
      Set.mem_Iio] at hp hq
    obtain ⟨k, hk, rfl⟩ := hp
    obtain ⟨j, hj, hjk⟩ := hq
    have h := congrArg Prod.fst hjk
    simp only at h
    have hm := crit_mem (n := n) (k := j) (by omega)
    rw [h] at hm
    have h1 : (j : ℝ) < k := by linarith [hm.1]
    have h2 : (k : ℝ) < j + 1 := by linarith [hm.2]
    have h1' : j < k := by exact_mod_cast h1
    have h2' : k < j + 1 := by exact_mod_cast h2
    omega
  have hX : Disjoint ((realPts n : Set (ℝ × ℝ)) ∪ (critPts n : Set (ℝ × ℝ))) (crossPts n) := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hq
    have h0 : p.2 = 0 := by
      rcases hp with hp | hp
      · simp only [realPts, Finset.coe_image, Set.mem_image] at hp
        obtain ⟨k, _, rfl⟩ := hp
        rfl
      · simp only [critPts, Finset.coe_image, Set.mem_image] at hp
        obtain ⟨k, _, rfl⟩ := hp
        rfl
    rcases hq with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · simp only at h0
      linarith [hy.1]
    · simp only at h0
      linarith [hy.1]
  rw [nearPts, Set.ncard_union_eq hX (((realPts n).finite_toSet).union (critPts n).finite_toSet)
    ((hf.image _).union (hf.image _)), Set.ncard_union_eq hRC (realPts n).finite_toSet
    (critPts n).finite_toSet, Set.ncard_coe_finset, Set.ncard_coe_finset, card_realPts,
    card_critPts, ncard_crossPts hn]

theorem continuous_toC : Continuous toC := contDiff_toC.continuous

/-- Every near base point persists for small `ε > 0`. -/
theorem near_persist {n : ℕ} (hn : 3 ≤ n) :
    ∀ p₀ ∈ nearPts n, ∀ U ∈ 𝓝 p₀, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ p ∈ U,
      p ∈ {p : ℝ × ℝ | toC p ∈ memberZeros n ε} := by
  intro p₀ hp₀ U hU
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  rcases hp₀ with (hp | hp) | hp
  · simp only [realPts, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine Eventually.of_forall fun ε => ⟨_, mem_of_mem_nhds hU, ?_⟩
    have e : toC ((k : ℝ) + 1, (0 : ℝ)) = (k : ℂ) + 1 := by simp [toC]
    simp only [Set.mem_ofPred_eq, e]
    exact natCast_succ_mem_zeroSet n _ hk
  · simp only [critPts, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    have hk2 : k + 2 ≤ n := by omega
    have hc0 : crit n k ≠ 0 := by
      have := (crit_mem hk2).1
      have : (0 : ℝ) < crit n k := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      exact this.ne'
    have h := crit_persist hc0 (crit_root hk2) (crit_deriv2_ne_zero hk2) U hU
    filter_upwards [(h.filter_mono nhdsWithin_le_nhds), hpos] with ε ⟨p, hpU, hp0⟩ hε
    exact ⟨p, hpU, toC_mem_zeroSet_of_critMap hε.ne' hp0⟩
  · have key : ∃ y₀ : ℝ, p₀ = (0, y₀) ∧ y₀ ≠ 0 ∧ Real.sin (phi n y₀) = 0 := by
      rcases hp with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · refine ⟨y, rfl, hy.1.ne', ?_⟩
        rw [← im_eval_Tn_I_mul_eq_zero_iff]
        exact hy.2
      · refine ⟨-y, rfl, neg_ne_zero.mpr hy.1.ne', ?_⟩
        rw [phi_neg, Real.sin_neg, neg_eq_zero, ← im_eval_Tn_I_mul_eq_zero_iff]
        exact hy.2
    obtain ⟨y₀, rfl, hy0, hs⟩ := key
    have h := axis_persist (by omega : 1 ≤ n) hy0 hs U hU
    filter_upwards [(h.filter_mono nhdsWithin_le_nhds), hpos] with ε ⟨p, hpU, hp0⟩ hε
    exact ⟨p, hpU, toC_mem_zeroSet_of_axisMap hε.ne' hp0⟩

/-- The near zeros, gathered: for small `ε > 0` the member has
`n + (n − 1) + 2⌊(n − 1)/2⌋` distinct zeros in one disc `‖z‖ < R`. -/
theorem near_piece {n : ℕ} (hn : 3 ≤ n) :
    ∃ R : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ F : Set ℂ, F.Finite ∧
      F.ncard = n + (n - 1) + 2 * ((n - 1) / 2) ∧ ∀ z ∈ F, z ∈ memberZeros n ε ∧ ‖z‖ < R := by
  have hfin := nearPts_finite hn
  obtain ⟨R0, hR0⟩ := (hfin.image fun p => ‖toC p‖).bddAbove
  refine ⟨R0 + 1, ?_⟩
  have hpers : ∀ p₀ ∈ nearPts n, ∀ U ∈ 𝓝 p₀, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ p ∈ U,
      p ∈ {p : ℝ × ℝ | toC p ∈ memberZeros n ε} ∩ {p : ℝ × ℝ | ‖toC p‖ < R0 + 1} := by
    intro p₀ hp₀
    have hb : ‖toC p₀‖ ≤ R0 := hR0 ⟨p₀, hp₀, rfl⟩
    have hV : {p : ℝ × ℝ | ‖toC p - toC p₀‖ < 1} ∈ 𝓝 p₀ :=
      (isOpen_lt (continuous_norm.comp (continuous_toC.sub continuous_const))
        continuous_const).mem_nhds (by simp)
    refine persist_inter (near_persist hn p₀ hp₀) hV (Eventually.of_forall fun ε p hp => ?_)
    simp only [Set.mem_ofPred_eq] at hp ⊢
    have := norm_le_insert' (toC p) (toC p₀)
    linarith
  filter_upwards [eventually_exists_subset hfin hpers] with ε ⟨F, hFf, hFc, hFG⟩
  refine ⟨toC '' F, hFf.image _, ?_, ?_⟩
  · rw [Set.ncard_image_of_injective _ toC_injective, hFc, ncard_nearPts hn]
  · rintro _ ⟨p, hp, rfl⟩
    exact hFG hp

end ColumnTwoPencil
