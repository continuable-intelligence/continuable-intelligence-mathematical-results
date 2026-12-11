import BlockJacobi.Finite

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-!
# The whole line

Eigenvectors on `ℤ` are cut to the window `[-L, L]`; the forms of the cut vectors converge.
-/

namespace BlockJacobi

open Finset Matrix Filter Topology
open scoped ComplexOrder

variable {q : ℕ}

/-! ## Norm bounds of the blocks -/

theorem norm_act_le_sqrt {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℂ) (x : EuclideanSpace ℂ κ) : ‖act M x‖ ≤ √(frob M) * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h0 : 0 ≤ frob M := by unfold frob; positivity
  rw [mul_pow, Real.sq_sqrt h0, frob, sum_comm, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have h1 : ‖(act M x).ofLp i‖ ≤ ∑ j, ‖M i j‖ * ‖x.ofLp j‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact sum_congr rfl fun j _ => norm_mul _ _
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)

theorem norm_act_block_le (A : Matrix (Fin q) (Fin q) ℂ) (x : EuclideanSpace ℂ (Fin q)) :
    ‖act A x‖ ≤ (1 + excess A) * ‖x‖ := by
  obtain ⟨C, Y, Z, hA, hC, hY, hZ⟩ := exists_split A
  have h1 := norm_act_le_sqrt Y (act Zᴴ x)
  have h2 := norm_act_le_sqrt Zᴴ x
  rw [frob_conjTranspose, hZ] at h2
  rw [hY] at h1
  have h3 := Real.mul_self_sqrt (excess_nonneg A)
  have h4 : ‖act (Y * Zᴴ) x‖ ≤ excess A * ‖x‖ := by
    rw [← act_act]
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)).trans (le_of_eq ?_))
    rw [← mul_assoc, h3]
  have h5 : act A x = act C x + act (Y * Zᴴ) x := by
    rw [← add_act, ← hA]
  rw [h5, add_mul, one_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC x) h4)

theorem norm_act_adjoint_le {C : Matrix (Fin q) (Fin q) ℂ} {c : ℝ}
    (h : ∀ x, ‖act C x‖ ≤ c * ‖x‖) (x : EuclideanSpace ℂ (Fin q)) : ‖act Cᴴ x‖ ≤ c * ‖x‖ := by
  have h1 : ‖act Cᴴ x‖ ^ 2 ≤ ‖x‖ * (c * ‖act Cᴴ x‖) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (act Cᴴ x), inner_act', conjTranspose_conjTranspose]
    exact (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)))
  rcases (norm_nonneg (act Cᴴ x)).eq_or_lt with h0 | h0
  · rw [← h0]; exact (norm_nonneg _).trans (h x)
  · nlinarith

/-! ## The window -/

/-- The part of a sequence in the window `[-L, L]`. -/
noncomputable def win (L : ℕ) (v : ℤ → EuclideanSpace ℂ (Fin q)) :
    EuclideanSpace ℂ (Fin (2 * L + 1) × Fin q) :=
  WithLp.toLp 2 fun i => v ((i.1 : ℕ) - L : ℤ) i.2

theorem blk_win (L : ℕ) (v : ℤ → EuclideanSpace ℂ (Fin q)) {n : ℕ} (hn : n < 2 * L + 1) :
    blk (win L v) n = v (n - L : ℤ) := by
  ext a
  simp [blk, win, hn]

theorem sum_window {E : Type*} [AddCommMonoid E] (F : ℤ → E) (L : ℕ) :
    ∑ n ∈ range (2 * L + 1), F (n - L : ℤ) = ∑ n ∈ Icc (-L : ℤ) L, F n := by
  refine sum_bij (fun n _ => (n - L : ℤ)) (fun n hn => ?_) (fun a _ b _ h => ?_) (fun m hm => ?_)
    fun _ _ => rfl
  · rw [mem_range] at hn
    rw [mem_Icc]
    omega
  · omega
  · rw [mem_Icc] at hm
    refine ⟨(m + L).toNat, ?_, ?_⟩
    · rw [mem_range]; omega
    · omega

theorem inner_jacobi {N : ℕ} (A B : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (x y : EuclideanSpace ℂ (Fin N × Fin q)) :
    inner ℂ x (act (jacobi N A B) y) =
      ∑ n ∈ range N, inner ℂ (blk x n) (act (B n) (blk y n)) +
        (∑ n ∈ range N, inner ℂ (blk x n) (act (A n) (blk y (n + 1))) +
          ∑ n ∈ range N, inner ℂ (blk x (n + 1)) (act (A n)ᴴ (blk y n))) := by
  rw [jacobi_eq, add_act, add_act, inner_add_right, inner_add_right, inner_blk, inner_blk,
    inner_act (up N A)ᴴ, conjTranspose_conjTranspose, inner_blk (act (up N A) x)]
  congr 1
  · refine sum_congr rfl fun n hn => ?_
    rw [blk_dg B y (mem_range.mp hn)]
  congr 1
  · refine sum_congr rfl fun n hn => ?_
    rw [blk_up A y (mem_range.mp hn)]
  · refine sum_congr rfl fun n hn => ?_
    rw [blk_up A x (mem_range.mp hn), inner_act']

/-- The boundary term of the window. -/
noncomputable def boundary (A : ℤ → Matrix (Fin q) (Fin q) ℂ)
    (w v : ℤ → EuclideanSpace ℂ (Fin q)) (L : ℕ) : ℂ :=
  inner ℂ (w (-L : ℤ)) (act (A (-L - 1 : ℤ))ᴴ (v (-L - 1 : ℤ))) +
    inner ℂ (w (L : ℤ)) (act (A (L : ℤ)) (v (L + 1 : ℤ)))

theorem inner_window {A B : ℤ → Matrix (Fin q) (Fin q) ℂ} {v : ℤ → EuclideanSpace ℂ (Fin q)}
    {e : ℝ} (hv : ∀ n, act (A (n - 1))ᴴ (v (n - 1)) + act (B n) (v n) + act (A n) (v (n + 1)) =
      (e : ℂ) • v n) (w : ℤ → EuclideanSpace ℂ (Fin q)) (L : ℕ) :
    inner ℂ (win L w) (act (jacobi (2 * L + 1) (fun n => A (n - L : ℤ))
        fun n => B (n - L : ℤ)) (win L v)) =
      e * ∑ n ∈ range (2 * L + 1), inner ℂ (w (n - L : ℤ)) (v (n - L : ℤ)) -
        boundary A w v L := by
  let a : ℕ → ℂ := fun n => inner ℂ (w (n - L : ℤ)) (act (A (n - L : ℤ)) (v (n - L + 1 : ℤ)))
  let c : ℕ → ℂ := fun n =>
    inner ℂ (w (n - L : ℤ)) (act (A (n - L - 1 : ℤ))ᴴ (v (n - L - 1 : ℤ)))
  let d : ℕ → ℂ := fun n => inner ℂ (w (n - L : ℤ)) (act (B (n - L : ℤ)) (v (n - L : ℤ)))
  have e1 : (e : ℂ) * ∑ n ∈ range (2 * L + 1), inner ℂ (w (n - L : ℤ)) (v (n - L : ℤ)) =
      ∑ n ∈ range (2 * L + 1), c n + ∑ n ∈ range (2 * L + 1), d n +
        ∑ n ∈ range (2 * L + 1), a n := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [← inner_smul_right, ← hv, inner_add_right, inner_add_right]
  have e2 : ∑ n ∈ range (2 * L + 1), c n = ∑ n ∈ range (2 * L), c (n + 1) + c 0 :=
    sum_range_succ' c (2 * L)
  have e3 : ∑ n ∈ range (2 * L + 1), a n = ∑ n ∈ range (2 * L), a n + a (2 * L) :=
    sum_range_succ a (2 * L)
  have e4 : boundary A w v L = c 0 + a (2 * L) := by
    simp only [boundary, a, c]
    have h1 : ((0 : ℕ) - L : ℤ) = -L := by simp
    have h2 : ((2 * L : ℕ) - L : ℤ) = L := by push_cast; ring
    rw [h1, h2]
  have f1 : ∑ n ∈ range (2 * L + 1), inner ℂ (blk (win L w) n)
      (act (B (n - L : ℤ)) (blk (win L v) n)) = ∑ n ∈ range (2 * L + 1), d n := by
    refine sum_congr rfl fun n hn => ?_
    rw [blk_win L w (mem_range.mp hn), blk_win L v (mem_range.mp hn)]
  have e0 : ∀ M : Matrix (Fin q) (Fin q) ℂ, act M (0 : EuclideanSpace ℂ (Fin q)) = 0 := by
    intro M; ext; simp [act]
  have hcast : ∀ n : ℕ, (((n + 1 : ℕ) : ℤ) - L : ℤ) = n - L + 1 := by
    intro n; push_cast; ring
  have f2 : ∑ n ∈ range (2 * L + 1), inner ℂ (blk (win L w) n)
      (act (A (n - L : ℤ)) (blk (win L v) (n + 1))) = ∑ n ∈ range (2 * L), a n := by
    rw [sum_range_succ, blk_of_le (win L v) le_rfl, e0, inner_zero_right, add_zero]
    refine sum_congr rfl fun n hn => ?_
    have := mem_range.mp hn
    rw [blk_win L w (by omega), blk_win L v (by omega), hcast]
  have f3 : ∑ n ∈ range (2 * L + 1), inner ℂ (blk (win L w) (n + 1))
      (act (A (n - L : ℤ))ᴴ (blk (win L v) n)) = ∑ n ∈ range (2 * L), c (n + 1) := by
    rw [sum_range_succ, blk_of_le (win L w) le_rfl, inner_zero_left, add_zero]
    refine sum_congr rfl fun n hn => ?_
    have := mem_range.mp hn
    simp only [c]
    rw [blk_win L w (by omega), blk_win L v (by omega), hcast, add_sub_cancel_right]
  rw [inner_jacobi, f1, f2, f3, e1, e2, e3, e4]
  ring

/-! ## Limits -/

local notation "ℓ2" => lp (fun _ : ℤ => EuclideanSpace ℂ (Fin q)) 2

theorem tendsto_gram (w v : ℓ2) :
    Tendsto (fun L : ℕ => ∑ n ∈ range (2 * L + 1), inner ℂ (w (n - L : ℤ)) (v (n - L : ℤ)))
      atTop (𝓝 (inner ℂ w v)) := by
  have h := (lp.hasSum_inner (𝕜 := ℂ) w v).comp (tendsto_Icc_neg (R := ℤ))
  refine h.congr fun L => ?_
  exact (sum_window (fun n => inner ℂ (w n) (v n)) L).symm

theorem tendsto_norm_zero (v : ℓ2) : Tendsto (fun n : ℤ => ‖v n‖) cofinite (𝓝 0) := by
  have h := (lp.summable_inner (𝕜 := ℂ) v v).tendsto_cofinite_zero
  have h1 : Tendsto (fun n : ℤ => √‖inner ℂ (v n) (v n)‖) cofinite (𝓝 √‖(0 : ℂ)‖) :=
    (Real.continuous_sqrt.tendsto _).comp h.norm
  rw [norm_zero, Real.sqrt_zero] at h1
  refine h1.congr fun n => ?_
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

theorem tendsto_boundary {A : ℤ → Matrix (Fin q) (Fin q) ℂ} {M : ℝ}
    (hM : ∀ n x, ‖act (A n) x‖ ≤ M * ‖x‖) (w v : ℓ2) :
    Tendsto (fun L : ℕ => boundary A w v L) atTop (𝓝 0) := by
  have hM' := fun n => norm_act_adjoint_le (hM n)
  have t1 : Tendsto (fun L : ℕ => ‖v (-L - 1 : ℤ)‖) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    refine (tendsto_norm_zero v).comp (Function.Injective.tendsto_cofinite fun a b h => ?_)
    omega
  have t2 : Tendsto (fun L : ℕ => ‖v (L + 1 : ℤ)‖) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    refine (tendsto_norm_zero v).comp (Function.Injective.tendsto_cofinite fun a b h => ?_)
    omega
  have t : Tendsto (fun L : ℕ => ‖w‖ * (M * ‖v (-L - 1 : ℤ)‖) + ‖w‖ * (M * ‖v (L + 1 : ℤ)‖))
      atTop (𝓝 0) := by
    have := ((t1.const_mul M).const_mul ‖w‖).add ((t2.const_mul M).const_mul ‖w‖)
    simpa using this
  refine squeeze_zero_norm (fun L => ?_) t
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul (lp.norm_apply_le_norm two_ne_zero w _)
      (hM' _ _) (norm_nonneg _) (norm_nonneg _))
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul (lp.norm_apply_le_norm two_ne_zero w _)
      (hM _ _) (norm_nonneg _) (norm_nonneg _))

theorem inner_combination {H σ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype σ]
    (α : σ → ℂ) (a b : σ → H) :
    inner ℂ (∑ i, α i • a i) (∑ j, α j • b j) =
      ∑ i, ∑ j, starRingEnd ℂ (α i) * (α j * inner ℂ (a i) (b j)) := by
  rw [sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_right]

theorem quad_bound {σ : Type*} [Fintype σ] [DecidableEq σ] (c : σ → σ → ℂ) (d : σ → ℝ) (δ : ℝ)
    (h : ∀ i j, ‖c i j - if i = j then (d i : ℂ) else 0‖ ≤ δ) (α : σ → ℂ) :
    ∑ i, d i * ‖α i‖ ^ 2 - δ * Fintype.card σ * ∑ i, ‖α i‖ ^ 2 ≤
      (∑ i, ∑ j, starRingEnd ℂ (α i) * (α j * c i j)).re := by
  have e1 : ∑ i, ∑ j, starRingEnd ℂ (α i) * (α j * c i j) =
      ∑ i, ((d i * ‖α i‖ ^ 2 : ℝ) : ℂ) + ∑ i, ∑ j, starRingEnd ℂ (α i) *
        (α j * (c i j - if i = j then (d i : ℂ) else 0)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : ((d i * ‖α i‖ ^ 2 : ℝ) : ℂ) =
        ∑ j, starRingEnd ℂ (α i) * (α j * if i = j then (d i : ℂ) else 0) := by
      simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
      rw [← mul_assoc, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [this, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have e2 : ‖∑ i, ∑ j, starRingEnd ℂ (α i) * (α j * (c i j - if i = j then (d i : ℂ) else 0))‖ ≤
      δ * (∑ i, ‖α i‖) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    have := mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (norm_nonneg (α i)) (norm_nonneg (α j)))
    linarith
  have e3 : (∑ i, ‖α i‖) ^ 2 ≤ Fintype.card σ * ∑ i, ‖α i‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset σ)) (f := fun i => ‖α i‖)
  have e4 := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans e2)
  rw [e1, Complex.add_re, ← Complex.ofReal_sum, Complex.ofReal_re]
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨i⟩⟩
  · simp
  · have hδ : 0 ≤ δ := (norm_nonneg _).trans (h i i)
    nlinarith [mul_le_mul_of_nonneg_left e3 hδ]

/-! ## The inequality above `2` -/

theorem line_upper {A B K : ℤ → Matrix (Fin q) (Fin q) ℂ}
    (hK : ∀ n, (K n * (K n)ᴴ - B n).PosSemidef) (hKs : Summable fun n => frob (K n))
    (hAs : Summable fun n => excess (A n)) {σ : Type*} [Fintype σ] [DecidableEq σ]
    (E : σ → ℝ) (hE : ∀ i, 2 < E i) (u : σ → ℓ2) (hu : Orthonormal ℂ u)
    (heig : ∀ i n, act (A (n - 1))ᴴ (u i (n - 1)) + act (B n) (u i n) + act (A n) (u i (n + 1)) =
      (E i : ℂ) • u i n) :
    ∑ i, √(E i ^ 2 - 4) ≤ ∑' n, frob (K n) + 2 * ∑' n, excess (A n) := by
  have hK0 : ∀ n, 0 ≤ frob (K n) := fun n => by unfold frob; positivity
  have hM : ∀ n x, ‖act (A n) x‖ ≤ (1 + ∑' n, excess (A n)) * ‖x‖ := fun n x =>
    (norm_act_block_le (A n) x).trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (hAs.le_tsum n fun m _ => excess_nonneg (A m)) 1) (norm_nonneg x))
  -- the inequality with energies lowered by `η`
  have key : ∀ η : ℝ, 0 < η → (∀ i, 2 < E i - η) →
      ∑ i, √((E i - η) ^ 2 - 4) ≤ ∑' n, frob (K n) + 2 * ∑' n, excess (A n) := by
    intro η hη hEη
    let g : ℕ → σ → σ → ℂ := fun L i j =>
      ∑ n ∈ range (2 * L + 1), inner ℂ (u i (n - L : ℤ)) (u j (n - L : ℤ))
    let b : ℕ → σ → σ → ℂ := fun L i j => boundary A (u i) (u j) L
    have hg : ∀ i j, Tendsto (fun L => g L i j) atTop (𝓝 (if i = j then 1 else 0)) := by
      intro i j
      have := tendsto_gram (u i) (u j)
      rwa [orthonormal_iff_ite.mp hu i j] at this
    have hb : ∀ i j, Tendsto (fun L => b L i j) atTop (𝓝 0) := fun i j =>
      tendsto_boundary hM (u i) (u j)
    set k : ℝ := Fintype.card σ + 1 with hk
    have hk0 : 0 < k := by positivity
    have ev1 : ∀ᶠ L in atTop, ∀ i j, ‖g L i j - if i = j then ((1 : ℝ) : ℂ) else 0‖ ≤ 1 / k := by
      rw [eventually_all]
      intro i
      rw [eventually_all]
      intro j
      have := ((hg i j).sub_const (if i = j then (1 : ℂ) else 0)).norm
      rw [sub_self, norm_zero] at this
      refine (this.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / k by positivity))).mono
        fun L hL => ?_
      simpa using hL.le
    have ev2 : ∀ᶠ L in atTop, ∀ a i j,
        ‖(((E j - E a + η : ℝ) : ℂ) * g L i j - b L i j) -
          if i = j then ((E i - E a + η : ℝ) : ℂ) else 0‖ ≤ η / k := by
      rw [eventually_all]
      intro a
      rw [eventually_all]
      intro i
      rw [eventually_all]
      intro j
      have h1 := (((hg i j).const_mul ((E j - E a + η : ℝ) : ℂ)).sub (hb i j)).sub_const
        (if i = j then ((E i - E a + η : ℝ) : ℂ) else 0)
      have h2 : ((E j - E a + η : ℝ) : ℂ) * (if i = j then 1 else 0) - 0 -
          (if i = j then ((E i - E a + η : ℝ) : ℂ) else 0) = 0 := by
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [h2] at h1
      have h3 := h1.norm
      rw [norm_zero] at h3
      exact (h3.eventually (gt_mem_nhds (show (0 : ℝ) < η / k by positivity))).mono
        fun L hL => hL.le
    obtain ⟨L, hL1, hL2⟩ := (ev1.and ev2).exists
    let f := Fintype.linearCombination ℂ (fun i => win L (u i))
    let J := jacobi (2 * L + 1) (fun n => A (n - L : ℤ)) fun n => B (n - L : ℤ)
    have hg' : ∀ i j, inner ℂ (win L (u i)) (win L (u j)) = g L i j := by
      intro i j
      rw [inner_blk]
      refine sum_congr rfl fun n hn => ?_
      rw [blk_win L _ (mem_range.mp hn), blk_win L _ (mem_range.mp hn)]
    have hff : ∀ α, inner ℂ (f α) (f α) =
        ∑ i, ∑ j, starRingEnd ℂ (α i) * (α j * g L i j) := by
      intro α
      simp only [f, Fintype.linearCombination_apply, inner_combination, hg']
    have hJf : ∀ α, act J (f α) = ∑ j, α j • act J (win L (u j)) := by
      intro α
      let g : EuclideanSpace ℂ (Fin (2 * L + 1) × Fin q) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin (2 * L + 1) × Fin q) :=
        { toFun := act J, map_add' := act_add _, map_smul' := act_smul _ }
      change g _ = ∑ j, α j • g _
      simp only [f, Fintype.linearCombination_apply, map_sum, map_smul]
    have hfJ : ∀ α, inner ℂ (f α) (act J (f α)) =
        ∑ i, ∑ j, starRingEnd ℂ (α i) * (α j * (E j * g L i j - b L i j)) := by
      intro α
      rw [hJf]
      simp only [f, Fintype.linearCombination_apply, inner_combination]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [inner_window (heig j) (u i) L]
    have hcard : (Fintype.card σ : ℝ) ≤ k := by rw [hk]; linarith
    have hsum : ∀ α : σ → ℂ, α ≠ 0 → 0 < ∑ i, ‖α i‖ ^ 2 := by
      intro α hα
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hα
      exact sum_pos' (fun _ _ => by positivity)
        ⟨i, mem_univ i, pow_pos (norm_pos_iff.mpr hi) 2⟩
    have hbound := block_core (N := 2 * L + 1) (A := fun n => A (n - L : ℤ))
      (K := fun n => K (n - L : ℤ)) (fun n => hK _) (fun i => E i - η) hEη f
      (fun α hα h0 => by
        have h1 := quad_bound (g L) (fun _ => 1) (1 / k) hL1 α
        rw [← hff, h0, inner_zero_left, Complex.zero_re] at h1
        simp only [one_mul] at h1
        have h2 : 1 / k * Fintype.card σ < 1 := by
          rw [one_div, inv_mul_lt_iff₀ hk0, mul_one, hk]
          linarith
        nlinarith [hsum α hα])
      (fun α a hα => by
        have h1 := quad_bound (fun i j => ((E j - E a + η : ℝ) : ℂ) * g L i j - b L i j)
          (fun i => E i - E a + η) (η / k) (hL2 a) α
        have h2 : ∑ i, ∑ j, starRingEnd ℂ (α i) *
            (α j * (((E j - E a + η : ℝ) : ℂ) * g L i j - b L i j)) =
            inner ℂ (f α) (act J (f α)) - ((E a - η : ℝ) : ℂ) * inner ℂ (f α) (f α) := by
          rw [hfJ, hff, mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun j _ => ?_
          push_cast
          ring
        rw [h2, Complex.sub_re, Complex.re_ofReal_mul] at h1
        have h3 : (inner ℂ (f α) (f α)).re = ‖f α‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (f α)
        rw [h3] at h1
        have h4 : η / k * Fintype.card σ * ∑ i, ‖α i‖ ^ 2 ≤
            ∑ i, (E i - E a + η) * ‖α i‖ ^ 2 := by
          have h5 : η / k * Fintype.card σ ≤ η := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hk0]
            exact mul_le_mul_of_nonneg_left hcard hη.le
          refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans ?_
          rw [mul_sum]
          refine sum_le_sum fun i _ => ?_
          by_cases hi : α i = 0
          · simp [hi]
          · have := hα i hi
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith)
    refine hbound.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ zero_le_two))
    · rw [sum_window (fun n => frob (K n)) L]
      exact hKs.sum_le_tsum _ fun n _ => hK0 n
    · refine le_trans (sum_le_sum_of_subset_of_nonneg
        (range_subset_range.mpr (Nat.sub_le _ 1)) fun n _ _ => excess_nonneg _) ?_
      rw [sum_window (fun n => excess (A n)) L]
      exact hAs.sum_le_tsum _ fun n _ => excess_nonneg (A n)
  have hcont : Tendsto (fun η : ℝ => ∑ i, √((E i - η) ^ 2 - 4)) (𝓝[>] 0)
      (𝓝 (∑ i, √(E i ^ 2 - 4))) := by
    have hc : Continuous fun η : ℝ => ∑ i, √((E i - η) ^ 2 - 4) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine le_of_tendsto hcont ?_
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i, 2 < E i - η := by
    rw [eventually_all]
    intro i
    have : Tendsto (fun η : ℝ => E i - η) (𝓝[>] 0) (𝓝 (E i - 0)) :=
      ((continuous_const.sub continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [sub_zero] at this
    exact this.eventually (lt_mem_nhds (hE i))
  filter_upwards [hev, self_mem_nhdsWithin] with η h1 h2
  exact key η h2 h1

/-! ## Both signs -/

theorem lineBound (q : ℕ) : LineBound q 1 4 := by
  intro A B hB hBs hAs k E u hu heig
  have heig' : ∀ i n, act (A (n - 1))ᴴ (u i (n - 1)) + act (B n) (u i n) + act (A n) (u i (n + 1)) =
      (E i : ℂ) • u i n := by
    intro i n
    ext a
    exact congrFun (heig i n) a
  have hPs : Summable fun n => tracePos (hB n) :=
    Summable.of_nonneg_of_le (fun n => tracePos_nonneg (hB n))
      (fun n => by linarith [pos_add_neg (hB n), traceNeg_nonneg (hB n)]) hBs
  have hNs : Summable fun n => traceNeg (hB n) :=
    Summable.of_nonneg_of_le (fun n => traceNeg_nonneg (hB n))
      (fun n => by linarith [pos_add_neg (hB n), tracePos_nonneg (hB n)]) hBs
  choose K hK hf using fun n => exists_pos (hB n)
  choose K' hK' hf' using fun n => exists_neg (hB n)
  have h1 := line_upper (A := A) (B := B) hK (by simpa only [hf] using hPs) hAs
    (fun i : {i // 2 < E i} => E i.1) (fun i => i.2) (fun i => u i.1)
    (hu.comp _ Subtype.val_injective) (fun i => heig' i.1)
  have h2 := line_upper (A := fun n => -A n) (B := fun n => -B n) hK'
    (by simpa only [hf'] using hNs) (by simpa only [excess_neg] using hAs)
    (fun i : {i // E i < -2} => -E i.1) (fun i => by have := i.2; linarith) (fun i => u i.1)
    (hu.comp _ Subtype.val_injective) (fun i n => by
      have e : ∀ (M : Matrix (Fin q) (Fin q) ℂ) (x : EuclideanSpace ℂ (Fin q)),
          act (-M) x = -act M x := by
        intro M x; ext; simp [act, neg_mulVec]
      rw [conjTranspose_neg, e, e, e, Complex.ofReal_neg, neg_smul, ← heig' i.1 n]
      abel)
  simp only [hf] at h1
  simp only [hf', excess_neg, neg_sq] at h2
  have h3 : ∑' n, traceAbs (hB n) = ∑' n, tracePos (hB n) + ∑' n, traceNeg (hB n) := by
    rw [← hPs.tsum_add hNs]
    exact tsum_congr fun n => (pos_add_neg (hB n)).symm
  have h4 : ∑ i, √(max (E i ^ 2 - 4) 0) =
      (∑ i : {i // 2 < E i}, √(E i.1 ^ 2 - 4)) + ∑ i : {i // E i < -2}, √(E i.1 ^ 2 - 4) := by
    simp only [sqrt_max_eq, sum_add_distrib]
    rw [← sum_filter, ← sum_filter]
    congr 1
    · exact (sum_subtype_eq_sum_filter (s := univ) (p := fun i => 2 < E i)
        (fun i => √(E i ^ 2 - 4))).symm.trans (sum_congr (by ext; simp) fun _ _ => rfl)
    · exact (sum_subtype_eq_sum_filter (s := univ) (p := fun i => E i < -2)
        (fun i => √(E i ^ 2 - 4))).symm.trans (sum_congr (by ext; simp) fun _ _ => rfl)
  rw [h3, h4]
  linarith

end BlockJacobi
