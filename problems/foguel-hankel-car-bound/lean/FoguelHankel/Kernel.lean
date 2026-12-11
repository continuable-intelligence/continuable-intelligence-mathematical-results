import FoguelHankel.Statement

set_option autoImplicit false

/-!
# Operators on `ℓ²(ι; H)` from kernels

A kernel whose finite sections are bounded by `M` is the kernel of an operator of norm at most `M`.
-/

namespace FoguelHankel

open Finset Filter Topology

variable {ι : Type} {H : Type} [NormedAddCommGroup H]

theorem hasSum_sq (x : lp (fun _ : ι => H) 2) : HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) x
  simpa using h

theorem sum_sq_le (x : lp (fun _ : ι => H) 2) (s : Finset ι) : ∑ i ∈ s, ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  sum_le_hasSum s (fun _ _ => by positivity) (hasSum_sq x)

theorem norm_le_of_sum_sq {x : lp (fun _ : ι => H) 2} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ s : Finset ι, ∑ i ∈ s, ‖x i‖ ^ 2 ≤ M ^ 2) : ‖x‖ ≤ M :=
  lp.norm_le_of_forall_sum_le (by norm_num) hM fun s => by simpa using h s

theorem memℓp_two {f : ι → H} {M : ℝ} (h : ∀ s : Finset ι, ∑ i ∈ s, ‖f i‖ ^ 2 ≤ M) :
    Memℓp (E := fun _ : ι => H) f 2 :=
  memℓp_gen' (C := M) fun s => by simpa using h s

variable [InnerProductSpace ℂ H] [CompleteSpace H]

theorem exists_of_kernel (t : ι → ι → H →L[ℂ] H) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ (I J : Finset ι) (x : ι → H),
      ∑ i ∈ I, ‖∑ j ∈ J, t i j (x j)‖ ^ 2 ≤ M ^ 2 * ∑ j ∈ J, ‖x j‖ ^ 2) :
    ∃ T : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2, ‖T‖ ≤ M ∧
      ∀ x i, HasSum (fun j => t i j (x j)) (T x i) := by
  have hrow : ∀ (x : lp (fun _ : ι => H) 2) (i : ι) (J : Finset ι),
      ‖∑ j ∈ J, t i j (x j)‖ ^ 2 ≤ M ^ 2 * ∑ j ∈ J, ‖x j‖ ^ 2 := fun x i J => by
    simpa using h {i} J x
  have hsum : ∀ (x : lp (fun _ : ι => H) 2) (i : ι), Summable fun j => t i j (x j) := fun x i => by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 (hasSum_sq x).summable (ε ^ 2 / (M ^ 2 + 1))
      (by positivity)
    refine ⟨s, fun J hJ => ?_⟩
    have h1 := hs J hJ
    rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => by positivity),
      lt_div_iff₀ (by positivity)] at h1
    have h2 := hrow x i J
    have h3 : 0 ≤ ∑ j ∈ J, ‖x j‖ ^ 2 := sum_nonneg fun _ _ => by positivity
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by nlinarith)
  have hbound : ∀ (x : lp (fun _ : ι => H) 2) (I : Finset ι),
      ∑ i ∈ I, ‖∑' j, t i j (x j)‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := fun x I => by
    have hlim : Tendsto (fun J : Finset ι => ∑ i ∈ I, ‖∑ j ∈ J, t i j (x j)‖ ^ 2) atTop
        (𝓝 (∑ i ∈ I, ‖∑' j, t i j (x j)‖ ^ 2)) :=
      tendsto_finsetSum _ fun i _ => ((hsum x i).hasSum.norm.pow 2)
    refine le_of_tendsto hlim (Eventually.of_forall fun J => (h I J x).trans ?_)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sum_sq_le x J) (by positivity)
  let f : lp (fun _ : ι => H) 2 →ₗ[ℂ] lp (fun _ : ι => H) 2 :=
    { toFun := fun x => ⟨fun i => ∑' j, t i j (x j), memℓp_two (hbound x)⟩
      map_add' := fun x y => by
        refine lp.ext (funext fun i => ?_)
        change ∑' j, t i j ((x + y : lp (fun _ : ι => H) 2) j) =
          ∑' j, t i j (x j) + ∑' j, t i j (y j)
        rw [← (hsum x i).tsum_add (hsum y i)]
        exact tsum_congr fun j => by rw [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c x => by
        refine lp.ext (funext fun i => ?_)
        change ∑' j, t i j ((c • x : lp (fun _ : ι => H) 2) j) = c • ∑' j, t i j (x j)
        rw [← (hsum x i).tsum_const_smul]
        exact tsum_congr fun j => by rw [lp.coeFn_smul, Pi.smul_apply, map_smul] }
  refine ⟨f.mkContinuous M fun x => norm_le_of_sum_sq (by positivity) (hbound x),
    f.mkContinuous_norm_le hM _, fun x i => (hsum x i).hasSum⟩

/-! ## Kernels on the indices below `L` -/

variable {L : ℕ∞}

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem entry_coe (x : Idx L → H) (i : Idx L) : entry x i = x i := dif_pos i.2

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem entry_of_not {x : Idx L → H} {n : ℕ} (h : ¬ (n : ℕ∞) < L) : entry x n = 0 := dif_neg h

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem entry_of {x : Idx L → H} {n : ℕ} (h : (n : ℕ∞) < L) : entry x n = x ⟨n, h⟩ := dif_pos h

open Classical in
omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- A sum over a finite set of indices is a sum over an initial segment of `ℕ`. -/
theorem sum_eq_range {G : Type} [AddCommMonoid G] (J : Finset (Idx L)) {N : ℕ}
    (hN : ∀ j ∈ J, (j : ℕ) < N) (g : ℕ → H → G) (hg : ∀ n, g n 0 = 0) (x : Idx L → H) :
    ∑ j ∈ J, g j (x j) = ∑ n ∈ range N, g n (entry (fun j => if j ∈ J then x j else 0) n) := by
  set y : Idx L → H := fun j => if j ∈ J then x j else 0 with hy
  have h1 : ∑ j ∈ J, g j (x j) = ∑ n ∈ J.map ⟨Subtype.val, Subtype.val_injective⟩,
      g n (entry y n) := by
    rw [sum_map]
    refine sum_congr rfl fun j hj => ?_
    simp only [Function.Embedding.coeFn_mk, entry_coe, hy, if_pos hj]
  rw [h1]
  refine sum_subset (fun n hn => ?_) fun n _ hn => ?_
  · obtain ⟨j, hj, rfl⟩ := mem_map.1 hn
    exact mem_range.2 (hN j hj)
  · by_cases h : (n : ℕ∞) < L
    · have : (⟨n, h⟩ : Idx L) ∉ J := fun hj => hn (mem_map.2 ⟨_, hj, rfl⟩)
      rw [entry_of h, hy]
      simp only [if_neg this, hg]
    · rw [entry_of_not h, hg]

theorem exists_of_kernel_nat (t : ℕ → ℕ → H →L[ℂ] H) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ (n : ℕ) (x : ℕ → H),
      ∑ i ∈ range n, ‖∑ j ∈ range n, t i j (x j)‖ ^ 2 ≤ M ^ 2 * ∑ j ∈ range n, ‖x j‖ ^ 2) :
    ∃ T : Seq L H →L[ℂ] Seq L H, ‖T‖ ≤ M ∧
      ∀ (x : Seq L H) (i : Idx L), HasSum (fun j : Idx L => t i j (x j)) (T x i) := by
  classical
  refine exists_of_kernel (fun i j : Idx L => t i j) hM fun I J x => ?_
  set N := (I ∪ J).sup (fun j => (j : ℕ)) + 1 with hN
  have hlt : ∀ j ∈ I ∪ J, (j : ℕ) < N := fun j hj =>
    Nat.lt_succ_of_le (le_sup (f := fun j : Idx L => (j : ℕ)) hj)
  have hI : ∀ j ∈ I, (j : ℕ) < N := fun j hj => hlt j (mem_union_left _ hj)
  have hJ : ∀ j ∈ J, (j : ℕ) < N := fun j hj => hlt j (mem_union_right _ hj)
  set y := entry (fun j => if j ∈ J then x j else 0) with hy
  have h1 : ∀ i : ℕ, ∑ j ∈ J, t i j (x j) = ∑ n ∈ range N, t i n (y n) := fun i =>
    sum_eq_range J hJ (fun n v => t i n v) (by simp) x
  have h2 : ∑ j ∈ J, ‖x j‖ ^ 2 = ∑ n ∈ range N, ‖y n‖ ^ 2 :=
    sum_eq_range J hJ (fun _ v => ‖v‖ ^ 2) (by simp) x
  simp_rw [h1, h2]
  refine le_trans ?_ (h N y)
  have h3 := sum_map I ⟨Subtype.val, Subtype.val_injective⟩
    fun i => ‖∑ n ∈ range N, t i n (y n)‖ ^ 2
  simp only [Function.Embedding.coeFn_mk] at h3
  rw [← h3]
  refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun _ _ _ => by positivity
  obtain ⟨j, hj, rfl⟩ := mem_map.1 hn
  exact mem_range.2 (hI j hj)

end FoguelHankel
