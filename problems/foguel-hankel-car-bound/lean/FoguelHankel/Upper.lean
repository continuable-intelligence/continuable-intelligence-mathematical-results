import FoguelHankel.Gamma
import FoguelHankel.Kernel

set_option autoImplicit false

/-!
# The upper bound

`G = [j α_{i+j-1} C_{i+j-1}]` satisfies `S^* G + Y = G S`, `‖G‖ ≤ 2B`, and the triangular operator
`[[1, t G], [0, t]]` carries `S^* ⊕ S` to `R`.
-/

namespace FoguelHankel

open Finset

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {L : ℕ∞}

/-! ## The four operators -/

/-- `S` is the forward shift. -/
def IsFwd (S : Seq L H →L[ℂ] Seq L H) : Prop :=
  ∀ (x : Seq L H) (i : Idx L), S x i = if (i : ℕ) = 0 then 0 else entry x (i - 1)

/-- `S'` is the backward shift. -/
def IsBwd (S' : Seq L H →L[ℂ] Seq L H) : Prop :=
  ∀ (x : Seq L H) (i : Idx L), S' x i = entry x (i + 1)

theorem exists_fwd : ∃ S : Seq L H →L[ℂ] Seq L H, ‖S‖ ≤ 1 ∧ IsFwd S := by
  obtain ⟨S, hS, h⟩ := exists_of_kernel_nat (L := L) (H := H) (M := 1)
    (fun i j => if i = j + 1 then 1 else 0) zero_le_one fun n x => by
      rcases n with _ | n
      · simp
      rw [sum_range_succ', one_pow, one_mul]
      have h0 : ∑ j ∈ range (n + 1),
          (if 0 = j + 1 then (1 : H →L[ℂ] H) else 0) (x j) = 0 :=
        sum_eq_zero fun j _ => by simp
      have h1 : ∀ i ∈ range n, ∑ j ∈ range (n + 1),
          (if i + 1 = j + 1 then (1 : H →L[ℂ] H) else 0) (x j) = x i := fun i hi => by
        rw [sum_eq_single i]
        · simp
        · intro j _ hj
          rw [if_neg (by omega)]; rfl
        · intro hn
          exact absurd (mem_range.2 (by rw [mem_range] at hi; omega)) hn
      rw [h0, sum_congr rfl fun i hi => by rw [h1 i hi], norm_zero, sum_range_succ]
      have := sq_nonneg ‖x n‖
      norm_num
  refine ⟨S, hS, fun x i => (h x i).unique ?_⟩
  split_ifs with h0
  · have hz : (fun j : Idx L => (if (i : ℕ) = j + 1 then (1 : H →L[ℂ] H) else 0) (x j)) =
        fun _ => 0 := funext fun j => by rw [if_neg (by omega)]; rfl
    rw [hz]
    exact hasSum_zero
  · have hlt : ((i - 1 : ℕ) : ℕ∞) < L :=
      lt_of_le_of_lt (by exact_mod_cast Nat.sub_le _ _) i.2
    rw [entry_of hlt]
    convert hasSum_single (f := fun j : Idx L =>
      (if (i : ℕ) = j + 1 then (1 : H →L[ℂ] H) else 0) (x j)) ⟨(i : ℕ) - 1, hlt⟩ (fun j hj => ?_)
      using 1
    · rw [if_pos (by simp only; omega)]; rfl
    · rw [if_neg (fun hij => hj (Subtype.ext (by simp only; omega)))]; rfl

theorem exists_bwd : ∃ S : Seq L H →L[ℂ] Seq L H, ‖S‖ ≤ 1 ∧ IsBwd S := by
  obtain ⟨S, hS, h⟩ := exists_of_kernel_nat (L := L) (H := H) (M := 1)
    (fun i j => if j = i + 1 then 1 else 0) zero_le_one fun n x => by
      rcases n with _ | n
      · simp
      rw [sum_range_succ, one_pow, one_mul]
      have h0 : ∑ j ∈ range (n + 1),
          (if j = n + 1 then (1 : H →L[ℂ] H) else 0) (x j) = 0 :=
        sum_eq_zero fun j hj => by
          rw [if_neg (by rw [mem_range] at hj; omega)]; rfl
      have h1 : ∀ i ∈ range n, ∑ j ∈ range (n + 1),
          (if j = i + 1 then (1 : H →L[ℂ] H) else 0) (x j) = x (i + 1) := fun i hi => by
        rw [sum_eq_single (i + 1)]
        · simp
        · intro j _ hj
          rw [if_neg hj]; rfl
        · intro hn
          exact absurd (mem_range.2 (by rw [mem_range] at hi; omega)) hn
      rw [h0, sum_congr rfl fun i hi => by rw [h1 i hi], norm_zero, sum_range_succ']
      have := sq_nonneg ‖x 0‖
      norm_num
  refine ⟨S, hS, fun x i => (h x i).unique ?_⟩
  by_cases hlt : ((i + 1 : ℕ) : ℕ∞) < L
  · rw [entry_of hlt]
    convert hasSum_single (f := fun j : Idx L =>
      (if (j : ℕ) = i + 1 then (1 : H →L[ℂ] H) else 0) (x j)) ⟨(i : ℕ) + 1, hlt⟩ (fun j hj => ?_)
      using 1
    · rw [if_pos rfl]; rfl
    · rw [if_neg (fun hij => hj (Subtype.ext hij))]; rfl
  · rw [entry_of_not hlt]
    have hz : (fun j : Idx L => (if (j : ℕ) = i + 1 then (1 : H →L[ℂ] H) else 0) (x j)) =
        fun _ => 0 := funext fun j => by
      rw [if_neg (fun hij : (j : ℕ) = i + 1 => hlt (hij ▸ j.2))]; rfl
    rw [hz]
    exact hasSum_zero

variable {C : ℕ → H →L[ℂ] H} {α : ℕ → ℂ}

theorem energy_nonneg (α : ℕ → ℂ) : 0 ≤ energy α := tsum_nonneg fun _ => by positivity

theorem exists_hankel (hC : IsRow C)
    (hα : Summable fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ‖α k‖ ^ 2) :
    ∃ Y : Seq L H →L[ℂ] Seq L H, ∀ (x : Seq L H) (i : Idx L),
      HasSum (fun j : Idx L => α (i + j) • C (i + j) (x j)) (Y x i) := by
  obtain ⟨Y, -, h⟩ := exists_of_kernel_nat (L := L) (H := H) (M := √(energy α))
    (fun i j => α (i + j) • C (i + j)) (Real.sqrt_nonneg _) fun n x => by
      refine (hankel_le hC n α x).trans ?_
      rw [Real.sq_sqrt (energy_nonneg α)]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (hα.sum_le_tsum (range (2 * n))
        fun _ _ => by positivity)) (sum_nonneg fun _ _ => by positivity)
      refine sum_le_sum fun k _ => le_mul_of_one_le_left (by positivity) ?_
      exact one_le_pow₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  exact ⟨Y, h⟩

theorem exists_gamma (hC : IsRow C)
    (hα : Summable fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ‖α k‖ ^ 2) :
    ∃ G : Seq L H →L[ℂ] Seq L H, ‖G‖ ≤ 2 * √(energy α) ∧ ∀ (x : Seq L H) (i : Idx L),
      HasSum (fun j : Idx L => (((j : ℕ) : ℂ) * α (i + j - 1)) • C (i + j - 1) (x j)) (G x i) := by
  refine exists_of_kernel_nat (L := L) (H := H) (M := 2 * √(energy α))
    (fun i j => ((j : ℂ) * α (i + j - 1)) • C (i + j - 1)) (by positivity) fun n x => ?_
  rcases n with _ | n
  · simp
  have h1 : ∀ i, ∑ j ∈ range (n + 1), (((j : ℂ) * α (i + j - 1)) • C (i + j - 1)) (x j) =
      ∑ j ∈ range n, (((j : ℂ) + 1) * α (i + j)) • C (i + j) (x (j + 1)) := fun i => by
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_smul, _root_.zero_apply, add_zero]
    refine sum_congr rfl fun j _ => ?_
    rw [← Nat.add_assoc, Nat.add_sub_cancel, _root_.smul_apply]
    push_cast
    rfl
  simp_rw [h1]
  set y : ℕ → H := fun j => if j < n then x (j + 1) else 0 with hy
  have h2 : ∀ i, ∑ j ∈ range n, (((j : ℂ) + 1) * α (i + j)) • C (i + j) (x (j + 1)) =
      ∑ j ∈ range (n + 1), (((j : ℂ) + 1) * α (i + j)) • C (i + j) (y j) := fun i => by
    rw [sum_range_succ, hy]
    simp only [lt_irrefl, if_false, map_zero, smul_zero, add_zero]
    exact sum_congr rfl fun j hj => by rw [if_pos (mem_range.1 hj)]
  simp_rw [h2]
  refine (gamma_le hC (n + 1) α y).trans ?_
  have h3 : ∑ j ∈ range (n + 1), ‖y j‖ ^ 2 ≤ ∑ j ∈ range (n + 1), ‖x j‖ ^ 2 := by
    rw [sum_range_succ, sum_range_succ']
    have h4 : ∑ j ∈ range n, ‖y j‖ ^ 2 = ∑ j ∈ range n, ‖x (j + 1)‖ ^ 2 :=
      sum_congr rfl fun j hj => by rw [hy]; simp only [if_pos (mem_range.1 hj)]
    rw [h4]
    have : ‖y n‖ ^ 2 = 0 := by simp [hy]
    rw [this]
    have := sq_nonneg ‖x 0‖
    linarith
  rw [mul_pow, Real.sq_sqrt (energy_nonneg α)]
  have h5 : ∑ k ∈ range (2 * (n + 1)), ((k : ℝ) + 1) ^ 2 * ‖α k‖ ^ 2 ≤ energy α :=
    hα.sum_le_tsum _ fun _ _ => by positivity
  have h6 : 0 ≤ ∑ j ∈ range (n + 1), ‖y j‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have h7 := energy_nonneg α
  nlinarith

omit [CompleteSpace H] in
/-- `S^* G + Y = G S`. -/
theorem intertwine {S S' Y G : Seq L H →L[ℂ] Seq L H} (hL : Fits L α) (hS : IsFwd S)
    (hS' : IsBwd S')
    (hY : ∀ (x : Seq L H) (i : Idx L),
      HasSum (fun j : Idx L => α (i + j) • C (i + j) (x j)) (Y x i))
    (hG : ∀ (x : Seq L H) (i : Idx L), HasSum (fun j : Idx L =>
      (((j : ℕ) : ℂ) * α (i + j - 1)) • C (i + j - 1) (x j)) (G x i)) (w : Seq L H) :
    S' (G w) + Y w = G (S w) := by
  refine lp.ext (funext fun i => ?_)
  rw [lp.coeFn_add, Pi.add_apply, hS']
  set f : Idx L → H := fun j => (((j : ℕ) : ℂ) + 1) • α (i + j) • C (i + j) (w j) with hf
  -- the left side
  have h1 : HasSum f (entry (G w) (i + 1) + Y w i) := by
    by_cases hi : ((i + 1 : ℕ) : ℕ∞) < L
    · rw [entry_of hi]
      convert (hG w ⟨i + 1, hi⟩).add (hY w i) using 2 with j
      have : (i : ℕ) + 1 + j - 1 = i + j := by omega
      simp only [this, hf]
      rw [add_smul, one_smul, mul_smul]
    · rw [entry_of_not hi, zero_add]
      have h0 : ∀ j : Idx L, α (i + j) = 0 := fun j => hL _ fun h => hi
        (lt_of_le_of_lt (by exact_mod_cast (by omega : (i : ℕ) + 1 ≤ i + j + 1)) h)
      convert hY w i using 2 with j
      simp [hf, h0]
  -- the right side
  have h2 : HasSum f (G (S w) i) := by
    let U : Type := {j : Idx L // ((j + 1 : ℕ) : ℕ∞) < L}
    let g₁ : U → Idx L := fun j => ⟨j.1 + 1, j.2⟩
    let g₂ : U → Idx L := fun j => j.1
    have hg₁ : Function.Injective g₁ := fun a b hab => by
      have : (a.1 : ℕ) + 1 = b.1 + 1 := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext (by omega))
    have hg₂ : Function.Injective g₂ := Subtype.val_injective
    have h3 := hG (S w) i
    rw [← hg₁.hasSum_iff] at h3
    · rw [← hg₂.hasSum_iff]
      · have heq : f ∘ g₂ = (fun j : Idx L =>
            (((j : ℕ) : ℂ) * α (i + j - 1)) • C (i + j - 1) ((S w) j)) ∘ g₁ := funext fun j => by
          have e0 : (S w) (g₁ j) = w j.1 := by
            rw [hS w (g₁ j), if_neg (Nat.succ_ne_zero _)]
            exact entry_coe (fun k : Idx L => w k) j.1
          have e1 : (i : ℕ) + (j.1 + 1) - 1 = i + j.1 := by omega
          change (((j.1 : ℕ) : ℂ) + 1) • α (i + j.1) • C (i + j.1) (w j.1) =
            ((((j.1 : ℕ) + 1 : ℕ) : ℂ) * α (i + (j.1 + 1) - 1)) •
              C (i + (j.1 + 1) - 1) ((S w) (g₁ j))
          rw [e0, e1, mul_smul]
          push_cast
          rfl
        rw [heq]
        exact h3
      · intro j hj
        have : α (i + j) = 0 := hL _ fun h => hj ⟨⟨j, lt_of_le_of_lt
          (by exact_mod_cast (by omega : (j : ℕ) + 1 ≤ i + j + 1)) h⟩, rfl⟩
        simp [hf, this]
    · intro j hj
      rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
      · simp [h0]
      · exact absurd ⟨⟨⟨j - 1, lt_of_le_of_lt (by exact_mod_cast Nat.sub_le _ _) j.2⟩, by
          have : (j : ℕ) - 1 + 1 = j := by omega
          rw [this]; exact j.2⟩, Subtype.ext (by simp only [g₁]; omega)⟩ hj
  exact h1.unique h2

/-! ## Block operators -/

/-- The operator `[[a, b], [0, d]]`. -/
noncomputable def block2 (a b d : Seq L H →L[ℂ] Seq L H) : Pair L H →L[ℂ] Pair L H :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ (Seq L H) (Seq L H)).symm : _ →L[ℂ] _) ∘L
    ((a ∘L ContinuousLinearMap.fst ℂ _ _ + b ∘L ContinuousLinearMap.snd ℂ _ _).prod
      (d ∘L ContinuousLinearMap.snd ℂ _ _)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ (Seq L H) (Seq L H) : _ →L[ℂ] _)

omit [CompleteSpace H] in
theorem block2_fst (a b d : Seq L H →L[ℂ] Seq L H) (u : Pair L H) :
    (block2 a b d u).fst = a u.fst + b u.snd := rfl

omit [CompleteSpace H] in
theorem block2_snd (a b d : Seq L H →L[ℂ] Seq L H) (u : Pair L H) :
    (block2 a b d u).snd = d u.snd := rfl

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem pair_ext {u v : Pair L H} (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v :=
  (WithLp.ofLp_injective 2) (Prod.ext h1 h2)

omit [CompleteSpace H] in
theorem block2_le {a b d : Seq L H →L[ℂ] Seq L H} {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ v w : Seq L H, ‖a v + b w‖ ^ 2 + ‖d w‖ ^ 2 ≤ m * (‖v‖ ^ 2 + ‖w‖ ^ 2)) :
    ‖block2 a b d‖ ≤ √m := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hm, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
    block2_fst, block2_snd]
  exact h _ _

omit [CompleteSpace H] in
theorem isFoguelHankel_iff {S S' Y : Seq L H →L[ℂ] Seq L H} (hS : IsFwd S) (hS' : IsBwd S')
    (hY : ∀ (x : Seq L H) (i : Idx L),
      HasSum (fun j : Idx L => α (i + j) • C (i + j) (x j)) (Y x i))
    (R : Pair L H →L[ℂ] Pair L H) : IsFoguelHankel C α R ↔ R = block2 S' Y S := by
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun u => pair_ext ?_ ?_
    · refine lp.ext (funext fun i => ?_)
      rw [block2_fst, lp.coeFn_add, Pi.add_apply, hS', ← (h.fst u i).unique (hY u.snd i)]
      abel
    · refine lp.ext (funext fun i => ?_)
      rw [block2_snd, h.snd, hS]
  · rintro rfl
    refine ⟨fun u i => ?_, fun u i => ?_⟩
    · rw [block2_fst, lp.coeFn_add, Pi.add_apply, hS', add_sub_cancel_left]
      exact hY u.snd i
    · rw [block2_snd, hS]

/-! ## The similarity -/

omit [CompleteSpace H] in
/-- The norm of `[[1, t G], [0, t]]`, `t = (1 + z²)^{-1/2}`. -/
theorem norm_V_le {G : Seq L H →L[ℂ] Seq L H} {z q : ℝ} (hz : 0 ≤ z) (hq : 0 < q)
    (hqz : q ^ 2 = 1 + z ^ 2) (hG : ‖G‖ ≤ z) :
    ‖block2 1 ((q⁻¹ : ℂ) • G) ((q⁻¹ : ℂ) • 1)‖ ≤ √(1 + z / q) := by
  refine block2_le (by positivity) fun v w => ?_
  have hc : ‖((q : ℂ))⁻¹‖ = q⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hq.le]
  have h1 : ‖(1 : Seq L H →L[ℂ] Seq L H) v + ((q⁻¹ : ℂ) • G) w‖ ≤ ‖v‖ + z / q * ‖w‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [_root_.smul_apply, norm_smul, hc]
    have := G.le_of_opNorm_le hG w
    calc q⁻¹ * ‖G w‖ ≤ q⁻¹ * (z * ‖w‖) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = z / q * ‖w‖ := by ring
  have h2 : ‖((q⁻¹ : ℂ) • (1 : Seq L H →L[ℂ] Seq L H)) w‖ = q⁻¹ * ‖w‖ := by
    rw [_root_.smul_apply, norm_smul, hc]; rfl
  rw [h2]
  have h3 : (q⁻¹) ^ 2 + (z / q) ^ 2 = 1 := by
    field_simp
    linarith
  have h4 : 0 ≤ z / q := by positivity
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [mul_nonneg h4 (sq_nonneg (‖v‖ - ‖w‖))]

omit [CompleteSpace H] in
/-- The norm of `[[1, -G], [0, 1/t]]`. -/
theorem norm_W_le {G : Seq L H →L[ℂ] Seq L H} {z q : ℝ} (hz : 0 ≤ z) (hq : 0 < q)
    (hqz : q ^ 2 = 1 + z ^ 2) (hG : ‖G‖ ≤ z) :
    ‖block2 1 (-G) ((q : ℂ) • 1)‖ ≤ √(q ^ 2 + z * q) := by
  refine block2_le (by positivity) fun v w => ?_
  have h1 : ‖(1 : Seq L H →L[ℂ] Seq L H) v + (-G) w‖ ≤ ‖v‖ + z * ‖w‖ := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [_root_.neg_apply, norm_neg]
    exact G.le_of_opNorm_le hG w
  have h2 : ‖((q : ℂ) • (1 : Seq L H →L[ℂ] Seq L H)) w‖ = q * ‖w‖ := by
    rw [_root_.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hq.le]; rfl
  rw [h2]
  have hzq : z ≤ q := by nlinarith
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  -- `2ab ≤ (q+z) a² + (q-z) b²`, since `(q+z)(q-z) = 1`
  have h6 : 2 * (‖v‖ * ‖w‖) ≤ (q + z) * ‖v‖ ^ 2 + (q - z) * ‖w‖ ^ 2 := by
    have h7 : 0 ≤ q + z := by positivity
    have h8 : 0 ≤ q - z := by linarith
    have h9 := sq_nonneg (√(q + z) * ‖v‖ - √(q - z) * ‖w‖)
    have h10 : √(q + z) * √(q - z) = 1 := by
      rw [← Real.sqrt_mul h7, show (q + z) * (q - z) = 1 by linarith [hqz], Real.sqrt_one]
    have h11 : (√(q + z) * ‖v‖ - √(q - z) * ‖w‖) ^ 2 = (√(q + z)) ^ 2 * ‖v‖ ^ 2 +
        (√(q - z)) ^ 2 * ‖w‖ ^ 2 - 2 * (√(q + z) * √(q - z)) * (‖v‖ * ‖w‖) := by ring
    rw [h11, h10, Real.sq_sqrt h7, Real.sq_sqrt h8] at h9
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h6 hz]

omit [CompleteSpace H] in
theorem similar_of_gamma {S S' Y G : Seq L H →L[ℂ] Seq L H} {z : ℝ} (hz : 0 ≤ z) (hG : ‖G‖ ≤ z)
    (hS : ‖S‖ ≤ 1) (hS' : ‖S'‖ ≤ 1) (h : ∀ w, S' (G w) + Y w = G (S w)) :
    IsSimilar (block2 S' Y S) (z + √(1 + z ^ 2)) := by
  set q := √(1 + z ^ 2) with hqdef
  have hq : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hqz : q ^ 2 = 1 + z ^ 2 := Real.sq_sqrt (by positivity)
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  set V := block2 1 ((q⁻¹ : ℂ) • G) ((q⁻¹ : ℂ) • 1) with hV
  set W := block2 1 (-G) ((q : ℂ) • 1) with hW
  have hWV : Function.LeftInverse W V := fun u => by
    refine pair_ext ?_ ?_
    · simp only [hV, hW, block2_fst, block2_snd, _root_.smul_apply, _root_.neg_apply,
        one_apply_eq_self, map_smul]
      rw [smul_neg, add_assoc, add_neg_cancel, add_zero]
    · simp only [hV, hW, block2_snd, _root_.smul_apply, one_apply_eq_self]
      rw [smul_smul, mul_inv_cancel₀ hqc, one_smul]
  have hVW : Function.RightInverse W V := fun u => by
    refine pair_ext ?_ ?_
    · simp only [hV, hW, block2_fst, block2_snd, _root_.smul_apply, _root_.neg_apply,
        one_apply_eq_self, map_smul]
      rw [smul_smul, mul_inv_cancel₀ hqc, one_smul, add_assoc, neg_add_cancel, add_zero]
    · simp only [hV, hW, block2_snd, _root_.smul_apply, one_apply_eq_self]
      rw [smul_smul, inv_mul_cancel₀ hqc, one_smul]
  refine ⟨ContinuousLinearEquiv.equivOfInverse V W hWV hVW, ?_, ?_⟩
  · change ‖V‖ * ‖W‖ ≤ z + q
    refine (mul_le_mul (norm_V_le hz hq hqz hG) (norm_W_le hz hq hqz hG) (norm_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq ?_
    rw [← Real.sqrt_mul (by positivity), show (1 + z / q) * (q ^ 2 + z * q) = (z + q) ^ 2 by
      field_simp; ring, Real.sqrt_sq (by positivity)]
  · change ‖W ∘L block2 S' Y S ∘L V‖ ≤ 1
    have hdiag : W ∘L block2 S' Y S ∘L V = block2 S' 0 S := by
      refine ContinuousLinearMap.ext fun u => ?_
      have h1 : block2 S' Y S (V u) = V (block2 S' 0 S u) := by
        refine pair_ext ?_ ?_
        · simp only [hV, block2_fst, block2_snd, _root_.smul_apply,
            one_apply_eq_self, map_smul, map_add, _root_.zero_apply, add_zero]
          rw [← h u.snd, smul_add]
          abel
        · simp only [hV, block2_snd, _root_.smul_apply, one_apply_eq_self, map_smul]
      change W (block2 S' Y S (V u)) = _
      rw [h1, hWV]
    rw [hdiag, ← Real.sqrt_one]
    refine block2_le zero_le_one fun v w => ?_
    have h2 := S'.le_of_opNorm_le hS' v
    have h3 := S.le_of_opNorm_le hS w
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    simp only [_root_.zero_apply, add_zero]
    linarith

theorem upper (hC : IsRow C) (hL : Fits L α)
    (hα : Summable fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ‖α k‖ ^ 2) :
    (∃! R : Pair L H →L[ℂ] Pair L H, IsFoguelHankel C α R) ∧
      ∀ R : Pair L H →L[ℂ] Pair L H, IsFoguelHankel C α R →
        IsSimilar R (2 * √(energy α) + √(1 + 4 * energy α)) := by
  obtain ⟨S, hS, hS1⟩ := exists_fwd (L := L) (H := H)
  obtain ⟨S', hS', hS1'⟩ := exists_bwd (L := L) (H := H)
  obtain ⟨Y, hY⟩ := exists_hankel (L := L) hC hα
  obtain ⟨G, hG, hG1⟩ := exists_gamma (L := L) hC hα
  have hiff := isFoguelHankel_iff (C := C) (α := α) hS1 hS1' hY
  refine ⟨⟨block2 S' Y S, (hiff _).2 rfl, fun R hR => (hiff R).1 hR⟩, fun R hR => ?_⟩
  rw [(hiff R).1 hR]
  have := similar_of_gamma (by positivity) hG hS hS' (intertwine hL hS1 hS1' hY hG1)
  rwa [mul_pow, Real.sq_sqrt (energy_nonneg α), show (2 : ℝ) ^ 2 = 4 by norm_num] at this

end FoguelHankel
