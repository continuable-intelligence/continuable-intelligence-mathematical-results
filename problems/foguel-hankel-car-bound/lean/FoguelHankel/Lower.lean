import FoguelHankel.Upper
import FoguelHankel.Dilation
import FoguelHankel.CAR

set_option autoImplicit false

/-!
# The lower bound

The matrix polynomial with the coefficients `(k+1) conj α_k` times the conjugate CAR matrix, at the
power `k + 1`.
-/

namespace FoguelHankel

open Finset ComplexConjugate Matrix

section Powers

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {L : ℕ∞}

/-- The vector `(v, w)`. -/
def pair (v w : Seq L H) : Pair L H := WithLp.toLp 2 (v, w)

theorem snd_pow (S S' Y : Seq L H →L[ℂ] Seq L H) (k : ℕ) (u : Pair L H) :
    ((block2 S' Y S ^ k) u).snd = (S ^ k) u.snd := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change ((block2 S' Y S ^ k) (block2 S' Y S u)).snd = (S ^ k) (S u.snd)
    rw [ih, block2_snd]

theorem fst_pow {S S' Y G : Seq L H →L[ℂ] Seq L H} (h : ∀ w, S' (G w) + Y w = G (S w)) (k : ℕ)
    (w : Seq L H) (hw : G w = 0) : ((block2 S' Y S ^ k) (pair 0 w)).fst = G ((S ^ k) w) := by
  induction k with
  | zero => exact hw.symm
  | succ k ih =>
    rw [pow_succ']
    change (block2 S' Y S ((block2 S' Y S ^ k) (pair 0 w))).fst = _
    rw [block2_fst, ih, snd_pow, pow_succ']
    change S' (G ((S ^ k) w)) + Y ((S ^ k) w) = G (S ((S ^ k) w))
    exact h _

variable [DecidableEq (Idx L)]

theorem fwd_pow_single {S : Seq L H →L[ℂ] Seq L H} (hS : IsFwd S) (h0 : ((0 : ℕ) : ℕ∞) < L) (k : ℕ)
    (hk : (k : ℕ∞) < L) (v : H) :
    (S ^ k) (lp.single 2 (⟨0, h0⟩ : Idx L) v) = lp.single 2 (⟨k, hk⟩ : Idx L) v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : (k : ℕ∞) < L := lt_of_le_of_lt (by exact_mod_cast Nat.le_succ k) hk
    rw [pow_succ']
    change S ((S ^ k) (lp.single 2 (⟨0, h0⟩ : Idx L) v)) = _
    rw [ih hk']
    refine lp.ext (funext fun i => ?_)
    rw [hS]
    by_cases hi : (i : ℕ) = k + 1
    · have hi' : i = ⟨k + 1, hk⟩ := Subtype.ext hi
      subst hi'
      rw [if_neg (Nat.succ_ne_zero k), lp.single_apply_self, entry_of (by simpa using hk')]
      have : (⟨k + 1 - 1, by simpa using hk'⟩ : Idx L) = ⟨k, hk'⟩ := Subtype.ext (by simp)
      rw [this]
      exact lp.single_apply_self _ _ _
    · have hi' : i ≠ ⟨k + 1, hk⟩ := fun h => hi (congrArg Subtype.val h)
      rw [lp.single_apply_ne _ _ _ hi']
      split_ifs with h
      · rfl
      · have hlt : ((i - 1 : ℕ) : ℕ∞) < L :=
          lt_of_le_of_lt (by exact_mod_cast Nat.sub_le _ _) i.2
        rw [entry_of hlt]
        exact lp.single_apply_ne _ _ _ fun h' => hi (by
          have : (i : ℕ) - 1 = k := congrArg Subtype.val h'
          omega)

variable {C : ℕ → H →L[ℂ] H} {α : ℕ → ℂ}

theorem gamma_single {G : Seq L H →L[ℂ] Seq L H}
    (hG : ∀ (x : Seq L H) (i : Idx L), HasSum (fun j : Idx L =>
      (((j : ℕ) : ℂ) * α (i + j - 1)) • C (i + j - 1) (x j)) (G x i)) (k : ℕ)
    (hk : (k : ℕ∞) < L) (v : H) (i : Idx L) :
    G (lp.single 2 (⟨k, hk⟩ : Idx L) v) i = ((k : ℂ) * α (i + k - 1)) • C (i + k - 1) v := by
  refine (hG _ i).unique ?_
  convert hasSum_single (⟨k, hk⟩ : Idx L) fun j hj => ?_ using 1
  · rw [lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ hj, map_zero, smul_zero]

variable [CompleteSpace H]

/-- The matrix entries of the powers of `R`. -/
theorem inner_pow (hC : IsRow C) (hL : Fits L α)
    (hα : Summable fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ‖α k‖ ^ 2) {R : Pair L H →L[ℂ] Pair L H}
    (hR : IsFoguelHankel C α R) (h0 : ((0 : ℕ) : ℕ∞) < L) (k : ℕ)
    (hk : ((k + 1 : ℕ) : ℕ∞) < L) (v w : H) :
    inner ℂ (pair (lp.single 2 (⟨0, h0⟩ : Idx L) w) 0)
      ((R ^ (k + 1)) (pair 0 (lp.single 2 (⟨0, h0⟩ : Idx L) v))) =
      (((k : ℂ) + 1) * α k) * inner ℂ w (C k v) := by
  obtain ⟨S, -, hS1⟩ := exists_fwd (L := L) (H := H)
  obtain ⟨S', -, hS1'⟩ := exists_bwd (L := L) (H := H)
  obtain ⟨Y, hY⟩ := exists_hankel (L := L) hC hα
  obtain ⟨G, -, hG⟩ := exists_gamma (L := L) hC hα
  rw [(isFoguelHankel_iff hS1 hS1' hY R).1 hR]
  have hG0 : G (lp.single 2 (⟨0, h0⟩ : Idx L) v) = 0 := lp.ext (funext fun i => by
    rw [gamma_single hG 0 h0 v i, Nat.cast_zero, zero_mul, zero_smul]; rfl)
  rw [WithLp.prod_inner_apply]
  have h1 : inner ℂ (pair (lp.single 2 (⟨0, h0⟩ : Idx L) w) 0).snd
      ((block2 S' Y S ^ (k + 1)) (pair 0 (lp.single 2 (⟨0, h0⟩ : Idx L) v))).snd = (0 : ℂ) :=
    inner_zero_left _
  have h2 : ((block2 S' Y S ^ (k + 1)) (pair 0 (lp.single 2 (⟨0, h0⟩ : Idx L) v))).fst =
      G (lp.single 2 (⟨k + 1, hk⟩ : Idx L) v) := by
    rw [fst_pow (intertwine hL hS1 hS1' hY hG) (k + 1) _ hG0, fwd_pow_single hS1 h0 (k + 1) hk]
  have h3 : inner ℂ (pair (lp.single 2 (⟨0, h0⟩ : Idx L) w) (0 : Seq L H)).fst
      (G (lp.single 2 (⟨k + 1, hk⟩ : Idx L) v)) = (((k : ℂ) + 1) * α k) * inner ℂ w (C k v) := by
    change inner ℂ (lp.single 2 (⟨0, h0⟩ : Idx L) w : Seq L H)
      (G (lp.single 2 (⟨k + 1, hk⟩ : Idx L) v)) = _
    rw [lp.inner_single_left, gamma_single hG (k + 1) hk v ⟨0, h0⟩, inner_smul_right]
    have : (0 : ℕ) + (k + 1) - 1 = k := by omega
    simp only [this]
    push_cast
    rfl
  calc _ = inner ℂ (pair (lp.single 2 (⟨0, h0⟩ : Idx L) w) (0 : Seq L H)).fst
        ((block2 S' Y S ^ (k + 1)) (pair 0 (lp.single 2 (⟨0, h0⟩ : Idx L) v))).fst +
      inner ℂ (pair (lp.single 2 (⟨0, h0⟩ : Idx L) w) (0 : Seq L H)).snd
        ((block2 S' Y S ^ (k + 1)) (pair 0 (lp.single 2 (⟨0, h0⟩ : Idx L) v))).snd := rfl
    _ = _ := by rw [h1, h2, h3, add_zero]

end Powers

variable {D : Type} [Fintype D] [DecidableEq D] {L : ℕ∞} {n : ℕ} {K : Finset ℕ}
  {c : ℕ → Matrix D D ℂ} {α : ℕ → ℂ}

theorem summable_of_support (hα : ∀ k, n ≤ k → α k = 0) :
    Summable fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ‖α k‖ ^ 2 :=
  summable_of_ne_finset_zero (s := range n) fun k hk => by
    rw [hα k (by simpa using hk)]
    simp

theorem energy_eq_sum (hα : ∀ k, n ≤ k → α k = 0) :
    energy α = ∑ k ∈ range n, ((k : ℝ) + 1) ^ 2 * ‖α k‖ ^ 2 :=
  tsum_eq_sum fun k hk => by
    rw [hα k (by simpa using hk)]
    simp

theorem ops_single (c : ℕ → Matrix D D ℂ) (k : ℕ) (r s : D) :
    inner ℂ (EuclideanSpace.single r (1 : ℂ)) (ops c k (EuclideanSpace.single s 1)) = c k r s := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, ops, toCLM_apply]
  simp

theorem IsSimilar.nonneg {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →L[ℂ] E}
    {κ : ℝ} (h : IsSimilar T κ) : 0 ≤ κ := by
  obtain ⟨V, hV, -⟩ := h
  exact le_trans (by positivity) hV

theorem IsSimilar.mono {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →L[ℂ] E}
    {κ κ' : ℝ} (h : IsSimilar T κ) (hκ : κ ≤ κ') : IsSimilar T κ' := by
  obtain ⟨V, hV, hT⟩ := h
  exact ⟨V, hV.trans hκ, hT⟩

theorem vanish_of_notMem (hα : ∀ k, k ∉ K → α k = 0) : ∀ k, K.sup id + 1 ≤ k → α k = 0 :=
  fun k hk => hα k fun hkK => by
    have : k ≤ K.sup id := le_sup (f := id) hkK
    omega

theorem lower [Nonempty D] (hc : IsCAR K c) (hL : Fits L α) (hαK : ∀ k, k ∉ K → α k = 0)
    {R : Pair L (EuclideanSpace ℂ D) →L[ℂ] Pair L (EuclideanSpace ℂ D)}
    (hR : IsFoguelHankel (ops c) α R) {κ : ℝ} (hκ : IsSimilar R κ) : √(energy α) / 2 ≤ κ := by
  classical
  set n := K.sup id + 1 with hn
  have hα : ∀ k, n ≤ k → α k = 0 := vanish_of_notMem hαK
  have hsum := summable_of_support hα
  have hE := energy_eq_sum hα
  rcases (energy_nonneg α).eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero, zero_div]
    exact hκ.nonneg
  -- a nonzero coefficient, hence `0 < L`
  obtain ⟨k₀, hk₀⟩ : ∃ k, α k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [hE, sum_eq_zero fun k _ => by rw [hcon k]; simp] at hpos
    exact lt_irrefl _ hpos
  have hL0 : ((0 : ℕ) : ℕ∞) < L :=
    lt_of_le_of_lt (by exact_mod_cast Nat.zero_le _) (not_not.1 (mt (hL k₀) hk₀))
  set e : D → Seq L (EuclideanSpace ℂ D) := fun s =>
    lp.single 2 (⟨0, hL0⟩ : Idx L) (EuclideanSpace.single s (1 : ℂ)) with he
  have hen : ∀ s, ‖e s‖ = 1 := fun s => by
    rw [he]
    simp only [lp.norm_single (by norm_num : (0 : ENNReal) < 2), PiLp.norm_single,
      norm_one]
  set b : ℕ → ℂ := fun k => ((k : ℂ) + 1) * conj (α k) with hb
  set c' : ℕ → Matrix D D ℂ := fun k => (c k).map (starRingEnd ℂ) with hc'
  set a : ℕ → Matrix D D ℂ := fun k => if k = 0 then 0 else b (k - 1) • c' (k - 1) with ha
  have ha1 : ∀ k, a (k + 1) = b k • c' k := fun k => by
    simp only [ha, if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
  have ha0 : a 0 = 0 := if_pos rfl
  have hbn : ∀ k, ‖b k‖ ^ 2 = ((k : ℝ) + 1) ^ 2 * ‖α k‖ ^ 2 := fun k => by
    have : (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hb]
    simp only [this, norm_mul, Complex.norm_natCast, RCLike.norm_conj, mul_pow]
    push_cast
    ring
  have hM : ∀ z : ℂ, ‖z‖ = 1 →
      ‖toEuclideanCLM (𝕜 := ℂ) (∑ k ∈ range (n + 1), z ^ k • a k)‖ ≤ √(energy α) := fun z hz => by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : toEuclideanCLM (𝕜 := ℂ) (∑ k ∈ range (n + 1), z ^ k • a k) =
        ∑ k ∈ range n, (z ^ (k + 1) * b k) • ops c' k := by
      rw [sum_range_succ', ha0, smul_zero, add_zero, map_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [ha1, smul_smul, map_smul]
      rfl
    rw [h1]
    refine (hc.conj.isRow (range n) fun k => z ^ (k + 1) * b k).trans_eq ?_
    rw [hE]
    refine sum_congr rfl fun k _ => ?_
    rw [norm_mul, norm_pow, hz, one_pow, one_mul, hbn]
  have main := matrix_polynomial_le hκ (n + 1) a hM (fun s => pair 0 (e s)) fun r => pair (e r) 0
  have hval : ∑ k ∈ range (n + 1), ∑ r, ∑ s, a k r s *
      inner ℂ (pair (e r) 0) ((R ^ k) (pair 0 (e s))) =
      (((energy α * (Fintype.card D / 2) : ℝ)) : ℂ) := by
    rw [sum_range_succ', ha0]
    simp only [Matrix.zero_apply, zero_mul, sum_const_zero, add_zero]
    rw [hE, sum_mul, Complex.ofReal_sum]
    refine sum_congr rfl fun k hk => ?_
    by_cases hkL : ((k + 1 : ℕ) : ℕ∞) < L ∧ k ∈ K
    · have h1 : ∀ r s, a (k + 1) r s * inner ℂ (pair (e r) 0) ((R ^ (k + 1)) (pair 0 (e s))) =
          (b k * (((k : ℂ) + 1) * α k)) * (conj (c k r s) * c k r s) := fun r s => by
        have h4 : c' k r s = conj (c k r s) := rfl
        rw [inner_pow hc.isRow hL hsum hR hL0 k hkL.1, ops_single, ha1, Matrix.smul_apply,
          smul_eq_mul, h4]
        ring
      simp_rw [h1, ← mul_sum]
      rw [hc.sum_sq hkL.2]
      have h2 : b k * (((k : ℂ) + 1) * α k) = ((((k : ℝ) + 1) ^ 2 * ‖α k‖ ^ 2 : ℝ) : ℂ) := by
        have h3 : conj (α k) * α k = ((‖α k‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast at h3 ⊢
        rw [hb]
        linear_combination ((k : ℂ) + 1) ^ 2 * h3
      rw [h2]
      push_cast
      ring
    · have h1 : α k = 0 := by
        by_cases hK : k ∈ K
        · exact hL k fun h => hkL ⟨h, hK⟩
        · exact hαK k hK
      have h2 : a (k + 1) = 0 := by rw [ha1, hb]; simp [h1]
      rw [h2, h1]
      simp
  have hnx : ∑ s, ‖pair (0 : Seq L (EuclideanSpace ℂ D)) (e s)‖ ^ 2 = Fintype.card D := by
    have : ∀ s, ‖pair (0 : Seq L (EuclideanSpace ℂ D)) (e s)‖ ^ 2 = 1 := fun s => by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(0 : Seq L (EuclideanSpace ℂ D))‖ ^ 2 + ‖e s‖ ^ 2 = 1
      rw [hen, norm_zero]; norm_num
    simp [this]
  have hny : ∑ s, ‖pair (e s) (0 : Seq L (EuclideanSpace ℂ D))‖ ^ 2 = Fintype.card D := by
    have : ∀ s, ‖pair (e s) (0 : Seq L (EuclideanSpace ℂ D))‖ ^ 2 = 1 := fun s => by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖e s‖ ^ 2 + ‖(0 : Seq L (EuclideanSpace ℂ D))‖ ^ 2 = 1
      rw [hen, norm_zero]; norm_num
    simp [this]
  have hd : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  rw [hval, hnx, hny, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.mul_self_sqrt hd.le] at main
  have h1 : √(energy α) * (√(energy α) * Fintype.card D) * (1 / 2) ≤
      κ * (√(energy α) * Fintype.card D) := by
    have := Real.mul_self_sqrt (energy_nonneg α)
    nlinarith
  have h2 : 0 < √(energy α) * Fintype.card D := mul_pos (Real.sqrt_pos.2 hpos) hd
  nlinarith

end FoguelHankel
