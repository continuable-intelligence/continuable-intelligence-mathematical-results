import ExactUnbalanceSeven.Solv

/-! # From solvable kernels to algorithms -/

set_option autoImplicit false

namespace ExactUnbalanceSeven

open Matrix

/-- The signs of an input. -/
def bitSign {n : ℕ} (x : Input n) (i : Fin n) : ℝ := if x i then -1 else 1

theorem phase_eq {n : ℕ} (x : Input n) (i : Option (Fin n)) :
    phase x i = ((sgn bitSign x i : ℝ) : ℂ) := by
  cases i with
  | none => simp [phase, sgn]
  | some i =>
    simp only [phase, sgn, bitSign]
    split <;> simp

/-- Families of real vectors with equal Gram matrices are exchanged by a unitary matrix. -/
theorem exists_unitary {N X : Type} [Fintype N] [DecidableEq N] (v w : X → N → ℝ)
    (h : ∀ x y, ∑ p, v x p * v y p = ∑ p, w x p * w y p) :
    ∃ U ∈ unitaryGroup N ℂ, ∀ x, U *ᵥ (fun p => ((v x p : ℝ) : ℂ)) =
      fun p => ((w x p : ℝ) : ℂ) := by
  classical
  let v' : X → EuclideanSpace ℝ N := fun x => WithLp.toLp 2 (v x)
  let w' : X → EuclideanSpace ℝ N := fun x => WithLp.toLp 2 (w x)
  have hinner : ∀ x y, inner ℝ (v' x) (v' y) = inner ℝ (w' x) (w' y) := by
    intro x y
    have h1 : ∀ u : X → N → ℝ, inner ℝ (WithLp.toLp 2 (u x) : EuclideanSpace ℝ N)
        (WithLp.toLp 2 (u y)) = ∑ p, u x p * u y p := by
      intro u
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [mul_comm]
    rw [h1 v, h1 w, h]
  let L : (X →₀ ℝ) →ₗ[ℝ] EuclideanSpace ℝ N := Finsupp.linearCombination ℝ v'
  let L' : (X →₀ ℝ) →ₗ[ℝ] EuclideanSpace ℝ N := Finsupp.linearCombination ℝ w'
  have hnorm : ∀ c, ‖L c‖ = ‖L' c‖ := by
    intro c
    have h2 : ∀ u : X → EuclideanSpace ℝ N, inner ℝ (Finsupp.linearCombination ℝ u c)
        (Finsupp.linearCombination ℝ u c) =
        ∑ a ∈ c.support, ∑ b ∈ c.support, c a * (c b * inner ℝ (u a) (u b)) := by
      intro u
      rw [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right]
    have h3 : inner ℝ (L c) (L c) = inner ℝ (L' c) (L' c) := by
      change inner ℝ (Finsupp.linearCombination ℝ v' c) (Finsupp.linearCombination ℝ v' c) =
        inner ℝ (Finsupp.linearCombination ℝ w' c) (Finsupp.linearCombination ℝ w' c)
      rw [h2 v', h2 w']
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hinner]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h3
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3
  obtain ⟨g, hg⟩ := L.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 L.surjective_rangeRestrict)
  have hg' : ∀ z : LinearMap.range L, L (g z) = z := by
    intro z
    have := LinearMap.congr_fun hg z
    exact congrArg Subtype.val this
  let φ : LinearMap.range L →ₗᵢ[ℝ] EuclideanSpace ℝ N :=
    { toLinearMap := L'.comp g
      norm_map' := fun z => by
        change ‖L' (g z)‖ = ‖z‖
        rw [← hnorm, hg']
        rfl }
  let V : EuclideanSpace ℝ N →ₗᵢ[ℝ] EuclideanSpace ℝ N := φ.extend
  have hV : ∀ x, V (v' x) = w' x := by
    intro x
    have hx : v' x = L (Finsupp.single x 1) := by
      simp [L]
    let z : LinearMap.range L := ⟨L (Finsupp.single x 1), ⟨_, rfl⟩⟩
    have h4 : V z = φ z := φ.extend_apply z
    have h5 : φ z = L' (Finsupp.single x 1) := by
      change L' (g z) = _
      have h6 : L (g z - Finsupp.single x 1) = 0 := by
        rw [map_sub, hg', sub_self]
      have h7 : ‖L' (g z - Finsupp.single x 1)‖ = 0 := by
        rw [← hnorm, h6, norm_zero]
      rw [norm_eq_zero, map_sub, sub_eq_zero] at h7
      exact h7
    rw [hx]
    change V (z : EuclideanSpace ℝ N) = _
    rw [h4, h5]
    simp [L']
  let M : Matrix N N ℝ := Matrix.of fun i j => V (EuclideanSpace.single j 1) i
  have hM : ∀ u : N → ℝ, ∀ i, V (WithLp.toLp 2 u) i = (M *ᵥ u) i := by
    intro u i
    have h8 : (WithLp.toLp 2 u : EuclideanSpace ℝ N) =
        ∑ j, u j • EuclideanSpace.single j (1 : ℝ) := by
      ext k
      simp [Pi.single_apply, Finset.sum_apply]
    rw [h8, map_sum]
    simp only [map_smul]
    rw [Matrix.mulVec, dotProduct]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, M, Matrix.of_apply,
      WithLp.ofLp_smul, Pi.smul_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hMM : Mᵀ * M = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have h9 : inner ℝ (V (EuclideanSpace.single i 1)) (V (EuclideanSpace.single j 1)) =
        inner ℝ (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ N)
          (EuclideanSpace.single j (1 : ℝ)) :=
      V.inner_map_map _ _
    rw [PiLp.inner_apply, EuclideanSpace.inner_single_left] at h9
    simp only [Matrix.transpose_apply, M, Matrix.of_apply]
    have h10 : ∑ k, V (EuclideanSpace.single i 1) k * V (EuclideanSpace.single j 1) k =
        ∑ k, inner ℝ (V (EuclideanSpace.single i 1) k) (V (EuclideanSpace.single j 1) k) :=
      Finset.sum_congr rfl fun k _ => by
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [h10, h9]
    simp [Matrix.one_apply]
  refine ⟨M.map (algebraMap ℝ ℂ), ?_, fun x => ?_⟩
  · rw [mem_unitaryGroup_iff']
    have h11 : star (M.map (algebraMap ℝ ℂ)) = Mᵀ.map (algebraMap ℝ ℂ) := by
      ext i j
      simp [Matrix.star_apply]
    rw [h11, ← Matrix.map_mul, hMM]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · funext p
    have h12 := hM (v x) p
    have h13 : V (WithLp.toLp 2 (v x)) p = w x p := by
      have := hV x
      rw [show (WithLp.toLp 2 (v x) : EuclideanSpace ℝ N) = v' x from rfl, this]
    rw [h13] at h12
    rw [h12]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    push_cast
    rfl

/-- The states of a run. -/
theorem exists_run {X ι : Type} [Fintype ι] {χ : X → ι → ℝ} {f : X → Bool} :
    ∀ (T : ℕ) (K : X → X → ℝ), Solv χ f T K →
      ∃ (W : Type) (_ : Fintype W) (a : ℕ → X → Option ι × W → ℝ),
        (∀ x y, ∑ p, a 0 x p * a 0 y p = K x y) ∧
        (∀ t < T, ∀ x y, ∑ p, a (t + 1) x p * a (t + 1) y p =
          ∑ p, (sgn χ x p.1 * a t x p) * (sgn χ y p.1 * a t y p)) ∧
        ∀ x y, f x ≠ f y → ∑ p, a T x p * a T y p = 0 := by
  classical
  intro T
  induction T with
  | zero =>
    rintro K ⟨⟨W, hW, v, hv⟩, hK⟩
    have hs : ∀ x y, ∑ p : Option ι × W, (if p.1 = none then v x p.2 else 0) *
        (if p.1 = none then v y p.2 else 0) = K x y := by
      intro x y
      rw [Fintype.sum_prod_type, Fintype.sum_option]
      simp [hv]
    refine ⟨W, hW, fun _ x p => if p.1 = none then v x p.2 else 0, hs,
      fun t ht => absurd ht (Nat.not_lt_zero t), fun x y hxy => ?_⟩
    rw [hs, hK x y hxy]
  | succ T ih =>
    rintro K ⟨M, hM, hK, hT⟩
    choose V hV v hv using hM
    obtain ⟨W, hW, a, h0, h1, h2⟩ := ih _ hT
    let A : X → Option ι × ((Σ i, V i) ⊕ W) → ℝ := fun x p => match p.2 with
      | Sum.inl q => if p.1 = q.1 then v q.1 x q.2 else 0
      | Sum.inr _ => 0
    let B : ℕ → X → Option ι × ((Σ i, V i) ⊕ W) → ℝ := fun t x p => match p.2 with
      | Sum.inl _ => 0
      | Sum.inr w => a t x (p.1, w)
    have hA : ∀ (c : Option ι → ℝ) x y, ∑ p, c p.1 * (A x p * A y p) =
        ∑ i, c i * M i x y := by
      intro c x y
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      simp only [A, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single i]
      · simp only [if_true]
        rw [hv, Finset.mul_sum]
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    have hB : ∀ (c : Option ι → ℝ) t x y, ∑ p, c p.1 * (B t x p * B t y p) =
        ∑ p : Option ι × W, c p.1 * (a t x p * a t y p) := by
      intro c t x y
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_sum_type]
      simp [B]
    refine ⟨(Σ i, V i) ⊕ W, inferInstance, fun t => match t with
      | 0 => A
      | t + 1 => B t, fun x y => ?_, fun t ht x y => ?_, fun x y hxy => ?_⟩
    · have := hA (fun _ => 1) x y
      simp only [one_mul] at this
      rw [hK]
      exact this
    · cases t with
      | zero =>
        have e1 := hB (fun _ => 1) 0 x y
        simp only [one_mul] at e1
        have e2 := hA (fun i => sgn χ x i * sgn χ y i) x y
        change ∑ p, B 0 x p * B 0 y p = ∑ p, (sgn χ x p.1 * A x p) * (sgn χ y p.1 * A y p)
        rw [e1, h0, ← e2]
        exact Finset.sum_congr rfl fun p _ => by ring
      | succ t =>
        have e1 := hB (fun _ => 1) (t + 1) x y
        simp only [one_mul] at e1
        have e2 := hB (fun i => sgn χ x i * sgn χ y i) t x y
        change ∑ p, B (t + 1) x p * B (t + 1) y p =
          ∑ p, (sgn χ x p.1 * B t x p) * (sgn χ y p.1 * B t y p)
        rw [e1, h1 t (by omega)]
        have e3 : ∑ p, (sgn χ x p.1 * B t x p) * (sgn χ y p.1 * B t y p) =
            ∑ p, sgn χ x p.1 * sgn χ y p.1 * (B t x p * B t y p) :=
          Finset.sum_congr rfl fun p _ => by ring
        rw [e3, e2]
        exact Finset.sum_congr rfl fun p _ => by ring
    · have e1 := hB (fun _ => 1) T x y
      simp only [one_mul] at e1
      change ∑ p, B T x p * B T y p = 0
      rw [e1, h2 x y hxy]

/-- **From kernels to algorithms.** -/
theorem computesExactly_of_solv {n : ℕ} {f : Input n → Bool} {T : ℕ}
    (h : Solv (bitSign (n := n)) f T fun _ _ => 1) : ComputesExactly f T := by
  classical
  obtain ⟨W, hW, a, h0, h1, h2⟩ := exists_run T _ h
  let S := Unit ⊕ (W × Bool)
  let B : ℕ → Input n → Option (Fin n) × S → ℝ := fun t x p => match p.2 with
    | Sum.inl _ => 0
    | Sum.inr q => if q.2 = (if t = T then f x else false) then a t x (p.1, q.1) else 0
  let start : Option (Fin n) × S := (none, Sum.inl ())
  have hB : ∀ (c : Option (Fin n) → ℝ) (t : ℕ) (x y : Input n),
      (t = T → f x ≠ f y → ∑ p, c p.1 * (a t x p * a t y p) = 0) →
      ∑ p, c p.1 * (B t x p * B t y p) = ∑ p, c p.1 * (a t x p * a t y p) := by
    intro c t x y hc
    by_cases hxy : (if t = T then f x else false) = (if t = T then f y else false)
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_sum_type]
      simp only [B, Finset.univ_unique, mul_zero, Finset.sum_const_zero, zero_add,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hxy, Finset.sum_eq_single (if t = T then f y else false)]
      · simp
      · intro b _ hb
        rw [if_neg hb, zero_mul, mul_zero]
      · simp
    · have ht : t = T := by
        by_contra ht
        simp [ht] at hxy
      have hf : f x ≠ f y := by simpa [ht] using hxy
      rw [hc ht hf]
      refine Finset.sum_eq_zero fun p _ => ?_
      obtain ⟨i, s⟩ := p
      cases s with
      | inl u => simp [B]
      | inr q =>
        simp only [B, ht, if_true]
        by_cases hq : q.2 = f x
        · rw [if_pos hq, if_neg fun h => hf (hq.symm.trans h)]
          ring
        · rw [if_neg hq]
          ring
  have hgram : ∀ t x y, (t = T → f x ≠ f y → ∑ p, a t x p * a t y p = 0) →
      ∑ p, B t x p * B t y p = ∑ p, a t x p * a t y p := by
    intro t x y hc
    have := hB (fun _ => 1) t x y (by simpa only [one_mul] using hc)
    simpa only [one_mul] using this
  have hcross : ∀ t x y, t = T → f x ≠ f y → ∑ p, a t x p * a t y p = 0 := by
    rintro t x y rfl hxy
    exact h2 x y hxy
  have hU : ∀ t : ℕ, ∃ M ∈ unitaryGroup (Option (Fin n) × S) ℂ, t ≤ T → ∀ x : Input n,
      M *ᵥ (match t with
        | 0 => Pi.single start 1
        | t + 1 => fun p => phase x p.1 * ((B t x p : ℝ) : ℂ)) =
        fun p => ((B t x p : ℝ) : ℂ) := by
    intro t
    by_cases ht : t ≤ T
    · cases t with
      | zero =>
        obtain ⟨M, hM, hMx⟩ := exists_unitary
          (fun (_ : Input n) (p : Option (Fin n) × S) => if p = start then (1 : ℝ) else 0)
          (B 0) (by
            intro x y
            rw [hgram 0 x y (hcross 0 x y), h0, Finset.sum_eq_single start]
            · simp
            · intro b _ hb
              simp [hb]
            · simp)
        refine ⟨M, hM, fun _ x => ?_⟩
        rw [← hMx x]
        congr 1
        funext p
        by_cases hp : p = start
        · subst hp; simp
        · simp [hp]
      | succ t =>
        obtain ⟨M, hM, hMx⟩ := exists_unitary
          (fun (x : Input n) (p : Option (Fin n) × S) => sgn bitSign x p.1 * B t x p)
          (B (t + 1)) (by
            intro x y
            rw [hgram (t + 1) x y (hcross (t + 1) x y), h1 t (by omega)]
            have e1 := hB (fun i => sgn bitSign x i * sgn bitSign y i) t x y
              (fun h => absurd h (by omega))
            have e2 : ∑ p, sgn bitSign x p.1 * B t x p * (sgn bitSign y p.1 * B t y p) =
                ∑ p, sgn bitSign x p.1 * sgn bitSign y p.1 * (B t x p * B t y p) :=
              Finset.sum_congr rfl fun p _ => by ring
            rw [e2, e1]
            exact Finset.sum_congr rfl fun p _ => by ring)
        refine ⟨M, hM, fun _ x => ?_⟩
        rw [← hMx x]
        congr 1
        funext p
        change phase x p.1 * ((B t x p : ℝ) : ℂ) = _
        rw [phase_eq]
        push_cast
        rfl
    · exact ⟨1, one_mem _, fun h => absurd h ht⟩
  choose M hM hMx using hU
  have hfin : ∀ t ≤ T, ∀ x, finalState M start x t = fun p => ((B t x p : ℝ) : ℂ) := by
    intro t
    induction t with
    | zero => intro ht x; exact hMx 0 ht x
    | succ t ih =>
      intro ht x
      have := hMx (t + 1) ht x
      rw [finalState, ih (by omega) x]
      exact this
  refine ⟨S, inferInstance, inferInstance, M, start, fun p => match p.2 with
    | Sum.inl _ => false
    | Sum.inr q => q.2, hM, fun x p hp => ?_⟩
  rw [hfin T le_rfl x] at hp
  obtain ⟨i, s⟩ := p
  cases s with
  | inl u => simp [B] at hp
  | inr q =>
    change q.2 = f x
    by_contra hq
    simp [B, hq] at hp

end ExactUnbalanceSeven
