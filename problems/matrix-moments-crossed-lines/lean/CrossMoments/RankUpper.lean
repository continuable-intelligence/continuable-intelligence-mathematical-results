import CrossMoments.Subspace
import CrossMoments.Main

/-! # A representation of small total rank -/

set_option autoImplicit false

namespace CrossMoments

open Matrix Module
open scoped ComplexOrder

variable {q k : ℕ}

/-- The coefficient of the monomial `1` of a vector polynomial of degree less than `k`. -/
noncomputable def head (f : Fin k × Fin q → ℂ) (p : Fin q) : ℂ :=
  ∑ j : Fin k, if j.1 = 0 then f (j, p) else 0

theorem sum_head {V : Type*} [AddCommGroup V] [Module ℂ V] (f : Fin k × Fin q → ℂ) (g : Fin q → V) :
    ∑ j : Fin k, ∑ p, f (j, p) • (if j.1 = 0 then g p else 0) = ∑ p, head f p • g p := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [head, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- The linear map `f ↦ ∑ f(0, p) g_p`. -/
noncomputable def headMap {V : Type*} [AddCommGroup V] [Module ℂ V] (g : Fin q → V) :
    (Fin k × Fin q → ℂ) →ₗ[ℂ] V where
  toFun f := ∑ p, head f p • g p
  map_add' f f' := by
    simp only [← sum_head, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z f := by
    simp only [← sum_head, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The columns of `1, x, …, x^k`. -/
def lineCol (c : Fin q → E) (X : Fin k → Fin q → E) : ℕ → Fin q → E
  | 0, p => c p
  | i + 1, p => if hi : i < k then X ⟨i, hi⟩ p else 0

theorem finrank_axis_le (X : Fin k → Fin q → E) : finrank ℂ (axis X) ≤ k * q := by
  have h := finrank_range_le_card (R := ℂ) fun s : Fin k × Fin q => X s.1 s.2
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  exact h

variable [FiniteDimensional ℂ E]

/-- **One axis, with ranks.** -/
theorem exists_axis_rank (c : Fin q → E) (X Z : Fin k → Fin q → E) (R : Submodule ℂ E)
    (hRX : ∀ x ∈ axis X, ∀ y ∈ R, inner ℂ x y = 0) (ρ : Fin q → R)
    (hρ : ∀ p, c p = along c X p + along c Z p + ρ p) (a : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hc : ∀ j p r, inner ℂ (c p) (X j r) = a (j.1 + 1) p r)
    (hc' : ∀ j p r, inner ℂ (X j p) (c r) = a (j.1 + 1) p r)
    (hX : ∀ i j p r, inner ℂ (X i p) (X j r) = a (i.1 + 1 + (j.1 + 1)) p r)
    (hli : ∀ (f : Fin k × Fin q → ℂ), ∑ j : Fin k, ∑ p, f (j, p) • lineCol c X j.1 p ∈ axis Z →
      f = 0)
    (S : R →ₗ[ℂ] R)
    (hS : ∀ f : Fin k × Fin q → ℂ, shifted k a *ᵥ f = 0 → S (headMap ρ f) = 0 →
      headMap ρ f = 0) :
    ∃ (n : ℕ) (t : Fin n → ℝ) (A : Fin n → Matrix (Fin q) (Fin q) ℂ),
      (∀ l, (A l).PosSemidef) ∧ (∑ l, (A l).rank ≤ k * q + finrank ℂ (LinearMap.range S)) ∧
        (∀ p r, (∑ l, A l) p r = inner ℂ (along c X p) (along c X r) +
          inner ℂ (S (ρ p)) (S (ρ r))) ∧
        ∀ j, 1 ≤ j → j ≤ 2 * k → ∑ l, ((t l : ℂ) ^ j) • A l = a j := by
  classical
  let U : Submodule ℂ E := axis X ⊔ (LinearMap.range S).map R.subtype
  have hSU : ∀ p, (S (ρ p) : E) ∈ U := fun p =>
    Submodule.mem_sup_right ⟨S (ρ p), ⟨ρ p, rfl⟩, rfl⟩
  have hXU : ∀ x ∈ axis X, x ∈ U := fun x hx => Submodule.mem_sup_left hx
  let Y : ℕ → Fin q → E := fun i p => match i with
    | 0 => along c X p + S (ρ p)
    | i + 1 => if hi : i < k then X ⟨i, hi⟩ p else 0
  have hYU : ∀ i p, Y i p ∈ U := by
    intro i p
    cases i with
    | zero => exact Submodule.add_mem _ (hXU _ (along_mem c X p)) (hSU p)
    | succ i =>
      change (if hi : i < k then X ⟨i, hi⟩ p else 0) ∈ U
      split_ifs
      · exact hXU _ (mem_axis X _ p)
      · exact U.zero_mem
  have hYX : ∀ (i : ℕ) (hi : i < k) p, Y (i + 1) p = X ⟨i, hi⟩ p := fun i hi p => dif_pos hi
  have hRX' : ∀ x ∈ axis X, ∀ y ∈ R, inner ℂ y x = 0 := fun x hx y hy => by
    rw [← inner_conj_symm, hRX x hx y hy, map_zero]
  let A₀ : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun p r => inner ℂ (Y 0 p) (Y 0 r)
  have hA₀ : ∀ p r, A₀ p r = inner ℂ (along c X p) (along c X r) +
      inner ℂ (S (ρ p)) (S (ρ r)) := by
    intro p r
    change inner ℂ (along c X p + (S (ρ p) : E)) (along c X r + (S (ρ r) : E)) = _
    rw [inner_add_left, inner_add_right, inner_add_right,
      hRX _ (along_mem c X p) _ (S (ρ r)).2, hRX' _ (along_mem c X r) _ (S (ρ p)).2,
      Submodule.coe_inner]
    ring
  let H : ℕ → Matrix (Fin q) (Fin q) ℂ := fun j => if j = 0 then A₀ else a j
  have hzero : ∀ j p r, inner ℂ (X j p) (Y 0 r) = a (j.1 + 1) p r := by
    intro j p r
    change inner ℂ (X j p) (along c X r + (S (ρ r) : E)) = _
    rw [inner_add_right, hRX _ (mem_axis X j p) _ (S (ρ r)).2, add_zero, ← hc' j p r]
    have := inner_along c X r (mem_axis X j p)
    rw [inner_sub_right, sub_eq_zero] at this
    exact this.symm
  have hzero' : ∀ j p r, inner ℂ (Y 0 p) (X j r) = a (j.1 + 1) p r := by
    intro j p r
    rw [← inner_conj_symm, hzero, ← hc', inner_conj_symm, hc]
  have hH : ∀ i j, i ≤ k → j ≤ k → ∀ p r, inner ℂ (Y i p) (Y j r) = H (i + j) p r := by
    intro i j hi hj p r
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        rw [hYX j (by omega), hzero', zero_add]
        rfl
    | succ i =>
      cases j with
      | zero =>
        rw [hYX i (by omega), hzero]
        rfl
      | succ j =>
        rw [hYX i (by omega), hYX j (by omega), hX]
        rfl
  have hker : ∀ f : Fin k × Fin q → ℂ, ∑ j : Fin k, ∑ p, f (j, p) • Y j.1 p = 0 → f = 0 := by
    intro f hf
    have h1 : shifted k a *ᵥ f = 0 := by
      funext s
      obtain ⟨i, r⟩ := s
      have h2 : inner ℂ (X i r) (∑ j : Fin k, ∑ p, f (j, p) • Y j.1 p) = 0 := by
        rw [hf, inner_zero_right]
      rw [Pi.zero_apply, ← h2, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      simp only [inner_sum, inner_smul_right]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
      have h5 := hH (i.1 + 1) j.1 (by omega) (by omega) r p
      rw [hYX i.1 i.2] at h5
      rw [show inner ℂ (X i r) (Y j.1 p) = H (i.1 + 1 + j.1) r p from h5]
      change a (i.1 + j.1 + 1) r p * f (j, p) =
        f (j, p) * (if i.1 + 1 + j.1 = 0 then A₀ else a (i.1 + 1 + j.1)) r p
      rw [if_neg (by omega), show i.1 + 1 + j.1 = i.1 + j.1 + 1 by omega, mul_comm]
    let x : E := ∑ j : Fin k, ∑ p, f (j, p) • lineCol (along c X) X j.1 p
    have hx : x ∈ axis X := by
      refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun p _ =>
        Submodule.smul_mem _ _ ?_
      obtain ⟨j, hj⟩ := j
      cases j with
      | zero => exact along_mem c X p
      | succ j =>
        change (if hi : j < k then X ⟨j, hi⟩ p else 0) ∈ axis X
        rw [dif_pos (by omega)]
        exact mem_axis X _ p
    have hsplit : ∀ (g : Fin q → E), (∑ j : Fin k, ∑ p, f (j, p) •
        (lineCol (along c X) X j.1 p + if j.1 = 0 then g p else 0)) =
          x + ∑ p, head f p • g p := by
      intro g
      simp only [smul_add, Finset.sum_add_distrib, sum_head]
      rfl
    have hY : ∀ (j : Fin k) p, Y j.1 p = lineCol (along c X) X j.1 p +
        if j.1 = 0 then (S (ρ p) : E) else 0 := by
      rintro ⟨j, hj⟩ p
      cases j with
      | zero => rfl
      | succ j =>
        rw [if_neg (by simp), add_zero]
        rfl
    have hL : ∀ (j : Fin k) p, lineCol c X j.1 p = lineCol (along c X) X j.1 p +
        if j.1 = 0 then along c Z p + (ρ p : E) else 0 := by
      rintro ⟨j, hj⟩ p
      cases j with
      | zero =>
        rw [if_pos rfl, ← add_assoc]
        exact hρ p
      | succ j =>
        rw [if_neg (by simp), add_zero]
        rfl
    simp only [hY] at hf
    rw [hsplit] at hf
    have hhead : ∀ F : R →ₗ[ℂ] R, ∑ p, head f p • (F (ρ p) : E) = (F (headMap ρ f) : E) := by
      intro F
      change _ = ((F (∑ p, head f p • ρ p) : R) : E)
      rw [map_sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, Submodule.coe_smul]
    rw [hhead S] at hf
    have hS0 : S (headMap ρ f) = 0 := by
      have h3 : inner ℂ (S (headMap ρ f) : E) (x + (S (headMap ρ f) : E)) = 0 := by
        rw [hf, inner_zero_right]
      rw [inner_add_right, hRX' x hx _ (S (headMap ρ f)).2, zero_add] at h3
      exact Subtype.ext (inner_self_eq_zero.1 h3)
    have hρ0 := hS f h1 hS0
    rw [hS0, Submodule.coe_zero, add_zero] at hf
    refine hli f ?_
    simp only [hL]
    rw [hsplit, hf, zero_add]
    simp only [smul_add, Finset.sum_add_distrib]
    have h4 := hhead LinearMap.id
    simp only [LinearMap.id_apply] at h4
    rw [h4, hρ0, Submodule.coe_zero, add_zero]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (along_mem c Z p)
  obtain ⟨t, A, hA, hr, hm⟩ := exists_atoms_rank (E := U) (k := k)
    (fun i p => ⟨Y i p, hYU i p⟩) H (fun i j hi hj p r => hH i j hi hj p r) (by
      intro d hd
      have h1 : ∑ j : Fin k, ∑ p, d j p • Y j.1 p = 0 := by
        have := congrArg Subtype.val hd
        simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using this
      have h2 := hker (fun s => d s.1 s.2) h1
      have h3 : ∀ i p, d i p = 0 := fun i p => congrFun h2 (i, p)
      simp only [h3, zero_smul, Finset.sum_const_zero])
  refine ⟨_, t, A, hA, ?_, fun p r => ?_, fun j hj1 hj2 => ?_⟩
  · have h1 : ∑ l, (A l).rank ≤ finrank ℂ U := by
      refine (Finset.sum_le_sum fun l _ => hr l).trans ?_
      simp
    have h2 : finrank ℂ U ≤ finrank ℂ (axis X) +
        finrank ℂ ((LinearMap.range S).map R.subtype) :=
      Submodule.finrank_add_le_finrank_add_finrank _ _
    have h3 := finrank_axis_le X
    have h4 := Submodule.finrank_map_le R.subtype (LinearMap.range S)
    omega
  · rw [← hA₀]
    have h1 := hm 0 (Nat.zero_le _)
    simp only [pow_zero, one_smul] at h1
    rw [h1]
    rfl
  · rw [hm j hj2]
    exact if_neg (by omega)

theorem finrank_ker_shifted (a : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    finrank ℂ (LinearMap.ker (shifted k a).mulVecLin) = k * q - (shifted k a).rank := by
  have h := (shifted k a).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  change (shifted k a).rank + _ = _ at h
  omega

/-- The upper bound. -/
theorem exists_small_rank {S₀ : Matrix (Fin q) (Fin q) ℂ} {a b : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hM : (momentMatrix k S₀ a b).PosDef) :
    ∃ N, HasTotalRank k S₀ a b N ∧ N ≤ (2 * k + 1) * q +
      ((k * q - (shifted k a).rank) + (k * q - (shifted k b).rank) - q) := by
  classical
  obtain ⟨N, hN⟩ := exists_factor hM.posSemidef
  let col : Mon k × Fin q → EuclideanSpace ℂ (Mon k × Fin q) :=
    fun s => WithLp.toLp 2 fun i => N i s
  have hcol : ∀ s s', inner ℂ (col s) (col s') = momentMatrix k S₀ a b s s' := by
    intro s s'
    rw [hN, PiLp.inner_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [col, mul_comm]
  have hind : LinearIndependent ℂ col := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have h1 : momentMatrix k S₀ a b *ᵥ f = 0 := by
      funext s
      have h2 : inner ℂ (col s) (∑ s', f s' • col s') = 0 := by rw [hf, inner_zero_right]
      rw [Pi.zero_apply, ← h2, inner_sum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [inner_smul_right, hcol, mul_comm]
    have h3 : f = 0 := by
      by_contra hne
      have h4 := hM.dotProduct_mulVec_pos hne
      rw [h1, dotProduct_zero] at h4
      exact lt_irrefl _ h4
    exact fun s => congrFun h3 s
  let c : Fin q → EuclideanSpace ℂ (Mon k × Fin q) := fun p => col (Sum.inl (), p)
  let X : Fin k → Fin q → EuclideanSpace ℂ (Mon k × Fin q) :=
    fun i p => col (Sum.inr (Sum.inl i), p)
  let Z : Fin k → Fin q → EuclideanSpace ℂ (Mon k × Fin q) :=
    fun i p => col (Sum.inr (Sum.inr i), p)
  have hXZ : ∀ i p j r, inner ℂ (X i p) (Z j r) = 0 := fun i p j r => hcol _ _
  have hZX : ∀ i p j r, inner ℂ (Z i p) (X j r) = 0 := fun i p j r => hcol _ _
  let R : Submodule ℂ (EuclideanSpace ℂ (Mon k × Fin q)) :=
    Submodule.span ℂ (Set.range (rest c X Z))
  have hRq : finrank ℂ R ≤ q := by
    have h := finrank_range_le_card (R := ℂ) (rest c X Z)
    rwa [Fintype.card_fin] at h
  let ρ : Fin q → R := fun p => ⟨rest c X Z p, Submodule.subset_span ⟨p, rfl⟩⟩
  have hρ : ∀ p, c p = along c X p + along c Z p + ρ p := by
    intro p
    change c p = along c X p + along c Z p + rest c X Z p
    simp only [rest]
    abel
  have hρ' : ∀ p, c p = along c Z p + along c X p + ρ p := by
    intro p
    rw [add_comm (along c Z p)]
    exact hρ p
  have hrest : rest c Z X = rest c X Z := by
    funext p
    simp only [rest]
    abel
  have hperp : ∀ (W : Submodule ℂ (EuclideanSpace ℂ (Mon k × Fin q))),
      (∀ x ∈ W, ∀ p, inner ℂ x (rest c X Z p) = 0) → ∀ x ∈ W, ∀ y ∈ R, inner ℂ x y = 0 := by
    intro W hW x hx y hy
    have h1 : R ≤ (Submodule.span ℂ {x})ᗮ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hW x hx p)
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (h1 hy)
  have hRX := hperp (axis X) fun x hx p => inner_rest c hXZ p hx
  have hRZ := hperp (axis Z) fun x hx p => by
    rw [← hrest]
    exact inner_rest c hZX p hx
  have hli : ∀ (ι : Fin k → Mon k) (V W : Fin k → Fin q → EuclideanSpace ℂ (Mon k × Fin q))
      (κ : Fin k → Mon k), Function.Injective (Sum.elim ι κ) →
      (∀ j p, W j p = col (κ j, p)) → (∀ j p, lineCol c V j.1 p = col (ι j, p)) →
      ∀ f : Fin k × Fin q → ℂ, ∑ j : Fin k, ∑ p, f (j, p) • lineCol c V j.1 p ∈ axis W →
        f = 0 := by
    intro ι V W κ hinj hW hV f hf
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hf
    let g : (Fin k × Fin q) ⊕ (Fin k × Fin q) → Mon k × Fin q :=
      Sum.elim (fun s => (ι s.1, s.2)) fun s => (κ s.1, s.2)
    have hg : Function.Injective g := by
      rintro (⟨i, p⟩ | ⟨i, p⟩) (⟨j, r⟩ | ⟨j, r⟩) h
      · have h1 := hinj (a₁ := Sum.inl i) (a₂ := Sum.inl j) (congrArg Prod.fst h)
        have h2 : p = r := congrArg Prod.snd h
        rw [Sum.inl.inj h1, h2]
      · exact absurd (hinj (a₁ := Sum.inl i) (a₂ := Sum.inr j) (congrArg Prod.fst h)) (by simp)
      · exact absurd (hinj (a₁ := Sum.inr i) (a₂ := Sum.inl j) (congrArg Prod.fst h)) (by simp)
      · have h1 := hinj (a₁ := Sum.inr i) (a₂ := Sum.inr j) (congrArg Prod.fst h)
        have h2 : p = r := congrArg Prod.snd h
        rw [Sum.inr.inj h1, h2]
    have h1 := Fintype.linearIndependent_iff.1 (hind.comp g hg) (Sum.elim f fun s => -w s) (by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib, Function.comp_apply,
        g]
      rw [← sub_eq_add_neg, sub_eq_zero, Fintype.sum_prod_type]
      simp only [hV, hW] at hw
      exact hw.symm)
    funext s
    exact h1 (Sum.inl s)
  have hlX : ∀ f : Fin k × Fin q → ℂ,
      ∑ j : Fin k, ∑ p, f (j, p) • lineCol c X j.1 p ∈ axis Z → f = 0 := by
    refine hli (fun j => if h : 0 < j.1 then Sum.inr (Sum.inl ⟨j.1 - 1, by omega⟩)
      else Sum.inl ()) X Z (fun j => Sum.inr (Sum.inr j)) ?_ (fun _ _ => rfl) ?_
    · rintro (i | i) (j | j) h
      · simp only [Sum.elim_inl] at h
        split_ifs at h with h1 h2 h2
        · have h3 := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj h))
          simp only at h3
          exact congrArg _ (Fin.ext (by omega))
        · exact congrArg _ (Fin.ext (by omega))
      · simp only [Sum.elim_inl, Sum.elim_inr] at h
        split_ifs at h
        simp at h
      · simp only [Sum.elim_inl, Sum.elim_inr] at h
        split_ifs at h
        simp at h
      · simpa using h
    · rintro ⟨j, hj⟩ p
      cases j with
      | zero => rfl
      | succ j =>
        simp only
        rw [dif_pos (Nat.succ_pos j)]
        exact dif_pos (by omega)
  have hlZ : ∀ f : Fin k × Fin q → ℂ,
      ∑ j : Fin k, ∑ p, f (j, p) • lineCol c Z j.1 p ∈ axis X → f = 0 := by
    refine hli (fun j => if h : 0 < j.1 then Sum.inr (Sum.inr ⟨j.1 - 1, by omega⟩)
      else Sum.inl ()) Z X (fun j => Sum.inr (Sum.inl j)) ?_ (fun _ _ => rfl) ?_
    · rintro (i | i) (j | j) h
      · simp only [Sum.elim_inl] at h
        split_ifs at h with h1 h2 h2
        · have h3 := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj h))
          simp only at h3
          exact congrArg _ (Fin.ext (by omega))
        · exact congrArg _ (Fin.ext (by omega))
      · simp only [Sum.elim_inl, Sum.elim_inr] at h
        split_ifs at h
        simp at h
      · simp only [Sum.elim_inl, Sum.elim_inr] at h
        split_ifs at h
        simp at h
      · simpa using h
    · rintro ⟨j, hj⟩ p
      cases j with
      | zero => rfl
      | succ j =>
        simp only
        rw [dif_pos (Nat.succ_pos j)]
        exact dif_pos (by omega)
  let N₁ : Submodule ℂ R := (LinearMap.ker (shifted k a).mulVecLin).map (headMap ρ)
  let N₂ : Submodule ℂ R := (LinearMap.ker (shifted k b).mulVecLin).map (headMap ρ)
  have hN₁ : finrank ℂ N₁ ≤ k * q - (shifted k a).rank := by
    rw [← finrank_ker_shifted]
    exact Submodule.finrank_map_le _ _
  have hN₂ : finrank ℂ N₂ ≤ k * q - (shifted k b).rank := by
    rw [← finrank_ker_shifted]
    exact Submodule.finrank_map_le _ _
  obtain ⟨S, T, hST, hS, hT, hrk⟩ := exists_split N₁ N₂
  obtain ⟨n, t, A, hA, hAr, hA0, hAm⟩ := exists_axis_rank c X Z R hRX ρ hρ a
    (fun j p r => hcol _ _) (fun j p r => hcol _ _) (fun i j p r => hcol _ _) hlX S
    (fun f hf h => hS _ ⟨f, hf, rfl⟩ h)
  obtain ⟨m, r, B, hB, hBr, hB0, hBm⟩ := exists_axis_rank c Z X R hRZ ρ hρ' b
    (fun j p r => hcol _ _) (fun j p r => hcol _ _) (fun i j p r => hcol _ _) hlZ T
    (fun f hf h => hT _ ⟨f, hf, rfl⟩ h)
  refine ⟨_, ⟨n, m, t, A, r, B, hA, hB, ?_, fun j h1 h2 => ⟨hAm j h1 h2, hBm j h1 h2⟩, rfl⟩, ?_⟩
  · ext p p'
    rw [Matrix.add_apply, hA0, hB0]
    have hS₀ : S₀ p p' = inner ℂ (c p) (c p') :=
      (hcol (Sum.inl (), p) (Sum.inl (), p')).symm
    rw [hS₀, hρ p, hρ p']
    have e1 : ∀ p p', inner ℂ (along c X p) (along c Z p') = 0 := fun p p' =>
      axis_orthogonal hXZ (along_mem c X p) (along_mem c Z p')
    have e2 : ∀ p p', inner ℂ (along c Z p) (along c X p') = 0 := fun p p' =>
      axis_orthogonal hZX (along_mem c Z p) (along_mem c X p')
    have e3 : ∀ p p', inner ℂ (along c X p) (ρ p' : EuclideanSpace ℂ (Mon k × Fin q)) = 0 :=
      fun p p' => hRX _ (along_mem c X p) _ (ρ p').2
    have e4 : ∀ p p', inner ℂ (along c Z p) (ρ p' : EuclideanSpace ℂ (Mon k × Fin q)) = 0 :=
      fun p p' => hRZ _ (along_mem c Z p) _ (ρ p').2
    have e5 : ∀ p p', inner ℂ (ρ p : EuclideanSpace ℂ (Mon k × Fin q)) (along c X p') = 0 :=
      fun p p' => by rw [← inner_conj_symm, e3, map_zero]
    have e6 : ∀ p p', inner ℂ (ρ p : EuclideanSpace ℂ (Mon k × Fin q)) (along c Z p') = 0 :=
      fun p p' => by rw [← inner_conj_symm, e4, map_zero]
    simp only [inner_add_left, inner_add_right, e1, e2, e3, e4, e5, e6, ← Submodule.coe_inner]
    linear_combination hST (ρ p) (ρ p')
  · have h1 : max (finrank ℂ R) (finrank ℂ N₁ + finrank ℂ N₂) ≤
        q + ((k * q - (shifted k a).rank) + (k * q - (shifted k b).rank) - q) := by
      refine max_le ?_ ?_ <;> omega
    have h2 : (2 * k + 1) * q = k * q + k * q + q := by ring
    omega

end CrossMoments
