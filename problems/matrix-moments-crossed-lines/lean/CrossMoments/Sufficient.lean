import CrossMoments.Hamburger

/-! # Splitting the total mass -/

set_option autoImplicit false

namespace CrossMoments

open Matrix
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The span of the columns of one axis. -/
def axis {q k : ℕ} (X : Fin k → Fin q → E) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range fun s : Fin k × Fin q => X s.1 s.2)

theorem mem_axis {q k : ℕ} (X : Fin k → Fin q → E) (i : Fin k) (p : Fin q) : X i p ∈ axis X :=
  Submodule.subset_span ⟨(i, p), rfl⟩

theorem axis_orthogonal {q k : ℕ} {X Z : Fin k → Fin q → E}
    (h : ∀ i p j r, inner ℂ (X i p) (Z j r) = 0) {x z : E} (hx : x ∈ axis X) (hz : z ∈ axis Z) :
    inner ℂ x z = 0 := by
  have h1 : axis X ⟂ axis Z := by
    unfold axis
    rw [Submodule.isOrtho_span]
    rintro _ ⟨⟨i, p⟩, rfl⟩ _ ⟨⟨j, r⟩, rfl⟩
    exact h i p j r
  exact Submodule.isOrtho_iff_inner_eq.1 h1 x hx z hz

variable [FiniteDimensional ℂ E]

/-- The component of the columns of `1` along an axis. -/
noncomputable def along {q k : ℕ} (c : Fin q → E) (X : Fin k → Fin q → E) (p : Fin q) : E :=
  (axis X).starProjection (c p)

/-- The component orthogonal to both axes. -/
noncomputable def rest {q k : ℕ} (c : Fin q → E) (X Z : Fin k → Fin q → E) (p : Fin q) : E :=
  c p - along c X p - along c Z p

theorem along_mem {q k : ℕ} (c : Fin q → E) (X : Fin k → Fin q → E) (p : Fin q) :
    along c X p ∈ axis X := Submodule.starProjection_apply_mem _ _

theorem inner_along {q k : ℕ} (c : Fin q → E) (X : Fin k → Fin q → E) (p : Fin q) {x : E}
    (hx : x ∈ axis X) : inner ℂ x (c p - along c X p) = 0 :=
  (Submodule.mem_orthogonal _ _).1 (Submodule.sub_starProjection_mem_orthogonal (c p)) x hx

theorem inner_rest {q k : ℕ} (c : Fin q → E) {X Z : Fin k → Fin q → E}
    (h : ∀ i p j r, inner ℂ (X i p) (Z j r) = 0) (p : Fin q) {x : E} (hx : x ∈ axis X) :
    inner ℂ x (rest c X Z p) = 0 := by
  rw [rest, inner_sub_right, inner_along c X p hx, axis_orthogonal h hx (along_mem c Z p), sub_zero]

/-- **One axis.** If the columns satisfy the recursiveness along the axis `X`, the moments along
this axis have a representing measure with the total mass `⟨along, along⟩ + ½ ⟨rest, rest⟩`. -/
theorem exists_axis {q k : ℕ} (c : Fin q → E) (X Z : Fin k → Fin q → E)
    (h : ∀ i p j r, inner ℂ (X i p) (Z j r) = 0) (a : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hc : ∀ j p r, inner ℂ (c p) (X j r) = a (j.1 + 1) p r)
    (hc' : ∀ j p r, inner ℂ (X j p) (c r) = a (j.1 + 1) p r)
    (hX : ∀ i j p r, inner ℂ (X i p) (X j r) = a (i.1 + 1 + (j.1 + 1)) p r)
    (hR : ∀ (u : Fin q → ℂ) (v w : Fin k → Fin q → ℂ), (∀ i : Fin k, i.1 + 1 = k → v i = 0) →
      ∑ p, u p • c p + ∑ i, ∑ p, v i p • X i p + ∑ i, ∑ p, w i p • Z i p = 0 →
        ∑ i : Fin k, ∑ p, (if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ p else u p) • X i p = 0) :
    ∃ (n : ℕ) (t : Fin n → ℝ) (A : Fin n → Matrix (Fin q) (Fin q) ℂ),
      (∀ l, (A l).PosSemidef) ∧
        (∀ p r, (∑ l, A l) p r = inner ℂ (along c X p) (along c X r) +
          1 / 2 * inner ℂ (rest c X Z p) (rest c X Z r)) ∧
        ∀ j, 1 ≤ j → j ≤ 2 * k → ∑ l, ((t l : ℂ) ^ j) • A l = a j := by
  classical
  let h₂ : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hh : h₂ * h₂ = 1 / 2 := by
    simp only [h₂]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hhc : (starRingEnd ℂ) h₂ = h₂ := Complex.conj_ofReal _
  have hh0 : h₂ ≠ 0 := by
    intro h0
    rw [h0] at hh
    norm_num at hh
  let Y : ℕ → Fin q → E := fun i p => match i with
    | 0 => along c X p + h₂ • rest c X Z p
    | i + 1 => if hi : i < k then X ⟨i, hi⟩ p else 0
  have hYX : ∀ (i : ℕ) (hi : i < k) p, Y (i + 1) p = X ⟨i, hi⟩ p := fun i hi p => dif_pos hi
  let A₀ : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun p r => inner ℂ (Y 0 p) (Y 0 r)
  have hA₀ : ∀ p r, A₀ p r = inner ℂ (along c X p) (along c X r) +
      1 / 2 * inner ℂ (rest c X Z p) (rest c X Z r) := by
    intro p r
    change inner ℂ (along c X p + h₂ • rest c X Z p) (along c X r + h₂ • rest c X Z r) = _
    have e1 : inner ℂ (along c X p) (rest c X Z r) = 0 := inner_rest c h r (along_mem c X p)
    have e2 : inner ℂ (rest c X Z p) (along c X r) = 0 := by
      rw [← inner_conj_symm, inner_rest c h p (along_mem c X r), map_zero]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, e1, e2, hhc, ← hh]
    ring
  let H : ℕ → Matrix (Fin q) (Fin q) ℂ := fun j => if j = 0 then A₀ else a j
  have hzero : ∀ j p r, inner ℂ (X j p) (Y 0 r) = a (j.1 + 1) p r := by
    intro j p r
    change inner ℂ (X j p) (along c X r + h₂ • rest c X Z r) = _
    rw [inner_add_right, inner_smul_right, inner_rest c h r (mem_axis X j p), mul_zero, add_zero,
      ← hc' j p r]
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
  have hRY : ∀ d : Fin k → Fin q → ℂ, ∑ i, ∑ p, d i p • Y i.1 p = 0 →
      ∑ i, ∑ p, d i p • Y (i.1 + 1) p = 0 := by
    intro d hd
    cases k with
    | zero => simp
    | succ k' =>
      let u : Fin q → ℂ := d 0
      let v : Fin (k' + 1) → Fin q → ℂ := fun i p =>
        if hi : i.1 + 1 < k' + 1 then d ⟨i.1 + 1, hi⟩ p else 0
      have hvX : ∑ i, ∑ p, v i p • X i p = ∑ i : Fin k', ∑ p, d i.succ p • X i.castSucc p := by
        rw [Fin.sum_univ_castSucc]
        have e0 : ∑ p, v (Fin.last k') p • X (Fin.last k') p = 0 := by
          refine Finset.sum_eq_zero fun p _ => ?_
          simp [v]
        rw [e0, add_zero]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
        have : v i.castSucc p = d i.succ p := by
          simp only [v]
          rw [dif_pos (by simp)]
          rfl
        rw [this]
      rw [Fin.sum_univ_succ] at hd
      have hY0 : ∑ p, d 0 p • Y 0 p = ∑ p, u p • along c X p + h₂ • ∑ p, u p • rest c X Z p := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        change d 0 p • (along c X p + h₂ • rest c X Z p) = _
        rw [smul_add, smul_comm]
      have hYs : ∑ i : Fin k', ∑ p, d i.succ p • Y i.succ.1 p =
          ∑ i : Fin k', ∑ p, d i.succ p • X i.castSucc p := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
        rw [show Y i.succ.1 p = Y (i.1 + 1) p from rfl, hYX i.1 (by omega)]
        rfl
      rw [show Y (0 : Fin (k' + 1)).1 = Y 0 from rfl, hY0, hYs, ← hvX] at hd
      let z : E := ∑ p, u p • along c X p + ∑ i, ∑ p, v i p • X i p
      let ρ : E := ∑ p, u p • rest c X Z p
      have hz : z ∈ axis X := Submodule.add_mem _
        (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (along_mem c X p))
        (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun p _ =>
          Submodule.smul_mem _ _ (mem_axis X i p))
      have hzρ : z + h₂ • ρ = 0 := by
        rw [← hd]
        simp only [z, ρ]
        abel
      have hzr : inner ℂ z ρ = 0 := by
        simp only [ρ, inner_sum, inner_smul_right]
        exact Finset.sum_eq_zero fun p _ => by rw [inner_rest c h p hz, mul_zero]
      have hρ : ρ = 0 := by
        have h1 : inner ℂ (z + h₂ • ρ) ρ = 0 := by rw [hzρ, inner_zero_left]
        rw [inner_add_left, hzr, zero_add, inner_smul_left, hhc] at h1
        exact inner_self_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hh0)
      have hz0 : z = 0 := by rwa [hρ, smul_zero, add_zero] at hzρ
      have hmem : -∑ p, u p • along c Z p ∈ axis Z := Submodule.neg_mem _
        (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (along_mem c Z p))
      obtain ⟨w', hw'⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
      have hw : ∑ i, ∑ p, w' (i, p) • Z i p = -∑ p, u p • along c Z p := by
        rw [← hw', Fintype.sum_prod_type]
      have hsum : ∑ p, u p • c p + ∑ i, ∑ p, v i p • X i p + ∑ i, ∑ p, w' (i, p) • Z i p = 0 := by
        have e1 : ∑ p, u p • c p = ∑ p, u p • along c X p + ∑ p, u p • along c Z p + ρ := by
          simp only [ρ]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← smul_add, ← smul_add]
          congr 1
          simp only [rest]
          abel
        have e2 : ∑ p, u p • c p + ∑ i, ∑ p, v i p • X i p + -∑ p, u p • along c Z p = z + ρ := by
          rw [e1]
          simp only [z]
          abel
        rw [hw, e2, hz0, hρ, add_zero]
      have hconc := hR u v (fun i p => w' (i, p)) (by
        intro i hi
        funext p
        simp only [v]
        rw [dif_neg (by omega)]
        rfl) hsum
      rw [← hconc]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
      rw [hYX i.1 i.2]
      congr 1
      by_cases hi : 0 < i.1
      · rw [dif_pos hi]
        simp only [v]
        rw [dif_pos (by omega)]
        congr 2
        exact Fin.ext (by simp; omega)
      · rw [dif_neg hi]
        have : i = 0 := Fin.ext (by simpa using hi)
        rw [this]
  obtain ⟨n, t, A, hA, hm⟩ := exists_atoms Y H hH hRY
  refine ⟨n, t, A, hA, fun p r => ?_, fun j hj1 hj2 => ?_⟩
  · rw [← hA₀]
    have h1 := hm 0 (Nat.zero_le _)
    simp only [pow_zero, one_smul] at h1
    rw [h1]
    rfl
  · rw [hm j hj2]
    exact if_neg (by omega)

end CrossMoments
