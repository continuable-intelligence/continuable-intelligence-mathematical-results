import RotaBinary.MixedGeneral
import RotaBinary.Occupation

/-!
# The mixed-plane case: orientation and transport

* The coordinates of a frame in the pivot row ordered by α are N *ᵥ v with N = M⁻¹,
  M = colMat (A 0 ∘ α): span (A 0 (α 0), A 0 (α 1)) is the set of vectors with coordinates 2, 3
  zero (mem_span01_iff), span (A 0 (α 2), A 0 (α 3)) the set with coordinates 0, 1 zero
  (mem_span23_of), and N keeps edges and independence (mem_span_of_mulVec, li_mulVec).
* r2'_three_of_mixed_oriented: a vector of row 1 and a vector of row 2 on the edge
  (A 0 (α 0), A 0 (α 1)), the first not A 0 (α 0), the second not A 0 (α 1), and no shared plane:
  the hypotheses of yMX_general hold in these coordinates (each failure would be a shared plane),
  and r2'_three_of_flat with flatX_mixed gives the placement.
* **r2'_three_of_mixed**: every frame of three bases with a mixed plane and no shared
  plane has a placement with independent column normals. The orientation of the edge fails in both
  directions only at a common endpoint, which MixedPlane excludes.

## decide sites

Inequalities of fixed indices of Fin 3 and Fin 4 only.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

section Transport

variable {M N : Matrix (Fin 4) (Fin 4) (ZMod 2)} {a : Fin 4 → Fin 4 → ZMod 2}

theorem mulVec_back (hMN : M * N = 1) (v : Fin 4 → ZMod 2) : M *ᵥ (N *ᵥ v) = v := by
  rw [mulVec_mulVec, hMN, one_mulVec]

theorem coord23_of_mem (hNa : ∀ k, N *ᵥ a k = Pi.single k 1) {v : Fin 4 → ZMod 2}
    (h : v ∈ Submodule.span (ZMod 2) {a 0, a 1}) : (N *ᵥ v) 2 = 0 ∧ (N *ᵥ v) 3 = 0 := by
  obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 h
  rw [mulVec_add, mulVec_smul, mulVec_smul, hNa 0, hNa 1]
  constructor <;> simp

theorem mem_span01_of (hMN : M * N = 1) (hMa : ∀ k, M *ᵥ Pi.single k 1 = a k)
    {v : Fin 4 → ZMod 2} (h2 : (N *ᵥ v) 2 = 0) (h3 : (N *ᵥ v) 3 = 0) :
    v ∈ Submodule.span (ZMod 2) {a 0, a 1} := by
  refine Submodule.mem_span_pair.2 ⟨(N *ᵥ v) 0, (N *ᵥ v) 1, ?_⟩
  have hx : N *ᵥ v = (N *ᵥ v) 0 • Pi.single 0 1 + (N *ᵥ v) 1 • Pi.single 1 1 := by
    funext r
    fin_cases r <;> simp [h2, h3]
  have h := congrArg (M *ᵥ ·) hx
  simp only [mulVec_back hMN, mulVec_add, mulVec_smul, hMa] at h
  exact h.symm

theorem mem_span23_of (hMN : M * N = 1) (hMa : ∀ k, M *ᵥ Pi.single k 1 = a k)
    {v : Fin 4 → ZMod 2} (h0 : (N *ᵥ v) 0 = 0) (h1 : (N *ᵥ v) 1 = 0) :
    v ∈ Submodule.span (ZMod 2) {a 2, a 3} := by
  refine Submodule.mem_span_pair.2 ⟨(N *ᵥ v) 2, (N *ᵥ v) 3, ?_⟩
  have hx : N *ᵥ v = (N *ᵥ v) 2 • Pi.single 2 1 + (N *ᵥ v) 3 • Pi.single 3 1 := by
    funext r
    fin_cases r <;> simp [h0, h1]
  have h := congrArg (M *ᵥ ·) hx
  simp only [mulVec_back hMN, mulVec_add, mulVec_smul, hMa] at h
  exact h.symm

theorem mem_span_of_mulVec (hMN : M * N = 1) {u v w : Fin 4 → ZMod 2}
    (h : N *ᵥ u ∈ Submodule.span (ZMod 2) {N *ᵥ v, N *ᵥ w}) :
    u ∈ Submodule.span (ZMod 2) {v, w} := by
  obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 h
  refine Submodule.mem_span_pair.2 ⟨s, t, ?_⟩
  have h' := congrArg (M *ᵥ ·) hst
  simp only [mulVec_add, mulVec_smul, mulVec_back hMN] at h'
  exact h'

theorem li_mulVec (hMN : M * N = 1) {f : Fin 4 → Fin 4 → ZMod 2}
    (hf : LinearIndependent (ZMod 2) f) : LinearIndependent (ZMod 2) (fun k => N *ᵥ f k) := by
  have hinj : Function.Injective (Matrix.mulVecLin N) := by
    intro u v h
    have h' := congrArg (M *ᵥ ·) h
    simpa [Matrix.mulVecLin_apply, mulVec_back hMN] using h'
  exact hf.map' (Matrix.mulVecLin N) (LinearMap.ker_eq_bot.2 hinj)

end Transport

/-- Two vectors of row s on an edge of row r give a shared plane. -/
theorem sharedPlane_of (A : Fin 3 → Fin 4 → Fin 4 → ZMod 2) (r s : Fin 3) (hrs : r ≠ s)
    (p q : Fin 4) (hpq : p ≠ q) (u v : Fin 4) (huv : u ≠ v)
    (hu : A s u ∈ Submodule.span (ZMod 2) {A r p, A r q})
    (hv : A s v ∈ Submodule.span (ZMod 2) {A r p, A r q}) : SharedPlane A := by
  obtain ⟨α, ha0, ha1⟩ := exists_perm_zero_one p q hpq
  obtain ⟨β, hb0, hb1⟩ := exists_perm_zero_one u v huv
  exact ⟨r, s, hrs, α, β, by rw [hb0, ha0, ha1]; exact hu, by rw [hb1, ha0, ha1]; exact hv⟩

/-- The mixed-plane case with the pivot edge oriented. -/
theorem r2'_three_of_mixed_oriented (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (hS : ¬ SharedPlane A) (α : Equiv.Perm (Fin 4))
    (m m' : Fin 4) (h1 : A 1 m ∈ Submodule.span (ZMod 2) {A 0 (α 0), A 0 (α 1)})
    (h2 : A 2 m' ∈ Submodule.span (ZMod 2) {A 0 (α 0), A 0 (α 1)})
    (hn1 : A 1 m ≠ A 0 (α 0)) (hn2 : A 2 m' ≠ A 0 (α 1)) :
    ∃ σ : Fin 3 → Equiv.Perm (Fin (3 + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  set M := colMat fun k => A 0 (α k) with hMdef
  have hM : M.det ≠ 0 := det_colMat_ne_zero ((hA 0).comp α α.injective)
  have hNM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hM)
  have hMN : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hM)
  have hMa : ∀ k, M *ᵥ Pi.single k 1 = A 0 (α k) := fun k => colMat_mulVec_single _ k
  have hNa : ∀ k, M⁻¹ *ᵥ A 0 (α k) = Pi.single k 1 := by
    intro k
    rw [← hMa k, mulVec_mulVec, hNM, one_mulVec]
  set β : Equiv.Perm (Fin 4) := Equiv.swap 0 m with hβ
  set γ : Equiv.Perm (Fin 4) := Equiv.swap 0 m' with hγ
  have hβ0 : β 0 = m := Equiv.swap_apply_left 0 m
  have hγ0 : γ 0 = m' := Equiv.swap_apply_left 0 m'
  set B : Fin 4 → Fin 4 → ZMod 2 := fun k => M⁻¹ *ᵥ A 1 (β k) with hBdef
  set C : Fin 4 → Fin 4 → ZMod 2 := fun k => M⁻¹ *ᵥ A 2 (γ k) with hCdef
  have hB0 : B 0 2 = 0 ∧ B 0 3 = 0 := by
    change (M⁻¹ *ᵥ A 1 (β 0)) 2 = 0 ∧ (M⁻¹ *ᵥ A 1 (β 0)) 3 = 0
    rw [hβ0]
    exact coord23_of_mem (a := fun k => A 0 (α k)) hNa h1
  have hC0 : C 0 2 = 0 ∧ C 0 3 = 0 := by
    change (M⁻¹ *ᵥ A 2 (γ 0)) 2 = 0 ∧ (M⁻¹ *ᵥ A 2 (γ 0)) 3 = 0
    rw [hγ0]
    exact coord23_of_mem (a := fun k => A 0 (α k)) hNa h2
  have hα01 : α 0 ≠ α 1 := α.injective.ne (by decide)
  have hα23 : α 2 ≠ α 3 := α.injective.ne (by decide)
  have hBoff : ∀ i : Fin 3, ¬ (B i.succ 2 = 0 ∧ B i.succ 3 = 0) := by
    rintro i ⟨e2, e3⟩
    have hne : m ≠ β i.succ := by
      intro h
      exact Fin.succ_ne_zero i (β.injective (h.symm.trans hβ0.symm))
    exact hS (sharedPlane_of A 0 1 (by decide) (α 0) (α 1) hα01 m (β i.succ) hne h1
      (mem_span01_of (a := fun k => A 0 (α k)) hMN hMa e2 e3))
  have hCoff : ∀ i : Fin 3, ¬ (C i.succ 2 = 0 ∧ C i.succ 3 = 0) := by
    rintro i ⟨e2, e3⟩
    have hne : m' ≠ γ i.succ := by
      intro h
      exact Fin.succ_ne_zero i (γ.injective (h.symm.trans hγ0.symm))
    exact hS (sharedPlane_of A 0 2 (by decide) (α 0) (α 1) hα01 m' (γ i.succ) hne h2
      (mem_span01_of (a := fun k => A 0 (α k)) hMN hMa e2 e3))
  have hBz : ∀ i j : Fin 3, i ≠ j → ¬ (PZ (B i.succ) ∧ PZ (B j.succ)) := by
    rintro i j hij ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩
    exact hS (sharedPlane_of A 0 1 (by decide) (α 2) (α 3) hα23 (β i.succ) (β j.succ)
      (β.injective.ne ((Fin.succ_injective _).ne hij))
      (mem_span23_of (a := fun k => A 0 (α k)) hMN hMa a0 a1)
      (mem_span23_of (a := fun k => A 0 (α k)) hMN hMa b0 b1))
  have hCz : ∀ i j : Fin 3, i ≠ j → ¬ (PZ (C i.succ) ∧ PZ (C j.succ)) := by
    rintro i j hij ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩
    exact hS (sharedPlane_of A 0 2 (by decide) (α 2) (α 3) hα23 (γ i.succ) (γ j.succ)
      (γ.injective.ne ((Fin.succ_injective _).ne hij))
      (mem_span23_of (a := fun k => A 0 (α k)) hMN hMa a0 a1)
      (mem_span23_of (a := fun k => A 0 (α k)) hMN hMa b0 b1))
  have hBC : NoTwo (fun i => B i.succ) (fun i => C i.succ) := by
    rintro i j k l hij hkl ⟨hk, hl⟩
    exact hS (sharedPlane_of A 1 2 (by decide) (β i.succ) (β j.succ)
      (β.injective.ne ((Fin.succ_injective _).ne hij)) (γ k.succ) (γ l.succ)
      (γ.injective.ne ((Fin.succ_injective _).ne hkl)) (mem_span_of_mulVec hMN hk)
      (mem_span_of_mulVec hMN hl))
  have hCB : NoTwo (fun i => C i.succ) (fun i => B i.succ) := by
    rintro i j k l hij hkl ⟨hk, hl⟩
    exact hS (sharedPlane_of A 2 1 (by decide) (γ i.succ) (γ j.succ)
      (γ.injective.ne ((Fin.succ_injective _).ne hij)) (β k.succ) (β l.succ)
      (β.injective.ne ((Fin.succ_injective _).ne hkl)) (mem_span_of_mulVec hMN hk)
      (mem_span_of_mulVec hMN hl))
  have hBli : LinearIndependent (ZMod 2) B := li_mulVec hMN ((hA 1).comp β β.injective)
  have hCli : LinearIndependent (ZMod 2) C := li_mulVec hMN ((hA 2).comp γ γ.injective)
  obtain ⟨β', γ', hb0, hg1, hX, hY⟩ := yMX_general B C hBli hCli hB0.1 hB0.2 hC0.1 hC0.2 hBoff
    hCoff hBz hCz hBC hCB
  obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 h1
  obtain ⟨s', t', hst'⟩ := Submodule.mem_span_pair.1 h2
  have hBe : B 0 = s • Pi.single 0 1 + t • Pi.single 1 1 := by
    change M⁻¹ *ᵥ A 1 (β 0) = _
    rw [hβ0, ← hst, mulVec_add, mulVec_smul, mulVec_smul, hNa 0, hNa 1]
  have hCe : C 0 = s' • Pi.single 0 1 + t' • Pi.single 1 1 := by
    change M⁻¹ *ᵥ A 2 (γ 0) = _
    rw [hγ0, ← hst', mulVec_add, mulVec_smul, mulVec_smul, hNa 0, hNa 1]
  have hb1 : B 0 1 ≠ 0 := by
    intro h0
    have ht : t = 0 := by
      have e : B 0 1 = t := by
        rw [hBe]
        simp
      rw [← e]
      exact h0
    rcases zmod_two_cases s with hs | hs
    · apply (hA 1).ne_zero m
      rw [← hst, hs, ht]
      simp
    · apply hn1
      rw [← hst, hs, ht]
      simp
  have hc0 : C 0 0 ≠ 0 := by
    intro h0
    have hs : s' = 0 := by
      have e : C 0 0 = s' := by
        rw [hCe]
        simp
      rw [← e]
      exact h0
    rcases zmod_two_cases t' with ht | ht
    · apply (hA 2).ne_zero m'
      rw [← hst', hs, ht]
      simp
    · apply hn2
      rw [← hst', hs, ht]
      simp
  have e1 : ∀ k, flatCoord A α 1 ((β * β') k) = B (β' k) := fun k => rfl
  have e2 : ∀ k, flatCoord A α 2 ((γ * γ') k) = C (γ' k) := fun k => rfl
  refine r2'_three_of_flat A hA α (β * β') (γ * γ') ?_ ?_ ?_ ?_
  · rw [e1 0, e2 0, hb0]
    unfold minor2
    rw [hB0.1, hB0.2]
    ring
  · rw [e1 1, e2 1, hg1]
    unfold minor2
    rw [hC0.1, hC0.2]
    ring
  · rw [e1 0, e1 1, e2 0, e2 1, hb0, hg1,
      flatX_mixed (B 0) (C 0) (B (β' 1)) (C (γ' 0)) hB0.1 hB0.2 hC0.1 hC0.2]
    exact mul_ne_zero (mul_ne_zero hb1 hc0) hX
  · rw [e1 2, e2 2, e1 3, e2 3]
    exact hY

/-- **Mixed plane.** Every frame of three bases with a mixed plane and no shared plane has a
placement with independent column normals. -/
theorem r2'_three_of_mixed (A : Fin 3 → Fin (3 + 1) → Fin (3 + 1) → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (hS : ¬ SharedPlane A) (hM : MixedPlane A) :
    ∃ σ : Fin 3 → Equiv.Perm (Fin (3 + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨i, k, l, hkl, j, j', m, m', hji, hj'i, hjj', h1, h2, hdeg⟩ := hM
  obtain ⟨π, hπ0, hπ1⟩ := exists_perm3_zero_one i j (Ne.symm hji)
  have hπ2 : π 2 = j' := by
    refine fin3_eq_of_ne i j j' (π 2) hji hj'i hjj' ?_ ?_
    · intro h
      exact absurd (π.injective (h.trans hπ0.symm)) (by decide)
    · intro h
      exact absurd (π.injective (h.trans hπ1.symm)) (by decide)
  apply r2'_three_of_flat_rows A π
  have hA' : ∀ r, LinearIndependent (ZMod 2) ((fun r => A (π r)) r) := fun r => hA (π r)
  have hS' : ¬ SharedPlane (fun r => A (π r)) := by
    rintro ⟨r, s, hrs, a, b, e1, e2⟩
    exact hS ⟨π r, π s, π.injective.ne hrs, a, b, e1, e2⟩
  have h1' : A (π 1) m ∈ Submodule.span (ZMod 2) {A (π 0) k, A (π 0) l} := by
    rw [hπ0, hπ1]
    exact h1
  have h2' : A (π 2) m' ∈ Submodule.span (ZMod 2) {A (π 0) k, A (π 0) l} := by
    rw [hπ0, hπ2]
    exact h2
  have hdeg' : ¬ (A (π 1) m = A (π 2) m' ∧ (A (π 1) m = A (π 0) k ∨ A (π 1) m = A (π 0) l)) := by
    rw [hπ0, hπ1, hπ2]
    exact hdeg
  have hne : A (π 0) k ≠ A (π 0) l := (hA (π 0)).injective.ne hkl
  rcases em (A (π 1) m = A (π 0) k ∨ A (π 2) m' = A (π 0) l) with hc | hc
  · obtain ⟨α, ha0, ha1⟩ := exists_perm_zero_one l k hkl.symm
    have hc' : A (π 1) m ≠ A (π 0) l ∧ A (π 2) m' ≠ A (π 0) k := by
      rcases hc with h | h
      · exact ⟨fun h' => hne (h.symm.trans h'), fun h' => hdeg' ⟨h.trans h'.symm, Or.inl h⟩⟩
      · exact ⟨fun h' => hdeg' ⟨h'.trans h.symm, Or.inr h'⟩, fun h' => hne (h'.symm.trans h)⟩
    refine r2'_three_of_mixed_oriented (fun r => A (π r)) hA' hS' α m m' ?_ ?_ ?_ ?_
    · rw [ha0, ha1, Set.pair_comm]
      exact h1'
    · rw [ha0, ha1, Set.pair_comm]
      exact h2'
    · rw [ha0]
      exact hc'.1
    · rw [ha1]
      exact hc'.2
  · obtain ⟨α, ha0, ha1⟩ := exists_perm_zero_one k l hkl
    refine r2'_three_of_mixed_oriented (fun r => A (π r)) hA' hS' α m m' ?_ ?_ ?_ ?_
    · rw [ha0, ha1]
      exact h1'
    · rw [ha0, ha1]
      exact h2'
    · rw [ha0]
      exact fun h => hc (Or.inl h)
    · rw [ha1]
      exact fun h => hc (Or.inr h)

end RotaBinary
