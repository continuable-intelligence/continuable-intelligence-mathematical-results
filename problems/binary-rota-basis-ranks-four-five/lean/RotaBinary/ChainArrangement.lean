import RotaBinary.ConstantRowsArrangement

/-!
# Chains of consecutive forms and the last free row

Let `Φ` be an invertible matrix over `𝔽₂` with rows `φ 0, …, φ n`, indexed cyclically, and let the
rows of a frame other than `i0` be placed so that column `c` is independent and lies in the
kernels of `φ c` and `φ (c + 1)`. Then every basis `C` as row `i0` completes the placement to
one with independent column normals. With `P = Φ C` the support cycle law gives `f` with
`P c (f c) = 1` for every `c` and `P (s0 + 1) (f s0) = 0`; column `c` together with `C (f c)`
lies in the kernel of `φ (c + 1) + P (c + 1) (f c) • φ c`, so the `Φ`-coordinates `w` of a
vector in all spans obey `w (c + 1) = P (c + 1) (f c) * w c` and vanish from `s0 + 1` onwards.

For two invertible matrices `M, M'` the same law gives a pair of bijections whose minors on the
coordinate pairs `(c, c + 1)` all equal one: `f'` from the support cycle law of `M'`; the
cyclic bidiagonal matrix with rows `x c • e*_c + e*_{c+1}`, `x c = M' (c + 1) (f' c)`, is
invertible since some `x c` vanishes; `f` is a support permutation of its product with `M`.

* **`exists_columnNormal_of_chain`**: the chain law.
* **`bidiag_det_ne_zero`**: the cyclic bidiagonal matrix with one zero on the diagonal.
* **`exists_perm_pair_band_minor`**: the pair law for the minors on consecutive coordinates.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- **Chain law.** If the rows other than `i0` are placed by `σ0` so that every column is
independent and lies in the kernels of the rows `c` and `c + 1` of an invertible `Φ`, every
basis as row `i0` completes the placement to one with independent column normals. -/
theorem exists_columnNormal_of_chain {n : ℕ}
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (i0 : Fin n)
    (σ0 : Fin n → Equiv.Perm (Fin (n + 1)))
    (Φ : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) (hΦ : Φ.det ≠ 0)
    (hker : ∀ c i, i ≠ i0 →
      (Φ *ᵥ A i (σ0 i c)) c = 0 ∧ (Φ *ᵥ A i (σ0 i c)) (c + 1) = 0)
    (hind : ∀ c, LinearIndependent (ZMod 2) fun i : {i // i ≠ i0} => A i.1 (σ0 i.1 c))
    (hA0 : LinearIndependent (ZMod 2) (A i0)) :
    ∃ σ : Fin n → Equiv.Perm (Fin (n + 1)), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  classical
  have hn : 1 ≤ n := Fin.pos i0
  have hP : (Φ * colMat (A i0)).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hΦ (det_colMat_ne_zero hA0)
  obtain ⟨f, hf1, s0, hs0⟩ := exists_perm_ones_shift_zero hn _ hP
  have hPe : ∀ s t, (Φ * colMat (A i0)) s t = (Φ *ᵥ A i0 t) s := fun s t => by
    simp only [Matrix.mul_apply, colMat, of_apply, mulVec, dotProduct]
  have hf : ∀ c, (Φ *ᵥ A i0 (f c)) c = 1 := fun c => by
    rw [← hPe]
    exact hf1 c
  set σ : Fin n → Equiv.Perm (Fin (n + 1)) := fun i => if i = i0 then f else σ0 i with hσdef
  have hσ0 : σ i0 = f := by simp only [hσdef, if_pos rfl]
  have hσi : ∀ i, i ≠ i0 → σ i = σ0 i := fun i hi => by simp only [hσdef, if_neg hi]
  have hmv : ∀ (c : Fin (n + 1)) (l : Fin n → ZMod 2) (v : Fin n → Fin (n + 1) → ZMod 2),
      (Φ *ᵥ ∑ i, l i • v i) c = ∑ i, l i * (Φ *ᵥ v i) c := fun c l v => by
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨σ, (linearIndependent_columnNormal_iff A σ).2 ⟨fun c => ?_, fun z hz => ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro l hl
    have hl0 : l i0 = 0 := by
      have h : (Φ *ᵥ ∑ i, l i • A i (σ i c)) c = (Φ *ᵥ 0) c := by rw [hl]
      rw [hmv c l (fun i => A i (σ i c)), Matrix.mulVec_zero, Pi.zero_apply,
        Finset.sum_eq_single i0 (fun j _ hj => by rw [hσi j hj, (hker c j hj).1, mul_zero])
          (fun h => absurd (Finset.mem_univ i0) h), hσ0, hf, mul_one] at h
      exact h
    have hsub : ∑ i : {i // i ≠ i0}, l i.1 • A i.1 (σ0 i.1 c) = 0 := by
      have h1 : ∑ i ∈ univ.erase i0, l i • A i (σ i c) = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hl0, zero_smul, zero_add] at hl
        exact hl
      rw [Finset.sum_subtype (univ.erase i0) (p := fun i => i ≠ i0) (F := inferInstance)
        (fun x => by simp)] at h1
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
      rw [hσi i.1 i.2]
    have h2 := (Fintype.linearIndependent_iff.1 (hind c)) (fun i => l i.1) hsub
    intro i
    by_cases hi : i = i0
    · rw [hi]
      exact hl0
    · exact h2 ⟨i, hi⟩
  · set ν : Fin (n + 1) → (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := fun c =>
      (LinearMap.proj (c + 1)).comp (Matrix.mulVecLin Φ) +
        (Φ *ᵥ A i0 (f c)) (c + 1) • (LinearMap.proj c).comp (Matrix.mulVecLin Φ) with hνdef
    have hν : ∀ c v, ν c v = (Φ *ᵥ v) (c + 1) + (Φ *ᵥ A i0 (f c)) (c + 1) * (Φ *ᵥ v) c :=
      fun c v => by
        simp only [hνdef, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          LinearMap.proj_apply, Matrix.mulVecLin_apply, smul_eq_mul]
    have hkerν : ∀ c, Submodule.span (ZMod 2) (Set.range fun i => A i (σ i c)) ≤
        LinearMap.ker (ν c) := fun c => by
      refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
      rw [SetLike.mem_coe, LinearMap.mem_ker, hν]
      by_cases hi : i = i0
      · rw [hi, hσ0, hf, mul_one]
        exact CharTwo.add_self_eq_zero _
      · rw [hσi i hi, (hker c i hi).1, (hker c i hi).2, mul_zero, add_zero]
    have hw : ∀ c, (Φ *ᵥ z) (c + 1) = (Φ *ᵥ A i0 (f c)) (c + 1) * (Φ *ᵥ z) c := fun c => by
      have h := LinearMap.mem_ker.1 (hkerν c (hz c))
      rw [hν] at h
      exact (CharTwo.neg_eq _).symm.trans (neg_eq_of_add_eq_zero_right h)
    have hall : ∀ k : Fin (n + 1), (Φ *ᵥ z) (s0 + 1 + k) = 0 := by
      intro k
      induction k using Fin.induction with
      | zero =>
        rw [add_zero, hw, ← hPe, hs0, zero_mul]
      | succ k ih =>
        rw [← Fin.coeSucc_eq_succ, ← add_assoc, hw, ih, mul_zero]
    have hw0 : Φ *ᵥ z = 0 := by
      funext t
      have h := hall (t - (s0 + 1))
      have e : s0 + 1 + (t - (s0 + 1)) = t := by abel
      rwa [e] at h
    exact Matrix.eq_zero_of_mulVec_eq_zero hΦ hw0

/-- The cyclic bidiagonal matrix with rows `x c • e*_c + e*_{c+1}`. -/
def bidiag {n : ℕ} (x : Fin (n + 1) → ZMod 2) : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
  Matrix.of fun s t => (if t = s then x s else 0) + if t = s + 1 then 1 else 0

/-- Row `s` of `bidiag x` applied to a vector. -/
theorem bidiag_mulVec {n : ℕ} (x w : Fin (n + 1) → ZMod 2) (s : Fin (n + 1)) :
    (bidiag x *ᵥ w) s = x s * w s + w (s + 1) := by
  simp only [bidiag, mulVec, dotProduct, of_apply, add_mul, Finset.sum_add_distrib, ite_mul,
    zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Entry `(s, t)` of `bidiag x * M`. -/
theorem bidiag_mul_apply {n : ℕ} (x : Fin (n + 1) → ZMod 2)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) (s t : Fin (n + 1)) :
    (bidiag x * M) s t = x s * M s t + M (s + 1) t := by
  simp only [bidiag, Matrix.mul_apply, of_apply, add_mul, Finset.sum_add_distrib, ite_mul,
    zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- A vector killed by `bidiag x` with `x s1 = 0` vanishes: its coordinates obey
`w (s + 1) = x s * w s` and vanish from `s1 + 1` onwards. -/
theorem eq_zero_of_bidiag_mulVec {n : ℕ} (x : Fin (n + 1) → ZMod 2) (s1 : Fin (n + 1))
    (hx : x s1 = 0) (w : Fin (n + 1) → ZMod 2) (hw : bidiag x *ᵥ w = 0) : w = 0 := by
  have hstep : ∀ s, w (s + 1) = x s * w s := fun s => by
    have h := congrFun hw s
    rw [bidiag_mulVec, Pi.zero_apply, add_comm] at h
    exact (CharTwo.neg_eq _).symm.trans (neg_eq_of_add_eq_zero_right h)
  have hall : ∀ k : Fin (n + 1), w (s1 + 1 + k) = 0 := by
    intro k
    induction k using Fin.induction with
    | zero => rw [add_zero, hstep, hx, zero_mul]
    | succ k ih => rw [← Fin.coeSucc_eq_succ, ← add_assoc, hstep, ih, mul_zero]
  funext t
  have h := hall (t - (s1 + 1))
  have e : s1 + 1 + (t - (s1 + 1)) = t := by abel
  rwa [e] at h

/-- **Cyclic bidiagonal law.** `bidiag x` is invertible as soon as one `x s1` vanishes. -/
theorem bidiag_det_ne_zero {n : ℕ} (x : Fin (n + 1) → ZMod 2) (s1 : Fin (n + 1))
    (hx : x s1 = 0) : (bidiag x).det ≠ 0 := fun h => by
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  exact hw0 (eq_zero_of_bidiag_mulVec x s1 hx w hw)

/-- **Pair law.** For invertible `M, M'` over `𝔽₂` of order at least two there are bijections
`f, f'` with `M' s (f' s) = 1` for every `s`, `M' (s + 1) (f' s) = 0` for some `s`, and the
minor of the columns `M (f s)`, `M' (f' s)` on the rows `s, s + 1` equal to one for every `s`. -/
theorem exists_perm_pair_band_minor {n : ℕ} (hn : 1 ≤ n)
    (M M' : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) (hM : M.det ≠ 0) (hM' : M'.det ≠ 0) :
    ∃ f f' : Equiv.Perm (Fin (n + 1)), (∀ s, M' s (f' s) = 1) ∧ (∃ s, M' (s + 1) (f' s) = 0) ∧
      ∀ s, M s (f s) * M' (s + 1) (f' s) + M (s + 1) (f s) * M' s (f' s) = 1 := by
  obtain ⟨f', hf'1, s1, hs1⟩ := exists_perm_ones_shift_zero hn M' hM'
  have hP : (bidiag (fun s => M' (s + 1) (f' s)) * M).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (bidiag_det_ne_zero _ s1 hs1) hM
  obtain ⟨f, hf1, -⟩ := exists_perm_ones_shift_zero hn _ hP
  refine ⟨f, f', hf'1, ⟨s1, hs1⟩, fun s => ?_⟩
  have h := hf1 s
  rw [bidiag_mul_apply] at h
  rw [hf'1 s, mul_one, mul_comm]
  exact h

end RotaBinary
