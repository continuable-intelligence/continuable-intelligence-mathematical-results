import CrossRank.Flags

/-! # The lower bound for the total rank -/

set_option autoImplicit false

namespace CrossRank

open Matrix Module
open scoped ComplexOrder

variable {q k : ℕ}

theorem rank_add_le' {m n : Type*} [Finite m] [Fintype n] (A B : Matrix m n ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have h : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_sum_le' {m n ι : Type*} [Finite m] [Fintype n] (s : Finset ι)
    (A : ι → Matrix m n ℂ) : (∑ l ∈ s, A l).rank ≤ ∑ l ∈ s, (A l).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rank_add_le' _ _).trans (Nat.add_le_add_left ih _)

theorem rank_sandwich_le {m n : Type*} [Fintype m] [Fintype n] (V : Matrix m n ℂ)
    (A : Matrix m m ℂ) : (Vᴴ * A * V).rank ≤ A.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem rank_sum_sandwich_le {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    (V : ι → Matrix m n ℂ) (A : ι → Matrix m m ℂ) :
    (∑ l, (V l)ᴴ * A l * V l).rank ≤ ∑ l, (A l).rank :=
  (rank_sum_le' _ _).trans (Finset.sum_le_sum fun _ _ => rank_sandwich_le _ _)

/-- A kernel vector of a sum of sandwiches is annihilated by every term. -/
theorem sandwich_kernel {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    (V : ι → Matrix m n ℂ) (A : ι → Matrix m m ℂ) (hA : ∀ l, (A l).PosSemidef) (f : n → ℂ)
    (hf : (∑ l, (V l)ᴴ * A l * V l) *ᵥ f = 0) (l : ι) : A l *ᵥ (V l *ᵥ f) = 0 := by
  have h1 : star f ⬝ᵥ ((∑ l, (V l)ᴴ * A l * V l) *ᵥ f) = 0 := by rw [hf, dotProduct_zero]
  have h3 := sum_mulVec_eq_zero Finset.univ _
    (fun l _ => (hA l).conjTranspose_mul_mul_same (V l)) f h1 l (Finset.mem_univ l)
  refine ((hA l).dotProduct_mulVec_zero_iff _).1 ?_
  have h4 : star f ⬝ᵥ (((V l)ᴴ * A l * V l) *ᵥ f) = 0 := by rw [h3, dotProduct_zero]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec] at h4
  exact h4

theorem sandwich_mulVec_eq_zero {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    (V : ι → Matrix m n ℂ) (A : ι → Matrix m m ℂ) (f : n → ℂ)
    (h : ∀ l, A l *ᵥ (V l *ᵥ f) = 0) : (∑ l, (V l)ᴴ * A l * V l) *ᵥ f = 0 := by
  rw [Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

theorem eval_onlyY (t : ℝ) (v : Fin k × Fin q → ℂ) : evalMat k q t 0 *ᵥ onlyY v = 0 := by
  funext p
  rw [eval_mulVec]
  simp [onlyY]

theorem eval_onlyX (r : ℝ) (v : Fin k × Fin q → ℂ) : evalMat k q 0 r *ᵥ onlyX v = 0 := by
  funext p
  rw [eval_mulVec]
  simp [onlyX]

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A subspace that contains the axis `Z`, is orthogonal to the axis `X` and lies in the span of
all columns. -/
theorem finrank_le_comap {X Z : Fin k → Fin q → E} {R K : Submodule ℂ E}
    (hXZ : ∀ i p j r, inner ℂ (X i p) (Z j r) = 0)
    (hRX : ∀ x ∈ axis X, ∀ y ∈ R, inner ℂ x y = 0) (hRZ : ∀ x ∈ axis Z, ∀ y ∈ R, inner ℂ x y = 0)
    (hK : ∀ x ∈ K, ∃ u ∈ axis X, ∃ v ∈ axis Z, ∃ w ∈ R, x = u + v + w) (hZ : axis Z ≤ K)
    (hX : ∀ u ∈ axis X, ∀ x ∈ K, inner ℂ u x = 0) :
    finrank ℂ K ≤ finrank ℂ (K.comap R.subtype) + finrank ℂ (axis Z) := by
  have h1 := Submodule.finrank_add_inf_finrank_orthogonal hZ
  have h2 : (axis Z)ᗮ ⊓ K ≤ (K.comap R.subtype).map R.subtype := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
    rw [Submodule.map_comap_subtype]
    refine Submodule.mem_inf.2 ⟨?_, hx2⟩
    obtain ⟨u, hu, v, hv, w, hw, rfl⟩ := hK x hx2
    have e1 := hX u hu _ hx2
    rw [inner_add_right, inner_add_right, axis_orthogonal hXZ hu hv, hRX u hu w hw, add_zero,
      add_zero] at e1
    have hu0 := inner_self_eq_zero.1 e1
    subst hu0
    have e2 := (Submodule.mem_orthogonal _ _).1 hx1 v hv
    rw [zero_add, inner_add_right, hRZ v hv w hw, add_zero] at e2
    have hv0 := inner_self_eq_zero.1 e2
    subst hv0
    rwa [add_zero, zero_add]
  have h3 := Submodule.finrank_mono h2
  rw [Submodule.finrank_map_subtype_eq] at h3
  omega

variable {S₀ : Matrix (Fin q) (Fin q) ℂ} {a b : ℕ → Matrix (Fin q) (Fin q) ℂ}
  {col : Mon k × Fin q → E}
  (hcol : ∀ s s', inner ℂ (col s) (col s') = momentMatrix k S₀ a b s s')
include hcol

omit [FiniteDimensional ℂ E] in
/-- The rank of a matrix whose kernel contains the kernel of the moment matrix. -/
theorem rank_add_finrank {H : Matrix (Mon k × Fin q) (Mon k × Fin q) ℂ}
    (hH : ∀ f, momentMatrix k S₀ a b *ᵥ f = 0 → H *ᵥ f = 0) :
    H.rank + finrank ℂ ((LinearMap.ker H.mulVecLin).map (comb col)) =
      (momentMatrix k S₀ a b).rank := by
  have h1 := H.mulVecLin.finrank_range_add_finrank_ker
  change H.rank + _ = _ at h1
  have h2 := (momentMatrix k S₀ a b).mulVecLin.finrank_range_add_finrank_ker
  change (momentMatrix k S₀ a b).rank + _ = _ at h2
  have h3 := finrank_map_add_inf_ker (comb col) (LinearMap.ker H.mulVecLin)
  have h4 : LinearMap.ker H.mulVecLin ⊓ LinearMap.ker (comb col) =
      LinearMap.ker (momentMatrix k S₀ a b).mulVecLin := by
    rw [ker_comb hcol]
    exact inf_eq_right.2 fun f hf => hH f hf
  rw [h4] at h3
  omega

omit [FiniteDimensional ℂ E] in
theorem mem_ker_of_comb {H : Matrix (Mon k × Fin q) (Mon k × Fin q) ℂ}
    (hH : ∀ f, momentMatrix k S₀ a b *ᵥ f = 0 → H *ᵥ f = 0) {f : Mon k × Fin q → ℂ}
    (hf : comb col f ∈ (LinearMap.ker H.mulVecLin).map (comb col)) : H *ᵥ f = 0 := by
  obtain ⟨g, hg, e⟩ := hf
  have h1 : H *ᵥ (f - g) = 0 := hH _ ((comb_eq_zero hcol _).1 (by rw [map_sub, e, sub_self]))
  have h2 : H *ᵥ g = 0 := hg
  rwa [Matrix.mulVec_sub, h2, sub_zero] at h1

omit hcol in
theorem mem_sup (f : Mon k × Fin q → ℂ) : ∃ u ∈ axis (colX col), ∃ v ∈ axis (colY col),
    ∃ w ∈ restSpace col, comb col f = u + v + w := by
  have h : comb col f ∈ axis (colX col) ⊔ axis (colY col) ⊔ restSpace col := by
    rw [← range_comb]
    exact ⟨f, rfl⟩
  obtain ⟨z, hz, w, hw, e⟩ := Submodule.mem_sup.1 h
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hz
  exact ⟨u, hu, v, hv, w, hw, e.symm⟩

/-- The lower bound. -/
theorem totalRank_ge {N : ℕ} (hN : HasTotalRank k S₀ a b N) :
    (momentMatrix k S₀ a b).rank + excess k S₀ a b ≤ N := by
  obtain ⟨n, m, t, A, r, B, hA, hB, h0, hm, rfl⟩ := hN
  have hdec := moment_decomposition h0 hm
  set HA := ∑ l, (evalMat k q (t l) 0)ᴴ * A l * evalMat k q (t l) 0 with hHA
  set HB := ∑ l, (evalMat k q 0 (r l))ᴴ * B l * evalMat k q 0 (r l) with hHB
  have hSA : HA.PosSemidef := Matrix.posSemidef_sum _ fun l _ => (hA l).conjTranspose_mul_mul_same _
  have hSB : HB.PosSemidef := Matrix.posSemidef_sum _ fun l _ => (hB l).conjTranspose_mul_mul_same _
  have hkill : ∀ f, momentMatrix k S₀ a b *ᵥ f = 0 → HA *ᵥ f = 0 ∧ HB *ᵥ f = 0 := by
    intro f hf
    have h1 : star f ⬝ᵥ (momentMatrix k S₀ a b *ᵥ f) = 0 := by rw [hf, dotProduct_zero]
    rw [hdec, Matrix.add_mulVec, dotProduct_add] at h1
    have h2 := (add_eq_zero_iff_of_nonneg (hSA.dotProduct_mulVec_nonneg f)
      (hSB.dotProduct_mulVec_nonneg f)).1 h1
    exact ⟨(hSA.dotProduct_mulVec_zero_iff f).1 h2.1, (hSB.dotProduct_mulVec_zero_iff f).1 h2.2⟩
  have hkA := fun f hf => (hkill f hf).1
  have hkB := fun f hf => (hkill f hf).2
  let KA : Submodule ℂ E := (LinearMap.ker HA.mulVecLin).map (comb col)
  let KB : Submodule ℂ E := (LinearMap.ker HB.mulVecLin).map (comb col)
  have hrA : HA.rank + finrank ℂ KA = _ := rank_add_finrank hcol hkA
  have hrB : HB.rank + finrank ℂ KB = _ := rank_add_finrank hcol hkB
  have hYA : ∀ v, HA *ᵥ onlyY v = 0 := fun v => sandwich_mulVec_eq_zero _ _ _ fun l => by
    rw [eval_onlyY, Matrix.mulVec_zero]
  have hXB : ∀ v, HB *ᵥ onlyX v = 0 := fun v => sandwich_mulVec_eq_zero _ _ _ fun l => by
    rw [eval_onlyX, Matrix.mulVec_zero]
  have hort : ∀ x ∈ KA, ∀ y ∈ KB, inner ℂ x y = 0 := by
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    have hf' : HA *ᵥ f = 0 := hf
    have hg' : HB *ᵥ g = 0 := hg
    rw [inner_comb hcol, hdec, Matrix.add_mulVec, hg', add_zero, Matrix.dotProduct_mulVec]
    have h1 : star f ᵥ* HA = 0 := by
      rw [← hSA.1.eq, ← Matrix.star_mulVec, hf', star_zero]
    rw [h1, zero_dotProduct]
  have hZA : axis (colY col) ≤ KA := by
    rw [← range_high]
    rintro _ ⟨v, rfl⟩
    exact ⟨onlyY v, hYA v, comb_onlyY col v⟩
  have hXB' : axis (colX col) ≤ KB := by
    rw [← range_high]
    rintro _ ⟨v, rfl⟩
    exact ⟨onlyX v, hXB v, comb_onlyX col v⟩
  have hort' : ∀ x ∈ KA, ∀ y ∈ KB, inner ℂ y x = 0 := fun x hx y hy => by
    rw [← inner_conj_symm, hort x hx y hy, map_zero]
  have hdA := finrank_le_comap (K := KA) (colX_colY hcol) (axisX_rest hcol) (axisY_rest hcol)
    (by rintro _ ⟨f, -, rfl⟩; exact mem_sup (col := col) f) hZA
    (fun u hu x hx => hort' x hx u (hXB' hu))
  have hdB := finrank_le_comap (K := KB) (colY_colX hcol) (axisY_rest hcol) (axisX_rest hcol)
    (by
      rintro _ ⟨f, -, rfl⟩
      obtain ⟨u, hu, v, hv, w, hw, e⟩ := mem_sup (col := col) f
      exact ⟨v, hv, u, hu, w, hw, by rw [e, add_comm u v]⟩) hXB'
    (fun u hu x hx => hort u (hZA hu) x hx)
  have hhA : ∀ g : Fin k × Fin q → ℂ, lineSum (colOne col) (colX col) g ∈ KA →
      high (colX col) g = 0 := by
    intro g hg
    by_cases hk : 0 < k
    · rw [← comb_polyX] at hg
      have h1 := mem_ker_of_comb hcol hkA hg
      have h2 : polyX g + onlyY 0 = polyX g := by
        funext ⟨s, p⟩
        rcases s with _ | _ | _ <;> simp [onlyY]
      have h3 : HA *ᵥ mulX (polyX g) = 0 := sandwich_mulVec_eq_zero _ _ _ fun l => by
        rw [eval_mulX hk _ _ (fun i p hi => by rw [← h2]; exact topX g 0 i p hi),
          Matrix.mulVec_smul, sandwich_kernel _ A hA _ h1 l, smul_zero]
      rw [← h2, mulX_poly] at h3
      rw [← comb_onlyX, comb_eq_zero hcol, hdec, Matrix.add_mulVec, h3, hXB, add_zero]
    · rw [high_apply]
      exact Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
  have hhB : ∀ g : Fin k × Fin q → ℂ, lineSum (colOne col) (colY col) g ∈ KB →
      high (colY col) g = 0 := by
    intro g hg
    by_cases hk : 0 < k
    · rw [← comb_polyY] at hg
      have h1 := mem_ker_of_comb hcol hkB hg
      have h2 : polyY g + onlyX 0 = polyY g := by
        funext ⟨s, p⟩
        rcases s with _ | _ | _ <;> simp [onlyX]
      have h3 : HB *ᵥ mulY (polyY g) = 0 := sandwich_mulVec_eq_zero _ _ _ fun l => by
        rw [eval_mulY hk _ _ (fun i p hi => by rw [← h2]; exact topY g 0 i p hi),
          Matrix.mulVec_smul, sandwich_kernel _ B hB _ h1 l, smul_zero]
      rw [← h2, mulY_poly] at h3
      rw [← comb_onlyY, comb_eq_zero hcol, hdec, Matrix.add_mulVec, h3, hYA, add_zero]
    · rw [high_apply]
      exact Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
  have hcA : KA.comap (restSpace col).subtype ⊓ flagN col a ≤ flagL col a := by
    rintro x ⟨hx, g, hg, rfl⟩
    refine ⟨g, ⟨hg, ?_⟩, rfl⟩
    obtain ⟨z, hz, e⟩ := lineSum_split (rest_split col) (fun _ _ _ => hcol _ _)
      (fun _ _ _ _ => hcol _ _) hg
    exact (core_mulVec_eq_zero (fun _ _ _ _ => hcol _ _) g).2
      (hhA g (by rw [e]; exact KA.add_mem (hZA hz) hx))
  have hcB : KB.comap (restSpace col).subtype ⊓ flagN col b ≤ flagL col b := by
    rintro x ⟨hx, g, hg, rfl⟩
    refine ⟨g, ⟨hg, ?_⟩, rfl⟩
    obtain ⟨z, hz, e⟩ := lineSum_split (rest_split' col) (fun _ _ _ => hcol _ _)
      (fun _ _ _ _ => hcol _ _) hg
    exact (core_mulVec_eq_zero (fun _ _ _ _ => hcol _ _) g).2
      (hhB g (by rw [e]; exact KB.add_mem (hXB' hz) hx))
  have hfin := finrank_pair_le (K := KA.comap (restSpace col).subtype)
    (W := KB.comap (restSpace col).subtype) (flagL_le col a) (flagL_le col b)
    (fun x hx => (Submodule.mem_orthogonal _ _).2 fun y hy => hort' _ hx _ hy) hcA hcB
  have hA' : HA.rank ≤ ∑ l, (A l).rank := rank_sum_sandwich_le _ _
  have hB' : HB.rank ≤ ∑ l, (B l).rank := rank_sum_sandwich_le _ _
  have hM := rank_moment hcol
  rw [excess_eq hcol]
  omega

end

end CrossRank
