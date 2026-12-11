import TreeCoverDegeneracy.Basic
import TreeCoverDegeneracy.Family

/-!
# From the family to a matrix with the Strong Arnold Property
-/

set_option autoImplicit false

namespace GraphNullity

open Finset Matrix Filter Topology

section Arnold

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- A matrix is generic in an order when the zeros of each column that do not come later select
independent columns. Such a matrix has the Strong Arnold Property. -/
theorem strongArnold_of_rank {A : Matrix V V ℝ} (ρ : V → ℕ)
    (h : ∀ (j : V) (x : V → ℝ), (∀ i, x i ≠ 0 → i ≠ j ∧ ρ i ≤ ρ j ∧ A i j = 0) →
      A *ᵥ x = 0 → x = 0) : StrongArnold A := by
  intro X hX hAX hI hmul
  by_contra hne
  let s : Finset V := univ.filter fun j => ∃ i, X i j ≠ 0
  have hs : s.Nonempty := by
    by_contra hemp
    refine hne (Matrix.ext fun i j => ?_)
    by_contra hij
    exact hemp ⟨j, by simpa [s] using ⟨i, hij⟩⟩
  obtain ⟨j, hj, hmax⟩ := exists_max_image s ρ hs
  have hz : (fun i => X i j) = 0 := by
    refine h j _ (fun i hij => ⟨?_, hmax i ?_, ?_⟩) ?_
    · rintro rfl
      exact hij (hI i)
    · refine mem_filter.2 ⟨mem_univ _, j, ?_⟩
      rw [hX.apply]
      exact hij
    · exact (mul_eq_zero.1 (hAX i j)).resolve_right hij
    · funext i
      exact congrFun (congrFun hmul i) j
  obtain ⟨i, hi⟩ := (mem_filter.1 hj).2
  exact hi (congrFun hz i)

omit [DecidableEq V] in
theorem nullity_add_rank (A : Matrix V V ℝ) : nullity A + A.rank = Fintype.card V := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h
  rw [nullity, Matrix.rank, add_comm]
  exact h

omit [DecidableEq V] in
/-- Transport along a bijection of the vertices. -/
theorem transport {V' : Type*} [Fintype V'] (e : V' ≃ V) (G : SimpleGraph V)
    {k : ℕ} (h : ∃ A : Matrix V' V' ℝ, A.PosSemidef ∧ Describes A (G.comap e) ∧
      StrongArnold A ∧ k ≤ nullity A) :
    ∃ A : Matrix V V ℝ, A.PosSemidef ∧ Describes A G ∧ StrongArnold A ∧ k ≤ nullity A := by
  obtain ⟨A, hpsd, ⟨hsymm, hdesc⟩, hsap, hk⟩ := h
  refine ⟨A.submatrix e.symm e.symm, hpsd.submatrix _, ⟨hsymm.submatrix _, ?_⟩, ?_, ?_⟩
  · intro i j hij
    have := hdesc (e.symm i) (e.symm j) (fun h => hij (e.symm.injective h))
    simpa using this
  · intro X hX hAX hI hmul
    have h0 : X.submatrix e e = 0 := by
      refine hsap _ (hX.submatrix _) (fun i j => ?_) (fun i => hI _) ?_
      · have := hAX (e i) (e j)
        simpa using this
      · have h1 := congrArg (fun Y : Matrix V V ℝ => Y.submatrix e e) hmul
        simp only [submatrix_zero, Pi.zero_apply] at h1
        rw [← h1, submatrix_mul_equiv (A.submatrix e.symm e.symm) X e e e |>.symm]
        simp
    ext i j
    simpa using congrFun (congrFun h0 (e.symm i)) (e.symm j)
  · have h1 := nullity_add_rank A
    have h2 := nullity_add_rank (A.submatrix e.symm e.symm)
    have h3 : (A.submatrix e.symm e.symm).rank = A.rank := rank_reindex e e A
    have h4 := Fintype.card_congr e
    omega

end Arnold

section Vectors

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem exists_weights (n : ℕ) : ∃ M : Fin n → ℕ, ∀ u, n * ∑ v ∈ Ioi u, M v < M u := by
  refine ⟨fun u => (n + 2) ^ (2 * (n - (u : ℕ))), fun u => ?_⟩
  have hsum : ∑ v ∈ Ioi u, (n + 2) ^ (2 * (n - (v : ℕ))) < (n + 2) ^ (2 * (n - (u : ℕ)) - 1) := by
    have hinj : Set.InjOn (fun v : Fin n => 2 * (n - (v : ℕ))) (Ioi u : Finset (Fin n)) := by
      intro a _ b _ hab
      have ha := a.2
      have hb := b.2
      simp only at hab
      exact Fin.ext (by omega)
    rw [← sum_image (f := fun k => (n + 2) ^ k) hinj]
    refine Nat.geomSum_lt (by omega) fun k hk => ?_
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hk
    have h1 : u < v := Finset.mem_Ioi.1 hv
    rw [Fin.lt_def] at h1
    have h2 := v.2
    omega
  have hu := u.2
  calc n * ∑ v ∈ Ioi u, (n + 2) ^ (2 * (n - (v : ℕ)))
      ≤ (n + 2) * ∑ v ∈ Ioi u, (n + 2) ^ (2 * (n - (v : ℕ))) :=
        Nat.mul_le_mul_right _ (by omega)
    _ < (n + 2) * (n + 2) ^ (2 * (n - (u : ℕ)) - 1) := Nat.mul_lt_mul_of_pos_left hsum (by omega)
    _ = (n + 2) ^ (2 * (n - (u : ℕ))) := by
        rw [← pow_succ']
        congr 1
        omega

/-- Vectors in `ℝ ^ d` for a greedily ordered graph, with prescribed small inner products on the
non-edges, which are avoided on the edges. -/
theorem exists_vectors (hG : Greedy G) {d : ℕ} (hd : ∀ u, kap G u < d) (η : Fin n → Fin n → ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ φ : Matrix (Fin n) (Fin d) ℝ,
      (∀ i j, i < j → (φ j ⬝ᵥ φ i = -τ * η j i ↔ ¬ G.Adj i j)) ∧
      ∀ (j : Fin n) (x : Fin n → ℝ), (∀ i, x i ≠ 0 → i ∈ W G j) → φᵀ *ᵥ x = 0 → x = 0 := by
  classical
  obtain ⟨M, hM⟩ := exists_weights n
  let E := 2 * n * ∑ v, M v + 1
  have hE : ∀ v, n * M v ≤ E := fun v => by
    have h1 : n * M v ≤ n * ∑ v, M v :=
      Nat.mul_le_mul_left _ (single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (mem_univ v))
    have h2 : 2 * n * ∑ v, M v = n * ∑ v, M v + n * ∑ v, M v := by ring
    simp only [E]
    omega
  obtain ⟨φ, hφ⟩ := exists_family hM hG hE η (fun u => (hd u).le)
  have hlist : ∀ j s, kap G ((W G j).orderEmbOfFin rfl s) ≤ s := fun j s =>
    kap_le_index hG (Subset.refl _) (fun x hx => ((mem_filter.1 hx).2.1).le) rfl s
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, ∀ w ∈ W G j,
      ∑ a ∈ range d, φ ε j a * φ ε w a = -(ε ^ E) * η j w :=
    eventually_all.2 fun j => (eventually_all_finset _).2 fun w hw => (hφ j).2.2 w hw
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, i < j → G.Adj i j →
      ∑ a ∈ range d, φ ε j a * φ ε i a ≠ -(ε ^ E) * η j i := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i < j
    · by_cases ha : G.Adj i j
      · filter_upwards [eventually_ne_of_adj hM hG (Nat.lt_succ_self _) η hd hφ hij ha]
          with ε hε _ _
        exact hε
      · exact Eventually.of_forall fun ε _ h => absurd h ha
    · exact Eventually.of_forall fun ε h => absurd h hij
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, (Matrix.of fun t s : Fin (W G j).card =>
      φ ε ((W G j).orderEmbOfFin rfl s) t).det ≠ 0 :=
    eventually_all.2 fun j => eventually_ne_zero
      (minor_isEquivalent hM ((W G j).orderEmbOfFin rfl) (hlist j) (fun s => (hφ _).1)
        (fun s => (hφ _).2.1))
  obtain ⟨ε, ⟨⟨hε1, hε2⟩, hε3⟩, hε⟩ :=
    (((h1.and h2).and h3).and self_mem_nhdsWithin).exists
  have hdot : ∀ i j, (fun a : Fin d => φ ε j a) ⬝ᵥ (fun a : Fin d => φ ε i a) =
      ∑ a ∈ range d, φ ε j a * φ ε i a := fun i j => by
    rw [sum_range]; rfl
  refine ⟨ε ^ E, pow_pos hε _, Matrix.of fun u a => φ ε u a, ?_, ?_⟩
  · intro i j hij
    constructor
    · intro h ha
      exact hε2 i j hij ha ((hdot i j).symm.trans h)
    · intro ha
      exact (hdot i j).trans (hε1 j i (mem_filter.2 ⟨mem_univ _, hij, ha⟩))
  · intro j x hx h0
    have hkd : (W G j).card < d := hd j
    let w := (W G j).orderEmbOfFin rfl
    have hker : (Matrix.of fun t s : Fin (W G j).card => φ ε (w s) t) *ᵥ
        (fun s => x (w s)) = 0 := by
      funext t
      have h4 := congrFun h0 ⟨t, t.2.trans hkd⟩
      simp only [mulVec, dotProduct, transpose_apply, Matrix.of_apply, Pi.zero_apply] at h4 ⊢
      rw [← h4]
      symm
      have hsub : ∑ i, φ ε i t * x i = ∑ i ∈ W G j, φ ε i t * x i := by
        symm
        refine sum_subset (subset_univ _) fun i _ hi => ?_
        have : x i = 0 := by
          by_contra hne
          exact hi (hx i hne)
        rw [this, mul_zero]
      rw [hsub]
      have himg : W G j = univ.image w := by
        rw [← coe_inj, coe_image, coe_univ, Set.image_univ]
        exact (range_orderEmbOfFin _ rfl).symm
      rw [sum_congr himg fun _ _ => rfl, sum_image fun a _ b _ hab => w.injective hab]
    have hzero := eq_zero_of_mulVec_eq_zero (hε3 j) hker
    funext i
    by_contra hne
    have hi : i ∈ Set.range w := by
      rw [show Set.range w = _ from range_orderEmbOfFin _ rfl]
      exact hx i hne
    obtain ⟨s, rfl⟩ := hi
    exact hne (congrFun hzero s)

end Vectors

section Extension

variable {O : Type*} [Fintype O] {n : ℕ}

/-- The representation of the second block, extended to all vertices. -/
theorem exists_strongArnold_sum (G : SimpleGraph (O ⊕ Fin n)) [DecidableRel G.Adj]
    (hG : Greedy (G.comap Sum.inr)) {d : ℕ} (hd : ∀ u, kap (G.comap Sum.inr) u < d) :
    ∃ A : Matrix (O ⊕ Fin n) (O ⊕ Fin n) ℝ, A.PosSemidef ∧ Describes A G ∧ StrongArnold A ∧
      n - d ≤ nullity A := by
  classical
  let B : Matrix O O ℝ := 1 + (G.comap Sum.inl).lapMatrix ℝ
  have hB : B.PosDef := PosDef.one.add_posSemidef (SimpleGraph.posSemidef_lapMatrix ℝ _)
  have hBunit : IsUnit B.det := hB.det_pos.ne'.isUnit
  have hBoff : ∀ i j, i ≠ j → (B i j ≠ 0 ↔ G.Adj (Sum.inl i) (Sum.inl j)) := by
    intro i j hij
    simp [B, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hij, SimpleGraph.adjMatrix_apply]
  let C : Matrix (Fin n) O ℝ := Matrix.of fun u v => if G.Adj (Sum.inr u) (Sum.inl v) then 1 else 0
  let H : Matrix (Fin n) (Fin n) ℝ := C * B⁻¹ * Cᵀ
  obtain ⟨τ, hτ, φ, hφ1, hφ2⟩ := exists_vectors hG hd fun i j => H i j
  let t := Real.sqrt τ
  have ht : t * t = τ := Real.mul_self_sqrt hτ.le
  have ht0 : t ≠ 0 := (Real.sqrt_pos.2 hτ).ne'
  let L : Matrix (Fin n) (Fin n) ℝ := τ • H + φ * φᵀ
  let A : Matrix (O ⊕ Fin n) (O ⊕ Fin n) ℝ := fromBlocks B (t • Cᵀ) (t • C) L
  have hBsymm : Bᵀ = B := by
    have := hB.isHermitian
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using this
  have hHsymm : Hᵀ = H := by
    simp only [H, transpose_mul, transpose_transpose, transpose_nonsing_inv, hBsymm,
      Matrix.mul_assoc]
  have hschur : L - (t • Cᵀ)ᴴ * B⁻¹ * (t • Cᵀ) = φ * φᵀ := by
    have : (t • Cᵀ)ᴴ * B⁻¹ * (t • Cᵀ) = τ • H := by
      simp only [conjTranspose_eq_transpose_of_trivial, transpose_smul, transpose_transpose,
        smul_mul, Matrix.mul_smul, smul_smul, ht, H]
    rw [this]
    simp [L]
  have hCT : (t • Cᵀ)ᴴ = t • C := by
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_smul, transpose_transpose]
  have hpsd : A.PosSemidef := by
    let : Invertible B := invertibleOfIsUnitDet B hBunit
    have h := (PosDef.fromBlocks₁₁ (t • Cᵀ) L hB).2
      (hschur ▸ by simpa using posSemidef_self_mul_conjTranspose φ)
    rwa [hCT] at h
  -- the kernel
  have hker : ∀ (x : O → ℝ) (y : Fin n → ℝ), A *ᵥ Sum.elim x y = 0 ↔
      x = -(t • (B⁻¹ * Cᵀ)) *ᵥ y ∧ φᵀ *ᵥ y = 0 := by
    intro x y
    have hA : A *ᵥ Sum.elim x y = Sum.elim (B *ᵥ x + (t • Cᵀ) *ᵥ y) ((t • C) *ᵥ x + L *ᵥ y) := by
      simp [A, fromBlocks_mulVec]
    have hsub : x = -(t • (B⁻¹ * Cᵀ)) *ᵥ y → (t • C) *ᵥ x + L *ᵥ y = φ *ᵥ (φᵀ *ᵥ y) := by
      rintro rfl
      have h1 : (t • C) * (-(t • (B⁻¹ * Cᵀ))) = -(τ • H) := by
        simp only [Matrix.mul_neg, smul_mul, Matrix.mul_smul, smul_smul, ht, H, Matrix.mul_assoc]
      rw [mulVec_mulVec, h1, ← add_mulVec, mulVec_mulVec]
      congr 1
      simp [L]
    have hfirst : B *ᵥ x + (t • Cᵀ) *ᵥ y = 0 ↔ x = -(t • (B⁻¹ * Cᵀ)) *ᵥ y := by
      have h2 : -(t • (B⁻¹ * Cᵀ)) *ᵥ y = -(B⁻¹ *ᵥ ((t • Cᵀ) *ᵥ y)) := by
        rw [mulVec_mulVec, neg_mulVec, Matrix.mul_smul]
      rw [h2]
      constructor
      · intro h
        have h3 : B⁻¹ *ᵥ (B *ᵥ x + (t • Cᵀ) *ᵥ y) = 0 := by rw [h, mulVec_zero]
        rw [mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hBunit, one_mulVec] at h3
        exact eq_neg_of_add_eq_zero_left h3
      · rintro rfl
        rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hBunit, one_mulVec, neg_add_cancel]
    constructor
    · intro h
      rw [hA] at h
      have h1 : B *ᵥ x + (t • Cᵀ) *ᵥ y = 0 := funext fun i => congrFun h (Sum.inl i)
      have h2 : (t • C) *ᵥ x + L *ᵥ y = 0 := funext fun i => congrFun h (Sum.inr i)
      have hx := hfirst.1 h1
      have h3 := hsub hx
      rw [h2, mulVec_mulVec] at h3
      have h4 := (self_mul_conjTranspose_mulVec_eq_zero φ y).1 (by simpa using h3.symm)
      exact ⟨hx, by simpa using h4⟩
    · rintro ⟨hx, hy⟩
      rw [hA, hfirst.2 hx, hsub hx, hy, mulVec_zero, Sum.elim_zero_zero]
  have hdesc : Describes A G := by
    have hsymm : A.IsSymm := by
      have := hpsd.isHermitian
      simpa [IsSymm, IsHermitian, conjTranspose_eq_transpose_of_trivial] using this
    have hUU : ∀ i j : Fin n, i < j → (A (Sum.inr j) (Sum.inr i) ≠ 0 ↔
        G.Adj (Sum.inr j) (Sum.inr i)) := by
      intro i j hij
      have h1 : A (Sum.inr j) (Sum.inr i) = τ * H j i + φ j ⬝ᵥ φ i := by
        simp [A, L, mul_apply, dotProduct]
      have h2 := hφ1 i j hij
      rw [h1, G.adj_comm, ← not_iff_not, not_not, ← SimpleGraph.comap_adj (f := Sum.inr), ← h2]
      constructor <;> intro h <;> linarith
    refine ⟨hsymm, ?_⟩
    rintro (i | i) (j | j) hij
    · simpa [A] using hBoff i j (fun h => hij (congrArg _ h))
    · by_cases h : G.Adj (Sum.inr j) (Sum.inl i)
      · simp [A, C, h, h.symm, ht0]
      · have h' : ¬ G.Adj (Sum.inl i) (Sum.inr j) := fun k => h k.symm
        simp [A, C, h, h']
    · by_cases h : G.Adj (Sum.inr i) (Sum.inl j)
      · simp [A, C, h, ht0]
      · simp [A, C, h]
    · rcases lt_trichotomy i j with h | h | h
      · rw [← hsymm.apply, G.adj_comm]
        exact hUU i j h
      · exact absurd (congrArg _ h) hij
      · exact hUU j i h
  refine ⟨A, hpsd, hdesc, ?_, ?_⟩
  · refine strongArnold_of_rank (Sum.elim (fun _ => 0) fun u => (u : ℕ) + 1) fun j z hz h0 => ?_
    obtain ⟨x, y, rfl⟩ : ∃ x y, z = Sum.elim x y := ⟨z ∘ Sum.inl, z ∘ Sum.inr, by simp⟩
    obtain ⟨hx, hy⟩ := (hker x y).1 h0
    have hy0 : y = 0 := by
      rcases j with o | u
      · funext i
        by_contra hne
        have := (hz (Sum.inr i) hne).2.1
        simp at this
      · refine hφ2 u y (fun i hi => ?_) hy
        obtain ⟨h1, h2, h3⟩ := hz (Sum.inr i) hi
        have hle : i ≤ u := by simpa using h2
        have hlt : i < u := lt_of_le_of_ne hle fun h => h1 (congrArg _ h)
        refine mem_filter.2 ⟨mem_univ _, hlt, fun hadj => ?_⟩
        exact (hdesc.2 (Sum.inr i) (Sum.inr u) (fun h => h1 h)).2 hadj h3
    rw [hx, hy0, mulVec_zero, Sum.elim_zero_zero]
  · let T : Matrix (O ⊕ Fin n) (Fin n) ℝ := fromRows (-(t • (B⁻¹ * Cᵀ))) 1
    have hT : ∀ y, T *ᵥ y = Sum.elim (-(t • (B⁻¹ * Cᵀ)) *ᵥ y) y := fun y => by
      simp [T, fromRows_mulVec]
    let f : LinearMap.ker φᵀ.mulVecLin →ₗ[ℝ] LinearMap.ker A.mulVecLin :=
      T.mulVecLin.restrict fun y hy => by
        have hy' : φᵀ *ᵥ y = 0 := hy
        have : A *ᵥ (T *ᵥ y) = 0 := by
          rw [hT, hker]
          exact ⟨rfl, hy'⟩
        simpa using this
    have hf : Function.Injective f := by
      intro y y' h
      have h1 : T *ᵥ (y : Fin n → ℝ) = T *ᵥ (y' : Fin n → ℝ) := congrArg Subtype.val h
      rw [hT, hT] at h1
      exact Subtype.ext (funext fun i => congrFun h1 (Sum.inr i))
    have h1 := LinearMap.finrank_le_finrank_of_injective hf
    have h2 := LinearMap.finrank_range_add_finrank_ker φᵀ.mulVecLin
    have h3 := Submodule.finrank_le (LinearMap.range φᵀ.mulVecLin)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h2 h3
    rw [nullity]
    omega

end Extension

end GraphNullity
