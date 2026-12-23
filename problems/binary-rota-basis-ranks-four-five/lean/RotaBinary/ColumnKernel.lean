import RotaBinary.RungTwo

/-!
# The common kernel vector criterion for column normals

For `n` vectors `v 0, …, v (n - 1)` of `𝔽₂ⁿ⁺¹` the normal `normal v` (coordinates
`det (v; e j)`) is the equation of their span:

* `det_snocRows_ne_zero_iff`: `det (v; x) ≠ 0` iff `v` is independent and `x ∉ span v`;
* `normal_ne_zero_iff`: the normal is nonzero exactly for independent `v`;
* `mem_span_iff_normal`: for independent `v`, `x ∈ span v ↔ ∑ j, x j * normal v j = 0`;
* `normal_eq_of_dot`: over `𝔽₂` the normal is the only nonzero functional vanishing on `v`.

The criterion used by every case of property `R2` (`R2`, `R2'`):

* `linearIndependent_columnNormal_iff`: the column normals of a placement are linearly
  independent iff every column is independent and no nonzero vector lies in the spans of all
  columns (the "common kernel vector" `z` of the exchange test `det_columnNormal_replace`).

First lemma of the graphic case (three spanning trees of `K₅`, reduced incidence coordinates
with the root vertex `none`):

* `normal_edgeVec_eq_indicator`: the normal of `n` independent edge vectors is the indicator of
  any nonempty set `S` of non-root vertices that no edge leaves (for a forest with two components,
  the component without the root).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset Submodule

variable {n : ℕ}

/-- `det (v; x) ≠ 0` iff `v` is independent and `x` lies outside its span. -/
theorem det_snocRows_ne_zero_iff (v : Fin n → Fin (n + 1) → ZMod 2) (x : Fin (n + 1) → ZMod 2) :
    (snocRows v x).det ≠ 0 ↔
      LinearIndependent (ZMod 2) v ∧ x ∉ span (ZMod 2) (Set.range v) := by
  rw [← linearIndependent_iff_det_ne_zero]
  exact linearIndependent_finSnoc

/-- For independent `v`, the span of `v` is the kernel of its normal. -/
theorem mem_span_iff_normal {v : Fin n → Fin (n + 1) → ZMod 2} (hv : LinearIndependent (ZMod 2) v)
    (x : Fin (n + 1) → ZMod 2) :
    x ∈ span (ZMod 2) (Set.range v) ↔ ∑ j, x j * normal v j = 0 := by
  rw [← det_snocRows]
  have h := det_snocRows_ne_zero_iff v x
  constructor
  · intro hx
    by_contra h0
    exact (h.1 h0).2 hx
  · intro h0
    by_contra hx
    exact h.2 ⟨hv, hx⟩ h0

/-- Every row of `v` lies on the hyperplane of the normal (for dependent `v` the normal is zero). -/
theorem dot_normal_row (v : Fin n → Fin (n + 1) → ZMod 2) (i : Fin n) :
    ∑ j, v i j * normal v j = 0 := by
  rw [← det_snocRows]
  by_contra h0
  exact ((det_snocRows_ne_zero_iff v (v i)).1 h0).2 (subset_span ⟨i, rfl⟩)

/-- Independent `v` has a nonzero normal: some vector lies outside the span of `n` vectors of
`𝔽₂ⁿ⁺¹`. -/
theorem normal_ne_zero {v : Fin n → Fin (n + 1) → ZMod 2} (hv : LinearIndependent (ZMod 2) v) :
    normal v ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ span (ZMod 2) (Set.range v) := by
    by_contra h
    push Not at h
    have htop : span (ZMod 2) (Set.range v) = ⊤ := eq_top_iff.2 fun x _ => h x
    have hle := finrank_range_le_card (R := ZMod 2) v
    unfold Set.finrank at hle
    rw [htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at hle
    omega
  intro h0
  have hne := (det_snocRows_ne_zero_iff v x).2 ⟨hv, hx⟩
  rw [det_snocRows, h0] at hne
  simp at hne

/-- The normal is nonzero exactly for independent `v`. -/
theorem normal_ne_zero_iff {v : Fin n → Fin (n + 1) → ZMod 2} :
    normal v ≠ 0 ↔ LinearIndependent (ZMod 2) v := by
  refine ⟨fun h => ?_, normal_ne_zero⟩
  by_contra hv
  apply h
  funext j
  by_contra hj
  exact hv ((det_snocRows_ne_zero_iff v _).1 hj).1

/-- A nonzero element of `𝔽₂` is one. -/
theorem zmod_two_eq_one_of_ne_zero (a : ZMod 2) (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

/-- **Uniqueness of the normal over `𝔽₂`.** For independent `v`, a nonzero functional `f`
vanishing on every `v i` is the normal of `v`. -/
theorem normal_eq_of_dot {v : Fin n → Fin (n + 1) → ZMod 2} (hv : LinearIndependent (ZMod 2) v)
    (f : Fin (n + 1) → ZMod 2) (hf : f ≠ 0) (hfv : ∀ i, ∑ j, v i j * f j = 0) :
    normal v = f := by
  have hspan : ∀ x ∈ span (ZMod 2) (Set.range v), ∑ j, x j * f j = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hfv i
    | zero => simp
    | add x y _ _ hx hy => simp [add_mul, Finset.sum_add_distrib, hx, hy]
    | smul a x _ hx => simp [mul_assoc, ← Finset.mul_sum, hx]
  obtain ⟨j0, hj0⟩ : ∃ j0, normal v j0 ≠ 0 := by
    by_contra h
    push Not at h
    exact normal_ne_zero hv (funext h)
  have hN1 : normal v j0 = 1 := zmod_two_eq_one_of_ne_zero _ hj0
  have key : ∀ j, f j = normal v j * f j0 := by
    intro j
    have hy : (Pi.single j 1 + normal v j • Pi.single j0 1 : Fin (n + 1) → ZMod 2) ∈
        span (ZMod 2) (Set.range v) := by
      rw [mem_span_iff_normal hv]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, hN1, mul_one]
      exact CharTwo.add_self_eq_zero _
    have h0 := hspan _ hy
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h0
    rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at h0
    exact h0
  have hf0 : f j0 ≠ 0 := by
    intro h0
    apply hf
    funext j
    rw [key j, h0, mul_zero, Pi.zero_apply]
  have hf1 : f j0 = 1 := zmod_two_eq_one_of_ne_zero _ hf0
  funext j
  rw [key j, hf1, mul_one]

/-- **Common kernel vector criterion.** The column normals of a placement `σ` are linearly
independent iff every column is linearly independent and the only vector lying in the spans of
all columns is zero. -/
theorem linearIndependent_columnNormal_iff (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (σ : Fin n → Equiv.Perm (Fin (n + 1))) :
    LinearIndependent (ZMod 2) (columnNormal A σ) ↔
      (∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c)) ∧
        ∀ z : Fin (n + 1) → ZMod 2,
          (∀ c, z ∈ span (ZMod 2) (Set.range fun i => A i (σ i c))) → z = 0 := by
  set H : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) := Matrix.of (columnNormal A σ) with hH
  have hrow : LinearIndependent (ZMod 2) (columnNormal A σ) ↔ H.det ≠ 0 :=
    linearIndependent_iff_det_ne_zero H
  have hmul : ∀ z c, (H *ᵥ z) c = ∑ j, z j * columnNormal A σ c j := by
    intro z c
    simp only [hH, mulVec, dotProduct, of_apply, mul_comm]
  have hcol : ∀ c, columnNormal A σ c = normal fun i => A i (σ i c) := fun _ => rfl
  constructor
  · intro hli
    have hdet := hrow.1 hli
    have hind : ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c) := fun c =>
      normal_ne_zero_iff.1 (by rw [← hcol]; exact hli.ne_zero c)
    refine ⟨hind, fun z hz => Matrix.eq_zero_of_mulVec_eq_zero hdet ?_⟩
    funext c
    rw [hmul, Pi.zero_apply, hcol]
    exact (mem_span_iff_normal (hind c) z).1 (hz c)
  · rintro ⟨hind, hz⟩
    refine hrow.2 fun hdet => ?_
    obtain ⟨z, hz0, hHz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    refine hz0 (hz z fun c => (mem_span_iff_normal (hind c) z).2 ?_)
    rw [← hcol, ← hmul, hHz, Pi.zero_apply]

/-- The vector of an edge `{u, w}` of a graph on `Option (Fin (n + 1))` in reduced incidence
coordinates: the root vertex `none` has no coordinate. -/
def edgeVec (u w : Option (Fin (n + 1))) : Fin (n + 1) → ZMod 2 :=
  fun j => (if u = some j then 1 else 0) + (if w = some j then 1 else 0)

/-- The indicator vector of a set of non-root vertices. -/
def indicatorVec (S : Finset (Fin (n + 1))) : Fin (n + 1) → ZMod 2 :=
  fun j => if j ∈ S then 1 else 0

/-- A vertex lies in `S` (the root never does). -/
def InSet (S : Finset (Fin (n + 1))) (u : Option (Fin (n + 1))) : Prop := ∃ j ∈ S, u = some j

theorem dot_indicatorVec (S : Finset (Fin (n + 1))) (u : Option (Fin (n + 1)))
    [Decidable (InSet S u)] :
    ∑ j, (if u = some j then (1 : ZMod 2) else 0) * indicatorVec S j =
      if InSet S u then 1 else 0 := by
  cases u with
  | none => simp [InSet]
  | some k =>
    simp only [Option.some.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, indicatorVec]
    by_cases hk : k ∈ S
    · rw [if_pos hk, if_pos ⟨k, hk, rfl⟩]
    · rw [if_neg hk, if_neg]
      rintro ⟨j, hj, hjk⟩
      exact hk (Option.some_injective _ hjk ▸ hj)

/-- **Graphic normals.** If the `n` edge vectors `edgeVec (e i).1 (e i).2` are independent and
`S` is a nonempty set of non-root vertices that no edge leaves (an edge has both ends in `S` or
none), the normal of the edges is the indicator of `S`. For a forest with two components this is
the component without the root. -/
theorem normal_edgeVec_eq_indicator (e : Fin n → Option (Fin (n + 1)) × Option (Fin (n + 1)))
    (he : LinearIndependent (ZMod 2) fun i => edgeVec (e i).1 (e i).2)
    (S : Finset (Fin (n + 1))) (hS : S.Nonempty)
    (hcl : ∀ i, InSet S (e i).1 ↔ InSet S (e i).2) :
    normal (fun i => edgeVec (e i).1 (e i).2) = indicatorVec S := by
  classical
  refine normal_eq_of_dot he _ ?_ fun i => ?_
  · obtain ⟨k, hk⟩ := hS
    intro h0
    have := congrFun h0 k
    simp [indicatorVec, hk] at this
  · simp only [edgeVec, add_mul, Finset.sum_add_distrib, dot_indicatorVec]
    by_cases h1 : InSet S (e i).1
    · rw [if_pos h1, if_pos ((hcl i).1 h1)]
      exact CharTwo.add_self_eq_zero _
    · rw [if_neg h1, if_neg (fun h2 => h1 ((hcl i).2 h2)), add_zero]

end RotaBinary
