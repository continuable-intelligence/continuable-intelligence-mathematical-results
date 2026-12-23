import RotaBinary.ColumnKernel
import RotaBinary.FreeFlatSum

/-!
# The Y-criterion (Y1) of the derived Y-criterion on a codimension-two flat

A placement `σ` of four bases of `𝔽₂⁵` whose X-columns 0, 1 span hyperplanes
meeting in a flat `P` (finrank 3 after the X-step) is good exactly when the three Y-columns are good
on `P`:

* `derY_linearIndependent_dual_iff`: as many functionals as the dimension are independent iff
  their only common zero is `0` (any field; `Subspace.finrank_add_finrank_dualCoannihilator_eq`).
* `derYNu`: the normal of a column restricted to `P`, `ν z = ∑ j, z j * v j`.
* `derY_planes_general`: in every dimension, the normals are independent iff every column is
  independent and no nonzero vector of `P` lies in the spans of all Y-columns.
* `derY_ycols`, **`derY_planes`**: at `N = 5` with `S₀ ⊓ S₁ = P`, the normals are independent iff
  every column is independent and the derived planes `D_c = S_c ⊓ P` (c = 2, 3, 4) meet in `⊥`.
* `derYNu_eq_zero_iff`, `derYNu_ne_zero_iff`: `ker ν_c = D_c`, and `ν_c ≠ 0 ↔ ¬ P ≤ S_c`.
* **`derY_nu`**: with `finrank P = 3`, the normals are independent iff `ν₂, ν₃, ν₄` are.
* **`derY_free_iff`**: over `𝔽₂` (by `linearIndependent_three_iff_sum_ne`), iff `ν₂, ν₃, ν₄` are
  nonzero, pairwise distinct, and `ν₂ + ν₃ + ν₄ ≠ 0`. Over `𝔽₄` the last form is false (three
  distinct planes of a pencil have dependent normals with nonzero sum): it tells `𝔽₂` from `𝔽₄`.

## decide sites

`decide` only on fixed facts about the fixed indices `2, 3, 4` of `Fin 5` and `0, 1, 2` of
`Fin 3` (distinctness of two numerals); `fin_cases` only on one column index of `Fin 5` or one
index of `Fin 3`, a family of constant size.
-/

set_option autoImplicit false

namespace RotaBinary

open Submodule Module

section DualCount

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- As many functionals as the dimension are linearly independent iff their only common zero is
`0`. -/
theorem derY_linearIndependent_dual_iff {ι : Type*} [Fintype ι] (f : ι → Module.Dual K W)
    (hcard : Fintype.card ι = finrank K W) :
    LinearIndependent K f ↔ ∀ w : W, (∀ i, f i w = 0) → w = 0 := by
  set Φ : Submodule K (Module.Dual K W) := span K (Set.range f) with hΦ
  have hco : ∀ w, w ∈ Φ.dualCoannihilator ↔ ∀ i, f i w = 0 := by
    intro w
    rw [mem_dualCoannihilator]
    refine ⟨fun h i => h _ (subset_span ⟨i, rfl⟩), fun h φ hφ => ?_⟩
    have hle : Φ ≤ LinearMap.ker (Module.Dual.eval K W w) := by
      rw [hΦ, span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Dual.eval_apply]
      exact h i
    have h1 := LinearMap.mem_ker.1 (hle hφ)
    rwa [Module.Dual.eval_apply] at h1
  have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq Φ
  rw [linearIndependent_iff_card_eq_finrank_span, hcard]
  constructor
  · intro h w hw
    have hΦW : finrank K Φ = finrank K W := h.symm
    have h0 : finrank K Φ.dualCoannihilator = 0 := by omega
    have hbot := Submodule.finrank_eq_zero.1 h0
    have hw' : w ∈ Φ.dualCoannihilator := (hco w).2 hw
    rw [hbot] at hw'
    exact (Submodule.mem_bot K).1 hw'
  · intro h
    have hbot : Φ.dualCoannihilator = ⊥ :=
      eq_bot_iff.2 fun w hw => (Submodule.mem_bot K).2 (h w ((hco w).1 hw))
    rw [hbot, finrank_bot] at hdim
    exact (show finrank K Φ = finrank K W by omega).symm

end DualCount

variable {m : ℕ}

/-- The restriction to a subspace `P` of the functional `z ↦ ∑ j, z j * v j`. -/
def derYNu (P : Submodule (ZMod 2) (Fin m → ZMod 2)) (v : Fin m → ZMod 2) :
    Module.Dual (ZMod 2) P where
  toFun z := ∑ j, (z : Fin m → ZMod 2) j * v j
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by simp [mul_assoc, Finset.mul_sum]

theorem derYNu_apply (P : Submodule (ZMod 2) (Fin m → ZMod 2)) (v : Fin m → ZMod 2) (z : P) :
    derYNu P v z = ∑ j, (z : Fin m → ZMod 2) j * v j := rfl

/-- **The criterion on a flat, every dimension.** If the X-columns (`¬ p c`) span hyperplanes
meeting exactly in `P`, the column normals are independent iff every column is independent and no
nonzero vector of `P` lies in the spans of all Y-columns (`p c`). -/
theorem derY_planes_general {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (σ : Fin n → Equiv.Perm (Fin (n + 1))) (p : Fin (n + 1) → Prop)
    (P : Submodule (ZMod 2) (Fin (n + 1) → ZMod 2))
    (hP : ∀ z, (∀ c, ¬ p c → z ∈ span (ZMod 2) (Set.range fun i => A i (σ i c))) ↔ z ∈ P) :
    LinearIndependent (ZMod 2) (columnNormal A σ) ↔
      (∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c)) ∧
        ∀ z ∈ P, (∀ c, p c → z ∈ span (ZMod 2) (Set.range fun i => A i (σ i c))) → z = 0 := by
  rw [linearIndependent_columnNormal_iff]
  refine and_congr_right fun _ => ⟨fun h z hz hy => h z fun c => ?_, fun h z hz =>
    h z ((hP z).1 fun c _ => hz c) fun c _ => hz c⟩
  by_cases hc : p c
  · exact hy c hc
  · exact (hP z).2 hz c hc

/-- The criterion at `N = 5` with X-columns 0, 1 meeting in `P` and Y-columns 2, 3, 4. -/
theorem derY_ycols (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2) (σ : Fin 4 → Equiv.Perm (Fin 5))
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2))
    (hP : span (ZMod 2) (Set.range fun i => A i (σ i 0)) ⊓
      span (ZMod 2) (Set.range fun i => A i (σ i 1)) = P) :
    LinearIndependent (ZMod 2) (columnNormal A σ) ↔
      (∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c)) ∧
        ∀ z ∈ P, z ∈ span (ZMod 2) (Set.range fun i => A i (σ i 2)) →
          z ∈ span (ZMod 2) (Set.range fun i => A i (σ i 3)) →
          z ∈ span (ZMod 2) (Set.range fun i => A i (σ i 4)) → z = 0 := by
  rw [derY_planes_general A σ (fun c => c ≠ 0 ∧ c ≠ 1) P (fun z => ?_)]
  · refine and_congr_right fun _ => forall₂_congr fun z _ => ?_
    constructor
    · intro h h2 h3 h4
      refine h fun c hc => ?_
      fin_cases c
      · exact absurd rfl hc.1
      · exact absurd rfl hc.2
      · exact h2
      · exact h3
      · exact h4
    · intro h hy
      exact h (hy 2 ⟨by decide, by decide⟩) (hy 3 ⟨by decide, by decide⟩)
        (hy 4 ⟨by decide, by decide⟩)
  · rw [← hP, mem_inf]
    constructor
    · intro h
      exact ⟨h 0 fun hc => hc.1 rfl, h 1 fun hc => hc.2 rfl⟩
    · rintro ⟨h0, h1⟩ c hc
      by_cases e : c = 0
      · subst e
        exact h0
      · have e1 : c = 1 := by
          by_contra e'
          exact hc ⟨e, e'⟩
        subst e1
        exact h1

/-- **(Y1), derived planes.** With `S₀ ⊓ S₁ = P`, the column normals are independent iff every
column is independent and the derived planes `S_c ⊓ P` of the Y-columns meet in `⊥`. -/
theorem derY_planes (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2) (σ : Fin 4 → Equiv.Perm (Fin 5))
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2))
    (hP : span (ZMod 2) (Set.range fun i => A i (σ i 0)) ⊓
      span (ZMod 2) (Set.range fun i => A i (σ i 1)) = P) :
    LinearIndependent (ZMod 2) (columnNormal A σ) ↔
      (∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c)) ∧
        (span (ZMod 2) (Set.range fun i => A i (σ i 2)) ⊓ P) ⊓
          (span (ZMod 2) (Set.range fun i => A i (σ i 3)) ⊓ P) ⊓
          (span (ZMod 2) (Set.range fun i => A i (σ i 4)) ⊓ P) = ⊥ := by
  rw [derY_ycols A σ P hP]
  refine and_congr_right fun _ => ?_
  rw [eq_bot_iff]
  constructor
  · intro h z hz
    simp only [mem_inf] at hz
    exact (Submodule.mem_bot (ZMod 2)).2 (h z hz.2.2 hz.1.1.1 hz.1.2.1 hz.2.1)
  · intro h z hzP h2 h3 h4
    exact (Submodule.mem_bot (ZMod 2)).1 (h (mem_inf.2 ⟨mem_inf.2 ⟨mem_inf.2 ⟨h2, hzP⟩,
      mem_inf.2 ⟨h3, hzP⟩⟩, mem_inf.2 ⟨h4, hzP⟩⟩))

/-- The kernel of the restricted normal of an independent column is its derived plane. -/
theorem derYNu_eq_zero_iff {n : ℕ} {v : Fin n → Fin (n + 1) → ZMod 2}
    (hv : LinearIndependent (ZMod 2) v) (P : Submodule (ZMod 2) (Fin (n + 1) → ZMod 2)) (w : P) :
    derYNu P (normal v) w = 0 ↔ (w : Fin (n + 1) → ZMod 2) ∈ span (ZMod 2) (Set.range v) := by
  rw [derYNu_apply]
  exact (mem_span_iff_normal hv _).symm

/-- The restricted normal of an independent column vanishes iff `P` lies in the column's span. -/
theorem derYNu_ne_zero_iff {n : ℕ} {v : Fin n → Fin (n + 1) → ZMod 2}
    (hv : LinearIndependent (ZMod 2) v) (P : Submodule (ZMod 2) (Fin (n + 1) → ZMod 2)) :
    derYNu P (normal v) ≠ 0 ↔ ¬ P ≤ span (ZMod 2) (Set.range v) := by
  rw [Ne, not_iff_not]
  constructor
  · intro h z hz
    have h1 : derYNu P (normal v) ⟨z, hz⟩ = 0 := by rw [h, LinearMap.zero_apply]
    exact (derYNu_eq_zero_iff hv P ⟨z, hz⟩).1 h1
  · intro h
    ext w
    rw [LinearMap.zero_apply]
    exact (derYNu_eq_zero_iff hv P w).2 (h w.2)

/-- **(Y1), restricted normals.** With `S₀ ⊓ S₁ = P` of finrank 3 and every column independent, the
column normals are independent iff the three restricted normals `ν₂, ν₃, ν₄` are. -/
theorem derY_nu (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2) (σ : Fin 4 → Equiv.Perm (Fin 5))
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2))
    (hind : ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c))
    (hP : span (ZMod 2) (Set.range fun i => A i (σ i 0)) ⊓
      span (ZMod 2) (Set.range fun i => A i (σ i 1)) = P)
    (hdim : finrank (ZMod 2) P = 3) :
    LinearIndependent (ZMod 2) (columnNormal A σ) ↔
      LinearIndependent (ZMod 2) ![derYNu P (columnNormal A σ 2), derYNu P (columnNormal A σ 3),
        derYNu P (columnNormal A σ 4)] := by
  have key : ∀ c (w : P), derYNu P (columnNormal A σ c) w = 0 ↔
      (w : Fin 5 → ZMod 2) ∈ span (ZMod 2) (Set.range fun i => A i (σ i c)) :=
    fun c w => derYNu_eq_zero_iff (hind c) P w
  rw [derY_ycols A σ P hP, and_iff_right hind,
    derY_linearIndependent_dual_iff _ (by rw [Fintype.card_fin, hdim])]
  constructor
  · intro h w hw
    have h0 := h w w.2 ((key 2 w).1 (hw 0)) ((key 3 w).1 (hw 1)) ((key 4 w).1 (hw 2))
    exact Subtype.ext h0
  · intro h z hz h2 h3 h4
    have h0 := h ⟨z, hz⟩ fun i => by
      fin_cases i
      · exact (key 2 ⟨z, hz⟩).2 h2
      · exact (key 3 ⟨z, hz⟩).2 h3
      · exact (key 4 ⟨z, hz⟩).2 h4
    exact congrArg Subtype.val h0

/-- **(Y1) over `𝔽₂`.** Under the hypotheses of `derY_nu`, the placement is good iff the restricted
normals `ν₂, ν₃, ν₄` are nonzero, pairwise distinct, and `ν₂ + ν₃ + ν₄ ≠ 0`
(`linearIndependent_three_iff_sum_ne`). -/
theorem derY_free_iff (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2) (σ : Fin 4 → Equiv.Perm (Fin 5))
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2))
    (hind : ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c))
    (hP : span (ZMod 2) (Set.range fun i => A i (σ i 0)) ⊓
      span (ZMod 2) (Set.range fun i => A i (σ i 1)) = P)
    (hdim : finrank (ZMod 2) P = 3) :
    LinearIndependent (ZMod 2) (columnNormal A σ) ↔
      derYNu P (columnNormal A σ 2) ≠ 0 ∧ derYNu P (columnNormal A σ 3) ≠ 0 ∧
        derYNu P (columnNormal A σ 4) ≠ 0 ∧
        derYNu P (columnNormal A σ 2) ≠ derYNu P (columnNormal A σ 3) ∧
        derYNu P (columnNormal A σ 2) ≠ derYNu P (columnNormal A σ 4) ∧
        derYNu P (columnNormal A σ 3) ≠ derYNu P (columnNormal A σ 4) ∧
        derYNu P (columnNormal A σ 2) + derYNu P (columnNormal A σ 3) +
          derYNu P (columnNormal A σ 4) ≠ 0 := by
  rw [derY_nu A σ P hind hP hdim]
  constructor
  · intro h
    have h2 : derYNu P (columnNormal A σ 2) ≠ 0 := h.ne_zero 0
    have h3 : derYNu P (columnNormal A σ 3) ≠ 0 := h.ne_zero 1
    have h4 : derYNu P (columnNormal A σ 4) ≠ 0 := h.ne_zero 2
    have h23 : derYNu P (columnNormal A σ 2) ≠ derYNu P (columnNormal A σ 3) :=
      fun e => (show (0 : Fin 3) ≠ 1 by decide) (h.injective (by simpa using e))
    have h24 : derYNu P (columnNormal A σ 2) ≠ derYNu P (columnNormal A σ 4) :=
      fun e => (show (0 : Fin 3) ≠ 2 by decide) (h.injective (by simpa using e))
    have h34 : derYNu P (columnNormal A σ 3) ≠ derYNu P (columnNormal A σ 4) :=
      fun e => (show (1 : Fin 3) ≠ 2 by decide) (h.injective (by simpa using e))
    exact ⟨h2, h3, h4, h23, h24, h34,
      (linearIndependent_three_iff_sum_ne h2 h3 h4 h23 h24 h34).1 h⟩
  · rintro ⟨h2, h3, h4, h23, h24, h34, hs⟩
    exact (linearIndependent_three_iff_sum_ne h2 h3 h4 h23 h24 h34).2 hs

end RotaBinary
