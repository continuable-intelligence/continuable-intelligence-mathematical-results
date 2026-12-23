import RotaBinary.RungTwoPrime

/-!
# The pivot law in every dimension

* `heavyN N`: the vectors of `𝔽₂ᴺ` with at most one zero coordinate, the all-ones vector and the
  `N` vectors `1 - e a`; `card_heavyN_le`: at most `N + 1` of them (one insertion and the image
  of `Fin N`, no listing); `mem_heavyN`: a vector with no two zero coordinates is heavy.
* `mem_span_of_two_zero`: in the coordinates of a basis `A i0`, a vector with zero coordinates
  `a ≠ b` lies in the span of the other `N - 2` vectors of `A i0` (a codimension-two flat of the
  row `i0`).
* **`pivotN`** (the pivot law, every `N`): either a vector of another row lies on a
  codimension-two flat of the row `i0`, or every two other rows share at least `N - 1` vectors.
  The coordinates of the other rows are `N`-element subsets of `heavyN N`, which has at most
  `N + 1` elements.
* **`sum_mem_of_free`** (odd `N`): a row none of whose vectors lies on a codimension-two flat of
  the row `i0` contains the vector `∑ c, A i0 c`. Otherwise its coordinates are the `N` vectors
  `1 - e a`, whose sum is `(N - 1) • 1 = 0` for odd `N`, against the independence of the row.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Finset

/-- The vectors of `𝔽₂ᴺ` with at most one zero coordinate. -/
def heavyN (N : ℕ) : Finset (Fin N → ZMod 2) :=
  insert (fun _ => 1) (univ.image fun a : Fin N => (fun _ => (1 : ZMod 2)) - Pi.single a 1)

/-- At most `N + 1` heavy vectors. -/
theorem card_heavyN_le (N : ℕ) : (heavyN N).card ≤ N + 1 := by
  unfold heavyN
  refine (card_insert_le _ _).trans ?_
  have h := card_image_le (s := (univ : Finset (Fin N)))
    (f := fun a : Fin N => (fun _ => (1 : ZMod 2)) - Pi.single a 1)
  simp only [card_univ, Fintype.card_fin] at h
  omega

theorem zmod_two_zero_or_one (r : ZMod 2) : r = 0 ∨ r = 1 := by
  fin_cases r
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A vector with no two zero coordinates is heavy. -/
theorem mem_heavyN {N : ℕ} (x : Fin N → ZMod 2)
    (hx : ∀ a b, a ≠ b → x a = 0 → x b = 0 → False) : x ∈ heavyN N := by
  have one_of : ∀ r, x r ≠ 0 → x r = 1 := fun r hr => (zmod_two_zero_or_one (x r)).resolve_left hr
  by_cases hz : ∃ a, x a = 0
  · obtain ⟨a, ha⟩ := hz
    refine mem_insert_of_mem (mem_image.2 ⟨a, mem_univ a, ?_⟩)
    funext r
    by_cases hra : r = a
    · rw [hra]
      simp [ha]
    · have h1 : x r = 1 := one_of r (fun h0 => hx a r (Ne.symm hra) ha h0)
      simp [hra, h1]
  · push Not at hz
    refine mem_insert.2 (Or.inl ?_)
    funext r
    exact one_of r (hz r)

/-- The basis of `𝔽₂ᴺ` given by an independent row. -/
noncomputable def rowBasis {N : ℕ} (v : Fin N → Fin N → ZMod 2)
    (hv : LinearIndependent (ZMod 2) v) : Module.Basis (Fin N) (ZMod 2) (Fin N → ZMod 2) :=
  basisOfLinearIndependentOfCardEqFinrank' v hv (by simp)

theorem rowBasis_apply {N : ℕ} (v : Fin N → Fin N → ZMod 2) (hv : LinearIndependent (ZMod 2) v)
    (k : Fin N) : rowBasis v hv k = v k := by
  simp [rowBasis]

/-- The coordinates of a vector in the basis given by an independent row. -/
noncomputable def rowCoord {N : ℕ} (v : Fin N → Fin N → ZMod 2)
    (hv : LinearIndependent (ZMod 2) v) (x : Fin N → ZMod 2) : Fin N → ZMod 2 :=
  ⇑((rowBasis v hv).repr x)

theorem rowCoord_injective {N : ℕ} (v : Fin N → Fin N → ZMod 2)
    (hv : LinearIndependent (ZMod 2) v) : Function.Injective (rowCoord v hv) := by
  intro x y h
  exact (rowBasis v hv).repr.injective (DFunLike.coe_injective h)

/-- Two zero coordinates `a ≠ b` in the basis `v`: the vector lies in the span of the other
vectors of `v`. -/
theorem mem_span_of_two_zero {N : ℕ} (v : Fin N → Fin N → ZMod 2)
    (hv : LinearIndependent (ZMod 2) v) (x : Fin N → ZMod 2) (a b : Fin N)
    (ha : rowCoord v hv x a = 0) (hb : rowCoord v hv x b = 0) :
    x ∈ Submodule.span (ZMod 2) (v '' {c | c ≠ a ∧ c ≠ b}) := by
  have hs : v '' {c | c ≠ a ∧ c ≠ b} = rowBasis v hv '' {c | c ≠ a ∧ c ≠ b} := by
    ext y
    simp [rowBasis_apply]
  rw [hs, Module.Basis.mem_span_image]
  intro c hc
  refine ⟨fun hca => ?_, fun hcb => ?_⟩
  · subst hca
    exact (Finsupp.mem_support_iff.1 hc) ha
  · subst hcb
    exact (Finsupp.mem_support_iff.1 hc) hb

/-- A row none of whose vectors lies on a codimension-two flat of the row `i0` has heavy
coordinates. -/
theorem rowCoord_mem_heavyN {N m : ℕ} (A : Fin m → Fin N → Fin N → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (i0 j : Fin m)
    (hfree : ∀ k a b, a ≠ b → A j k ∉ Submodule.span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b}))
    (k : Fin N) : rowCoord (A i0) (hA i0) (A j k) ∈ heavyN N :=
  mem_heavyN _ fun a b hab ha hb =>
    hfree k a b hab (mem_span_of_two_zero (A i0) (hA i0) (A j k) a b ha hb)

/-- The coordinates of a row form an `N`-element set. -/
theorem card_image_rowCoord {N m : ℕ} (A : Fin m → Fin N → Fin N → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (i0 j : Fin m) :
    (univ.image fun k => rowCoord (A i0) (hA i0) (A j k)).card = N := by
  rw [card_image_of_injective _ fun k k' h => (hA j).injective (rowCoord_injective _ _ h)]
  simp

/-- **The pivot law in every dimension.** For bases `A i` of `𝔽₂ᴺ` and a row `i0`: either
a vector of another row lies on a codimension-two flat of the row `i0` (the span of `N - 2` of its
vectors), or every two other rows share at least `N - 1` vectors. -/
theorem pivotN {N m : ℕ} (A : Fin m → Fin N → Fin N → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (i0 : Fin m) :
    (∃ j, j ≠ i0 ∧ ∃ k a b, a ≠ b ∧
        A j k ∈ Submodule.span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b})) ∨
      ∀ j j', j ≠ i0 → j' ≠ i0 → N - 1 ≤ (univ.image (A j) ∩ univ.image (A j')).card := by
  by_cases hocc : ∃ j, j ≠ i0 ∧ ∃ k a b, a ≠ b ∧
      A j k ∈ Submodule.span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b})
  · exact Or.inl hocc
  right
  intro j j' hj hj'
  have hfree : ∀ j, j ≠ i0 → ∀ k a b, a ≠ b →
      A j k ∉ Submodule.span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b}) :=
    fun j hj k a b hab hmem => hocc ⟨j, hj, k, a, b, hab, hmem⟩
  set f := rowCoord (A i0) (hA i0) with hf
  have hfi : Function.Injective f := rowCoord_injective _ _
  have him : ∀ j, univ.image (fun k => f (A j k)) = (univ.image (A j)).image f := by
    intro j
    rw [image_image]
    rfl
  have hsub : (univ.image fun k => f (A j k)) ∪ (univ.image fun k => f (A j' k)) ⊆ heavyN N := by
    refine union_subset (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨k, -, rfl⟩ := mem_image.1 hx
      exact rowCoord_mem_heavyN A hA i0 j (hfree j hj) k
    · obtain ⟨k, -, rfl⟩ := mem_image.1 hx
      exact rowCoord_mem_heavyN A hA i0 j' (hfree j' hj') k
  have hu := card_le_card hsub
  have hi := card_union_add_card_inter (univ.image fun k => f (A j k))
    (univ.image fun k => f (A j' k))
  have c1 : (univ.image fun k => f (A j k)).card = N := card_image_rowCoord A hA i0 j
  have c2 : (univ.image fun k => f (A j' k)).card = N := card_image_rowCoord A hA i0 j'
  have hN := card_heavyN_le N
  have hinter : (univ.image fun k => f (A j k)) ∩ (univ.image fun k => f (A j' k)) =
      (univ.image (A j) ∩ univ.image (A j')).image f := by
    rw [him j, him j', image_inter _ _ hfi]
  have hcard : ((univ.image (A j) ∩ univ.image (A j')).image f).card =
      (univ.image (A j) ∩ univ.image (A j')).card := card_image_of_injective _ hfi
  rw [hinter, hcard] at hi
  omega

/-- **The common point of free rows in odd dimension.** For `N` odd, a row `j` none of whose
vectors lies on a codimension-two flat of the row `i0` contains the vector `∑ c, A i0 c`. -/
theorem sum_mem_of_free {N m : ℕ} (hN : Odd N) (A : Fin m → Fin N → Fin N → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (i0 j : Fin m)
    (hfree : ∀ k a b, a ≠ b → A j k ∉ Submodule.span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b})) :
    ∃ k, A j k = ∑ c, A i0 c := by
  set f := rowCoord (A i0) (hA i0) with hf
  set g : Fin N → Fin N → ZMod 2 := fun a => (fun _ => (1 : ZMod 2)) - Pi.single a 1 with hg
  have hgi : Function.Injective g := by
    intro a a' h
    have h' := congrFun h a
    by_contra hne
    simp [hg, hne] at h'
  set X := univ.image fun k => f (A j k) with hX
  have hXc : X.card = N := card_image_rowCoord A hA i0 j
  have hXh : X ⊆ heavyN N := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := mem_image.1 hx
    exact rowCoord_mem_heavyN A hA i0 j hfree k
  by_cases hone : (fun _ => (1 : ZMod 2)) ∈ X
  · obtain ⟨k, -, hk⟩ := mem_image.1 hone
    refine ⟨k, ?_⟩
    have hrepr := (rowBasis (A i0) (hA i0)).sum_repr (A j k)
    rw [← hrepr]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hkc : ((rowBasis (A i0) (hA i0)).repr (A j k)) c = 1 := congrFun hk c
    rw [hkc, one_smul, rowBasis_apply]
  · exfalso
    have hXE : X ⊆ univ.image g := by
      intro x hx
      have := hXh hx
      rcases mem_insert.1 this with h1 | h1
      · exact absurd (h1 ▸ hx) hone
      · exact h1
    have hEc : (univ.image g).card = N := by
      rw [card_image_of_injective _ hgi]
      simp
    have hXeq : X = univ.image g := eq_of_subset_of_card_le hXE (by rw [hEc, hXc])
    have hsumX : ∑ x ∈ X, x = ∑ k, f (A j k) := by
      rw [hX, sum_image]
      intro k _ k' _ h
      exact ((rowCoord_injective _ _).comp (hA j).injective) h
    have hsumE : ∑ x ∈ univ.image g, x = 0 := by
      rw [sum_image fun a _ a' _ h => hgi h]
      funext r
      simp only [hg, Finset.sum_apply, Pi.sub_apply, Pi.single_apply, Pi.zero_apply]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Finset.mem_univ, if_true]
      obtain ⟨t, rfl⟩ := hN
      push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2]
      ring
    have hzero : f (∑ k, A j k) = 0 := by
      have hlin : f (∑ k, A j k) = ∑ k, f (A j k) := by
        simp [hf, rowCoord, map_sum]
      rw [hlin, ← hsumX, hXeq, hsumE]
    have hs0 : ∑ k, A j k = 0 := by
      apply rowCoord_injective (A i0) (hA i0)
      rw [← hf, hzero]
      simp [hf, rowCoord]
    have hli := Fintype.linearIndependent_iff.1 (hA j) (fun _ => 1) (by simpa using hs0)
    obtain ⟨t, rfl⟩ := hN
    exact one_ne_zero (hli 0)

end RotaBinary
