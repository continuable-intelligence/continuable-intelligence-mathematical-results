import HadwigerAndPlane.CapMatchingAverage
import HadwigerAndPlane.CapBaseSecantCount

set_option autoImplicit false

/-!
# Averaging the matching condition over common kernels of functionals

For a finite ZMod 2-module `W`, a finset `A ⊆ W` and `j` functionals `φ i`, let
`U_φ = {x | φ i x = 0 for all i}`, `D = W \ (A ∪ {0})` and `D_U = D ∩ U`. Write
`T_d = {a ∈ A | a + d ∈ A}`, `P(d, e) = {s ∈ A | s + d, s + e, s + d + e ∈ A}`,
`e₂ = Σ_{d ∈ D} |T_d|`, `e₄ = Σ_{d ≠ e ∈ D} |P(d, e)|` and `n = |D|`.

* `two_mul_card_filter_and_eq`: halving by a functional `f₀` with `f₀ x = 1`.
* `exists_dual_eq_one_of_notMem_pair`: a functional vanishing at `v, w`, equal to `1` at `z`.
* `two_mul_card_vanish_one`, `four_mul_card_vanish_two`, `eight_mul_card_vanish_three`: the
  functionals vanishing at one, two or three independent points are `1/2`, `1/4`, `1/8` of all.
* `card_filter_forall_eq_pow`: tuples with every coordinate in a set.
* `exists_commonKernel_average_lt`: if
  `e₂ (2^j + n - 1) + 4^j e₂ + 2^j e₄ < 2 (4^j n + 2^j n (n - 1))`, some `U_φ` has `D_U ≠ ∅` and
  `|D_U| Σ_{d ∈ D_U} |T_d ∩ U| + Σ_{d, e ∈ D_U} |P(d, e) \ U| < 2 |D_U|²`.
* `card_le_four_mul_cm_of_kernel_average`: the same condition gives `|W| ≤ 4 cm (capGraph A)`.
* `kernel_average_condition_ovoidFour`: the condition holds on `ovoidFour` with `j = 1`.

No enumeration: halving by the translation `f ↦ f + f₀`, products over coordinates and exchange
of finite sums; `decide` only on the fixed set `ovoidFour`.
-/

namespace HadwigerAndPlane

open Finset

section Halving

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- Halving: for `f₀ x = 1` and `P` invariant under `f ↦ f + f₀`,
`2 |{f | P f ∧ f x = 0}| = |{f | P f}|`. -/
theorem two_mul_card_filter_and_eq [Fintype (W →ₗ[ZMod 2] ZMod 2)]
    (P : (W →ₗ[ZMod 2] ZMod 2) → Prop) [DecidablePred P] {x : W}
    {f₀ : W →ₗ[ZMod 2] ZMod 2} (hf₀ : f₀ x = 1) (hP : ∀ f, P (f + f₀) ↔ P f) :
    2 * (univ.filter fun f => P f ∧ f x = 0).card = (univ.filter P).card := by
  have hinv : ∀ f : W →ₗ[ZMod 2] ZMod 2, f + f₀ + f₀ = f := fun f => by
    rw [add_assoc, add_self_zmod_two, add_zero]
  have hsplit := card_filter_add_card_filter_not (s := univ.filter P)
    (fun f : W →ₗ[ZMod 2] ZMod 2 => f x = 0)
  rw [filter_filter, filter_filter] at hsplit
  have hbij : (univ.filter fun f => P f ∧ f x = 0).card =
      (univ.filter fun f => P f ∧ ¬ f x = 0).card := by
    refine card_nbij' (fun f => f + f₀) (fun f => f + f₀) ?_ ?_ (fun f _ => hinv f)
      (fun f _ => hinv f)
    · intro f hf
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
      refine ⟨(hP f).2 hf.1, ?_⟩
      rw [LinearMap.add_apply, hf.2, hf₀]
      decide
    · intro f hf
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
      refine ⟨(hP f).2 hf.1, ?_⟩
      rw [LinearMap.add_apply, zmodTwo_eq_one_of_ne_zero _ hf.2, hf₀]
      decide
  omega

/-- A functional vanishing at `v` and `w` with value `1` at `z ∉ {0, v, w, v + w}`. -/
theorem exists_dual_eq_one_of_notMem_pair {v w z : W} (hz0 : z ≠ 0) (hzv : z ≠ v)
    (hzw : z ≠ w) (hzvw : z ≠ v + w) :
    ∃ f : W →ₗ[ZMod 2] ZMod 2, f v = 0 ∧ f w = 0 ∧ f z = 1 := by
  have hz : z ∉ Submodule.span (ZMod 2) ({v, w} : Set W) := fun h => by
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 h
    rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl
    · exact hz0 (by rw [← hab, zero_smul, zero_smul, add_zero])
    · exact hzw (by rw [← hab, zero_smul, one_smul, zero_add])
    · exact hzv (by rw [← hab, one_smul, zero_smul, add_zero])
    · exact hzvw (by rw [← hab, one_smul, one_smul])
  obtain ⟨f, hfz, hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz inferInstance
  have hvan : ∀ y ∈ Submodule.span (ZMod 2) ({v, w} : Set W), f y = 0 := fun y hy => by
    have h : f y ∈ (Submodule.span (ZMod 2) ({v, w} : Set W)).map f := ⟨y, hy, rfl⟩
    rw [hfp] at h
    exact (Submodule.mem_bot _).1 h
  exact ⟨f, hvan v (Submodule.subset_span (Set.mem_insert v {w})),
    hvan w (Submodule.subset_span (Set.mem_insert_of_mem v (Set.mem_singleton w))),
    zmodTwo_eq_one_of_ne_zero _ hfz⟩

/-- The functionals vanishing at `v ≠ 0` are half of all. -/
theorem two_mul_card_vanish_one [Fintype (W →ₗ[ZMod 2] ZMod 2)] {v : W} (hv : v ≠ 0) :
    2 * (univ.filter fun f : W →ₗ[ZMod 2] ZMod 2 => f v = 0).card =
      Fintype.card (W →ₗ[ZMod 2] ZMod 2) := by
  obtain ⟨f₀, -, hf₀⟩ := exists_dual_eq_one_of_ne (d := (0 : W)) hv hv
  have h := two_mul_card_filter_and_eq (fun _ => True) hf₀ fun _ => Iff.rfl
  simp only [true_and, filter_true, card_univ] at h
  exact h

/-- The functionals vanishing at `v ≠ 0` and `w ∉ {0, v}` are a quarter of all. -/
theorem four_mul_card_vanish_two [Fintype (W →ₗ[ZMod 2] ZMod 2)] {v w : W} (hv : v ≠ 0)
    (hw : w ≠ 0) (hwv : w ≠ v) :
    4 * (univ.filter fun f : W →ₗ[ZMod 2] ZMod 2 => f v = 0 ∧ f w = 0).card =
      Fintype.card (W →ₗ[ZMod 2] ZMod 2) := by
  obtain ⟨f₀, hf₀v, hf₀w⟩ := exists_dual_eq_one_of_ne hw hwv
  have h := two_mul_card_filter_and_eq (fun f => f v = 0) hf₀w fun f => by
    rw [LinearMap.add_apply, hf₀v, add_zero]
  beta_reduce at h
  rw [← two_mul_card_vanish_one hv, ← h]
  ring

/-- The functionals vanishing at independent `v, w, z` are an eighth of all. -/
theorem eight_mul_card_vanish_three [Fintype (W →ₗ[ZMod 2] ZMod 2)] {v w z : W} (hv : v ≠ 0)
    (hw : w ≠ 0) (hwv : w ≠ v) (hz0 : z ≠ 0) (hzv : z ≠ v) (hzw : z ≠ w) (hzvw : z ≠ v + w) :
    8 * (univ.filter fun f : W →ₗ[ZMod 2] ZMod 2 => (f v = 0 ∧ f w = 0) ∧ f z = 0).card =
      Fintype.card (W →ₗ[ZMod 2] ZMod 2) := by
  obtain ⟨f₀, h₁, h₂, h₃⟩ := exists_dual_eq_one_of_notMem_pair hz0 hzv hzw hzvw
  have h := two_mul_card_filter_and_eq (fun f => f v = 0 ∧ f w = 0) h₃ fun f => by
    rw [LinearMap.add_apply, LinearMap.add_apply, h₁, h₂, add_zero, add_zero]
  beta_reduce at h
  rw [← four_mul_card_vanish_two hv hw hwv, ← h]
  ring

end Halving

section Tuples

/-- Tuples with every coordinate in a set: `|{φ : Fin j → F | ∀ i, P (φ i)}| = |{f | P f}| ^ j`. -/
theorem card_filter_forall_eq_pow {F : Type} [Fintype F] (j : ℕ) (P : F → Prop)
    [DecidablePred P] :
    ((univ : Finset (Fin j → F)).filter fun φ => ∀ i, P (φ i)).card =
      (univ.filter P).card ^ j := by
  have h : ((univ : Finset (Fin j → F)).filter fun φ => ∀ i, P (φ i)) =
      Fintype.piFinset fun _ => univ.filter P := by
    ext φ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

/-- The same count for a predicate equivalent to `∀ i, P (φ i)`. -/
theorem card_filter_eq_pow_of_iff {F : Type} [Fintype F] (j : ℕ) (P : F → Prop)
    [DecidablePred P] (Q : (Fin j → F) → Prop) [DecidablePred Q]
    (hQ : ∀ φ, Q φ ↔ ∀ i, P (φ i)) :
    ((univ : Finset (Fin j → F)).filter Q).card = (univ.filter P).card ^ j := by
  rw [filter_congr fun φ _ => hQ φ]
  exact card_filter_forall_eq_pow j P

end Tuples

section Exchange

variable {α : Type} [DecidableEq α]

/-- `|D ∩ U|² = Σ_{v, w ∈ D} [v ∈ U ∧ w ∈ U]`. -/
theorem card_filter_mem_sq (D U : Finset α) :
    (D.filter fun x => x ∈ U).card ^ 2 =
      ∑ v ∈ D, ∑ w ∈ D, if v ∈ U ∧ w ∈ U then 1 else 0 := by
  rw [card_filter, sq, sum_mul_sum]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  by_cases hv : v ∈ U <;> by_cases hw : w ∈ U <;> simp [hv, hw]

/-- `|D ∩ U| Σ_{d ∈ D ∩ U} |T d ∩ U| = Σ_{d' ∈ D} Σ_{d ∈ D} Σ_{a ∈ T d} [d', d, a ∈ U]`. -/
theorem card_filter_mem_mul_sum (D U : Finset α) (T : α → Finset α) :
    (D.filter fun x => x ∈ U).card *
        ∑ d ∈ D.filter (fun x => x ∈ U), ((T d).filter fun a => a ∈ U).card =
      ∑ d' ∈ D, ∑ d ∈ D, ∑ a ∈ T d, if d' ∈ U ∧ d ∈ U ∧ a ∈ U then 1 else 0 := by
  rw [card_filter, sum_filter, sum_mul_sum]
  refine sum_congr rfl fun d' _ => sum_congr rfl fun d _ => ?_
  rw [card_filter]
  by_cases h₁ : d' ∈ U <;> by_cases h₂ : d ∈ U <;> simp [h₁, h₂]

end Exchange

section Swap

variable {α : Type}

/-- Exchange of a sum over `i` with a double sum of indicators. -/
theorem sum_sum_sum_ite_eq {ι β : Type} (S : Finset ι) (X : Finset α) (Y : α → Finset β)
    (p : ι → α → β → Prop) [∀ i a b, Decidable (p i a b)] :
    ∑ i ∈ S, ∑ a ∈ X, ∑ b ∈ Y a, (if p i a b then 1 else 0) =
      ∑ a ∈ X, ∑ b ∈ Y a, (S.filter fun i => p i a b).card := by
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [card_filter]

/-- Exchange with weights: `Σ_i Σ_a Σ_b w a b [p i a b] = Σ_a Σ_b w a b |{i | p i a b}|`. -/
theorem sum_sum_sum_mul_ite_eq {ι β : Type} (S : Finset ι) (X : Finset α) (Y : α → Finset β)
    (w : α → β → ℕ) (p : ι → α → β → Prop) [∀ i a b, Decidable (p i a b)] :
    ∑ i ∈ S, ∑ a ∈ X, ∑ b ∈ Y a, w a b * (if p i a b then 1 else 0) =
      ∑ a ∈ X, ∑ b ∈ Y a, w a b * (S.filter fun i => p i a b).card := by
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [card_filter, mul_sum]

end Swap


section Outer

variable {W : Type} [Zero W] [Fintype W] [DecidableEq W]

/-- The outer points `W \ (A ∪ {0})`. -/
def outerPoints (A : Finset W) : Finset W :=
  univ.filter fun x => x ≠ 0 ∧ x ∉ A

theorem mem_outerPoints {A : Finset W} {x : W} : x ∈ outerPoints A ↔ x ≠ 0 ∧ x ∉ A := by
  rw [outerPoints, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ x, h⟩⟩

end Outer

section Kernel

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

omit [DecidableEq W] in
/-- The common kernel `{x | φ i x = 0 for all i}` of `j` functionals. -/
def commonKernel {j : ℕ} (φ : Fin j → (W →ₗ[ZMod 2] ZMod 2)) : Finset W :=
  univ.filter fun x => ∀ i, φ i x = 0

omit [DecidableEq W] in
theorem mem_commonKernel {j : ℕ} {φ : Fin j → (W →ₗ[ZMod 2] ZMod 2)} {x : W} :
    x ∈ commonKernel φ ↔ ∀ i, φ i x = 0 := by
  rw [commonKernel, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ x, h⟩⟩

omit [DecidableEq W] in
theorem zero_mem_commonKernel {j : ℕ} (φ : Fin j → (W →ₗ[ZMod 2] ZMod 2)) :
    (0 : W) ∈ commonKernel φ :=
  mem_commonKernel.2 fun i => map_zero (φ i)

omit [DecidableEq W] in
theorem add_mem_commonKernel {j : ℕ} {φ : Fin j → (W →ₗ[ZMod 2] ZMod 2)} {x y : W}
    (hx : x ∈ commonKernel φ) (hy : y ∈ commonKernel φ) : x + y ∈ commonKernel φ :=
  mem_commonKernel.2 fun i => by
    rw [map_add, mem_commonKernel.1 hx i, mem_commonKernel.1 hy i, add_zero]

/-- One point `v ≠ 0`: `8^j |{φ | v ∈ U_φ}| = 4^j |W*|^j`. -/
theorem eight_pow_mul_card_one [Fintype (W →ₗ[ZMod 2] ZMod 2)] (j : ℕ) {v : W} (hv : v ≠ 0) :
    8 ^ j * ((univ : Finset (Fin j → (W →ₗ[ZMod 2] ZMod 2))).filter fun φ =>
      v ∈ commonKernel φ ∧ v ∈ commonKernel φ).card =
      4 ^ j * Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j := by
  rw [card_filter_eq_pow_of_iff j (fun f => f v = 0) _ fun φ => by
    simp only [mem_commonKernel]
    exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩]
  rw [← two_mul_card_vanish_one hv, mul_pow, show (8 : ℕ) ^ j = 4 ^ j * 2 ^ j by
    norm_num [← mul_pow]]
  ring

/-- Two points `v ≠ 0`, `w ∉ {0, v}`: `8^j |{φ | v, w ∈ U_φ}| = 2^j |W*|^j`. -/
theorem eight_pow_mul_card_two [Fintype (W →ₗ[ZMod 2] ZMod 2)] (j : ℕ) {v w : W} (hv : v ≠ 0)
    (hw : w ≠ 0) (hwv : w ≠ v) :
    8 ^ j * ((univ : Finset (Fin j → (W →ₗ[ZMod 2] ZMod 2))).filter fun φ =>
      v ∈ commonKernel φ ∧ w ∈ commonKernel φ).card =
      2 ^ j * Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j := by
  rw [card_filter_eq_pow_of_iff j (fun f => f v = 0 ∧ f w = 0) _ fun φ => by
    simp only [mem_commonKernel]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩]
  rw [← four_mul_card_vanish_two hv hw hwv, mul_pow, show (8 : ℕ) ^ j = 2 ^ j * 4 ^ j by
    norm_num [← mul_pow]]
  ring

/-- The same count in the form `v, v, w ∈ U_φ`. -/
theorem eight_pow_mul_card_two_diag [Fintype (W →ₗ[ZMod 2] ZMod 2)] (j : ℕ) {v w : W}
    (hv : v ≠ 0) (hw : w ≠ 0) (hwv : w ≠ v) :
    8 ^ j * ((univ : Finset (Fin j → (W →ₗ[ZMod 2] ZMod 2))).filter fun φ =>
      v ∈ commonKernel φ ∧ v ∈ commonKernel φ ∧ w ∈ commonKernel φ).card =
      2 ^ j * Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j := by
  rw [card_filter_eq_pow_of_iff j (fun f => f v = 0 ∧ f w = 0) _ fun φ => by
    simp only [mem_commonKernel]
    exact ⟨fun h i => ⟨h.1 i, h.2.2 i⟩,
      fun h => ⟨fun i => (h i).1, fun i => (h i).1, fun i => (h i).2⟩⟩]
  rw [← four_mul_card_vanish_two hv hw hwv, mul_pow, show (8 : ℕ) ^ j = 2 ^ j * 4 ^ j by
    norm_num [← mul_pow]]
  ring

/-- Three independent points: `8^j |{φ | z, v, w ∈ U_φ}| = |W*|^j`. -/
theorem eight_pow_mul_card_three [Fintype (W →ₗ[ZMod 2] ZMod 2)] (j : ℕ) {v w z : W}
    (hv : v ≠ 0) (hw : w ≠ 0) (hwv : w ≠ v) (hz0 : z ≠ 0) (hzv : z ≠ v) (hzw : z ≠ w)
    (hzvw : z ≠ v + w) :
    8 ^ j * ((univ : Finset (Fin j → (W →ₗ[ZMod 2] ZMod 2))).filter fun φ =>
      z ∈ commonKernel φ ∧ v ∈ commonKernel φ ∧ w ∈ commonKernel φ).card =
      Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j := by
  rw [card_filter_eq_pow_of_iff j (fun f => (f v = 0 ∧ f w = 0) ∧ f z = 0) _ fun φ => by
    simp only [mem_commonKernel]
    exact ⟨fun h i => ⟨⟨h.2.1 i, h.2.2 i⟩, h.1 i⟩,
      fun h => ⟨fun i => (h i).2, fun i => (h i).1.1, fun i => (h i).1.2⟩⟩]
  rw [← eight_mul_card_vanish_three hv hw hwv hz0 hzv hzw hzvw, mul_pow]

omit [Fintype W] in
/-- `P(d, d) = T_d`. -/
theorem filter_plane_diag_eq (A : Finset W) (d : W) :
    (A.filter fun s => s + d ∈ A ∧ s + d ∈ A ∧ s + d + d ∈ A) = A.filter fun a => a + d ∈ A := by
  refine filter_congr fun s hs => ?_
  rw [add_assoc, add_self_zmod_two, add_zero]
  exact ⟨fun h => h.1, fun h => ⟨h, h, hs⟩⟩

omit [Module (ZMod 2) W] [Fintype W] in
/-- The plane part of the averaging condition is at most `Σ_{d, e ∈ D} |P(d, e)| [d, e ∈ U]`. -/
theorem sum_sum_card_plane_le (A D U : Finset W) :
    ∑ d ∈ D.filter (fun x => x ∈ U), ∑ e ∈ D.filter (fun x => x ∈ U),
        (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A ∧ s ∉ U).card ≤
      ∑ d ∈ D, ∑ e ∈ D, (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A).card *
        (if d ∈ U ∧ e ∈ U then 1 else 0) := by
  rw [sum_filter]
  refine sum_le_sum fun d _ => ?_
  by_cases hd : d ∈ U
  · rw [if_pos hd, sum_filter]
    refine sum_le_sum fun e _ => ?_
    by_cases he : e ∈ U
    · rw [if_pos he, if_pos ⟨hd, he⟩, mul_one]
      exact card_le_card fun s hs => by
        simp only [mem_filter] at hs ⊢
        exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
    · rw [if_neg he]
      exact Nat.zero_le _
  · rw [if_neg hd]
    exact Nat.zero_le _

end Kernel


section Average

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

/-- Averaging over common kernels: with `D = W \ (A ∪ {0})`, `n = |D|`,
`e₂ = Σ_{d ∈ D} |T_d|` and `e₄ = Σ_{d ≠ e ∈ D} |P(d, e)|`, the condition
`e₂ (2^j + n - 1) + 4^j e₂ + 2^j e₄ < 2 (4^j n + 2^j n (n - 1))` gives `j` functionals whose
common kernel `U` has `D_U = D ∩ U ≠ ∅` and
`|D_U| Σ_{d ∈ D_U} |T_d ∩ U| + Σ_{d, e ∈ D_U} |P(d, e) \ U| < 2 |D_U|²`. -/
theorem exists_commonKernel_average_lt (A : Finset W) (j : ℕ)
    (h : (∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card) *
          (2 ^ j + ((outerPoints A).card - 1)) +
        4 ^ j * ∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card +
        2 ^ j * ∑ d ∈ outerPoints A, ∑ e ∈ (outerPoints A).erase d,
          (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A).card <
      2 * (4 ^ j * (outerPoints A).card +
        2 ^ j * ((outerPoints A).card * ((outerPoints A).card - 1)))) :
    ∃ φ : Fin j → (W →ₗ[ZMod 2] ZMod 2),
      ((outerPoints A).filter fun x => x ∈ commonKernel φ).Nonempty ∧
      ((outerPoints A).filter fun x => x ∈ commonKernel φ).card *
          ∑ d ∈ (outerPoints A).filter (fun x => x ∈ commonKernel φ),
            ((A.filter fun a => a + d ∈ A).filter fun a => a ∈ commonKernel φ).card +
        ∑ d ∈ (outerPoints A).filter (fun x => x ∈ commonKernel φ),
          ∑ e ∈ (outerPoints A).filter (fun x => x ∈ commonKernel φ),
            (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A ∧
              s ∉ commonKernel φ).card <
        2 * ((outerPoints A).filter fun x => x ∈ commonKernel φ).card ^ 2 := by
  let _ : Fintype (W →ₗ[ZMod 2] ZMod 2) :=
    Fintype.ofInjective (fun f : W →ₗ[ZMod 2] ZMod 2 => (f : W → ZMod 2))
      DFunLike.coe_injective
  set D := outerPoints A with hD
  set S : Finset (Fin j → (W →ₗ[ZMod 2] ZMod 2)) := univ with hS
  have hD0 : ∀ x ∈ D, x ≠ 0 := fun x hx => (mem_outerPoints.1 hx).1
  have hDA : ∀ x ∈ D, x ∉ A := fun x hx => (mem_outerPoints.1 hx).2
  have hΦpos : 0 < Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j := pow_pos Fintype.card_pos j
  have hpair : ∀ v ∈ D, ∑ w ∈ D, 8 ^ j *
      (S.filter fun φ => v ∈ commonKernel φ ∧ w ∈ commonKernel φ).card =
      4 ^ j * Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j +
        (D.card - 1) * (2 ^ j * Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j) := by
    intro v hv
    rw [← add_sum_erase D _ hv, eight_pow_mul_card_one j (hD0 v hv),
      sum_congr rfl fun w hw => eight_pow_mul_card_two j (hD0 v hv)
        (hD0 w (mem_of_mem_erase hw)) (ne_of_mem_erase hw),
      sum_const, card_erase_of_mem hv, smul_eq_mul]
  have hR : ∑ φ ∈ S, 8 ^ j * (2 * (D.filter fun x => x ∈ commonKernel φ).card ^ 2) =
      Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j *
        (2 * (4 ^ j * D.card + 2 ^ j * (D.card * (D.card - 1)))) := by
    calc ∑ φ ∈ S, 8 ^ j * (2 * (D.filter fun x => x ∈ commonKernel φ).card ^ 2)
        = 2 * 8 ^ j * ∑ φ ∈ S, ∑ v ∈ D, ∑ w ∈ D,
            (if v ∈ commonKernel φ ∧ w ∈ commonKernel φ then 1 else 0) := by
          rw [mul_sum]
          refine sum_congr rfl fun φ _ => ?_
          rw [card_filter_mem_sq]
          ring
      _ = 2 * ∑ v ∈ D, ∑ w ∈ D, 8 ^ j *
            (S.filter fun φ => v ∈ commonKernel φ ∧ w ∈ commonKernel φ).card := by
          rw [sum_sum_sum_ite_eq S D (fun _ => D)
            (fun φ v w => v ∈ commonKernel φ ∧ w ∈ commonKernel φ)]
          simp only [mul_sum, mul_assoc]
      _ = 2 * ∑ v ∈ D, (4 ^ j * Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j +
            (D.card - 1) * (2 ^ j * Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j)) := by
          rw [sum_congr rfl hpair]
      _ = Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j *
            (2 * (4 ^ j * D.card + 2 ^ j * (D.card * (D.card - 1)))) := by
          rw [sum_const, smul_eq_mul]
          ring
  have htriple : ∀ d ∈ D, ∀ a ∈ A.filter (fun a => a + d ∈ A), ∑ d' ∈ D, 8 ^ j *
      (S.filter fun φ => d' ∈ commonKernel φ ∧ d ∈ commonKernel φ ∧
        a ∈ commonKernel φ).card =
        Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j * (2 ^ j + (D.card - 1)) := by
    intro d hd a ha
    obtain ⟨haA, hadA⟩ := mem_filter.1 ha
    have ha0 : a ≠ 0 := fun h0 => hDA d hd (by rw [h0, zero_add] at hadA; exact hadA)
    have had : a ≠ d := fun h' => hDA d hd (h' ▸ haA)
    rw [← add_sum_erase D _ hd, eight_pow_mul_card_two_diag j (hD0 d hd) ha0 had,
      sum_congr rfl fun d' hd' => eight_pow_mul_card_three j (hD0 d hd) ha0 had
        (hD0 d' (mem_of_mem_erase hd')) (ne_of_mem_erase hd')
        (fun h' => hDA d' (mem_of_mem_erase hd') (h' ▸ haA))
        (fun h' => hDA d' (mem_of_mem_erase hd') (by rw [h', add_comm]; exact hadA)),
      sum_const, card_erase_of_mem hd, smul_eq_mul]
    ring
  have hX3 : 8 ^ j * ∑ φ ∈ S, ∑ d' ∈ D, ∑ d ∈ D, ∑ a ∈ A.filter (fun a => a + d ∈ A),
      (if d' ∈ commonKernel φ ∧ d ∈ commonKernel φ ∧ a ∈ commonKernel φ then 1 else 0) =
      Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j * ((∑ d ∈ D, (A.filter fun a => a + d ∈ A).card) *
        (2 ^ j + (D.card - 1))) := by
    calc 8 ^ j * ∑ φ ∈ S, ∑ d' ∈ D, ∑ d ∈ D, ∑ a ∈ A.filter (fun a => a + d ∈ A),
          (if d' ∈ commonKernel φ ∧ d ∈ commonKernel φ ∧ a ∈ commonKernel φ then 1 else 0)
        = 8 ^ j * ∑ d' ∈ D, ∑ d ∈ D, ∑ a ∈ A.filter (fun a => a + d ∈ A),
            (S.filter fun φ => d' ∈ commonKernel φ ∧ d ∈ commonKernel φ ∧
              a ∈ commonKernel φ).card := by
          congr 1
          exact sum_comm.trans (sum_congr rfl fun d' _ => sum_sum_sum_ite_eq S D _ _)
      _ = ∑ d ∈ D, ∑ a ∈ A.filter (fun a => a + d ∈ A), ∑ d' ∈ D, 8 ^ j *
            (S.filter fun φ => d' ∈ commonKernel φ ∧ d ∈ commonKernel φ ∧
              a ∈ commonKernel φ).card := by
          simp only [mul_sum]
          exact sum_comm.trans (sum_congr rfl fun d _ => sum_comm)
      _ = ∑ d ∈ D, ∑ a ∈ A.filter (fun a => a + d ∈ A),
            Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j * (2 ^ j + (D.card - 1)) :=
          sum_congr rfl fun d hd => sum_congr rfl fun a ha => htriple d hd a ha
      _ = Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j * ((∑ d ∈ D, (A.filter fun a => a + d ∈ A).card) *
            (2 ^ j + (D.card - 1))) := by
          simp only [sum_const, smul_eq_mul]
          rw [← sum_mul]
          ring
  have hX2 : 8 ^ j * ∑ φ ∈ S, ∑ d ∈ D, ∑ e ∈ D,
      (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A).card *
        (if d ∈ commonKernel φ ∧ e ∈ commonKernel φ then 1 else 0) =
      Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j *
        (4 ^ j * ∑ d ∈ D, (A.filter fun a => a + d ∈ A).card +
        2 ^ j * ∑ d ∈ D, ∑ e ∈ D.erase d,
          (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A).card) := by
    calc 8 ^ j * ∑ φ ∈ S, ∑ d ∈ D, ∑ e ∈ D,
          (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A).card *
            (if d ∈ commonKernel φ ∧ e ∈ commonKernel φ then 1 else 0)
        = 8 ^ j * ∑ d ∈ D, ∑ e ∈ D,
            (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A).card *
              (S.filter fun φ => d ∈ commonKernel φ ∧ e ∈ commonKernel φ).card := by
          congr 1
          exact sum_sum_sum_mul_ite_eq S D _ _ _
      _ = ∑ d ∈ D, ((A.filter fun s => s + d ∈ A ∧ s + d ∈ A ∧ s + d + d ∈ A).card *
            (4 ^ j * Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j) + ∑ e ∈ D.erase d,
              (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A).card *
                (2 ^ j * Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j)) := by
          rw [mul_sum]
          refine sum_congr rfl fun d hd => ?_
          rw [mul_sum, ← add_sum_erase D _ hd]
          congr 1
          · rw [mul_left_comm, eight_pow_mul_card_one j (hD0 d hd)]
          · refine sum_congr rfl fun e he => ?_
            rw [mul_left_comm, eight_pow_mul_card_two j (hD0 d hd)
              (hD0 e (mem_of_mem_erase he)) (ne_of_mem_erase he)]
      _ = Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j *
        (4 ^ j * ∑ d ∈ D, (A.filter fun a => a + d ∈ A).card +
            2 ^ j * ∑ d ∈ D, ∑ e ∈ D.erase d,
              (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A).card) := by
          simp only [filter_plane_diag_eq, sum_add_distrib, ← sum_mul]
          ring
  have key : ∑ φ ∈ S, 8 ^ j *
      ((D.filter fun x => x ∈ commonKernel φ).card *
          ∑ d ∈ D.filter (fun x => x ∈ commonKernel φ),
            ((A.filter fun a => a + d ∈ A).filter fun a => a ∈ commonKernel φ).card +
        ∑ d ∈ D.filter (fun x => x ∈ commonKernel φ),
          ∑ e ∈ D.filter (fun x => x ∈ commonKernel φ),
            (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A ∧
              s ∉ commonKernel φ).card) <
      ∑ φ ∈ S, 8 ^ j * (2 * (D.filter fun x => x ∈ commonKernel φ).card ^ 2) := by
    calc ∑ φ ∈ S, 8 ^ j *
          ((D.filter fun x => x ∈ commonKernel φ).card *
              ∑ d ∈ D.filter (fun x => x ∈ commonKernel φ),
                ((A.filter fun a => a + d ∈ A).filter fun a => a ∈ commonKernel φ).card +
            ∑ d ∈ D.filter (fun x => x ∈ commonKernel φ),
              ∑ e ∈ D.filter (fun x => x ∈ commonKernel φ),
                (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A ∧
                  s ∉ commonKernel φ).card)
        ≤ ∑ φ ∈ S, 8 ^ j *
            ((∑ d' ∈ D, ∑ d ∈ D, ∑ a ∈ A.filter (fun a => a + d ∈ A),
              (if d' ∈ commonKernel φ ∧ d ∈ commonKernel φ ∧ a ∈ commonKernel φ then 1
                else 0)) +
            ∑ d ∈ D, ∑ e ∈ D,
              (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A).card *
                (if d ∈ commonKernel φ ∧ e ∈ commonKernel φ then 1 else 0)) :=
          sum_le_sum fun φ _ => Nat.mul_le_mul_left _ (add_le_add
            (card_filter_mem_mul_sum D (commonKernel φ) fun d => A.filter fun a => a + d ∈ A).le
            (sum_sum_card_plane_le A D (commonKernel φ)))
      _ = Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j * ((∑ d ∈ D, (A.filter fun a => a + d ∈ A).card) *
            (2 ^ j + (D.card - 1))) +
          Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j *
        (4 ^ j * ∑ d ∈ D, (A.filter fun a => a + d ∈ A).card +
            2 ^ j * ∑ d ∈ D, ∑ e ∈ D.erase d,
              (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A).card) := by
          rw [← hX3, ← hX2, ← mul_sum, sum_add_distrib, mul_add]
      _ < Fintype.card (W →ₗ[ZMod 2] ZMod 2) ^ j *
            (2 * (4 ^ j * D.card + 2 ^ j * (D.card * (D.card - 1)))) := by
          rw [← mul_add]
          exact mul_lt_mul_of_pos_left (by linarith) hΦpos
      _ = _ := hR.symm
  obtain ⟨φ, -, hφ⟩ := exists_lt_of_sum_lt key
  have hlt := Nat.lt_of_mul_lt_mul_left hφ
  refine ⟨φ, ?_, hlt⟩
  rw [nonempty_iff_ne_empty]
  intro he
  rw [he] at hlt
  simp at hlt

/-- The kernel averaging law: the condition of `exists_commonKernel_average_lt` gives
`|W| ≤ 4 cm (capGraph A)` through `card_le_four_mul_cm_of_average`. -/
theorem card_le_four_mul_cm_of_kernel_average (A : Finset W) (j : ℕ)
    (h : (∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card) *
          (2 ^ j + ((outerPoints A).card - 1)) +
        4 ^ j * ∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card +
        2 ^ j * ∑ d ∈ outerPoints A, ∑ e ∈ (outerPoints A).erase d,
          (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A).card <
      2 * (4 ^ j * (outerPoints A).card +
        2 ^ j * ((outerPoints A).card * ((outerPoints A).card - 1)))) :
    Fintype.card W ≤ 4 * connectedMatchingNumber (capGraph A) := by
  obtain ⟨φ, hne, hlt⟩ := exists_commonKernel_average_lt A j h
  exact card_le_four_mul_cm_of_average (zero_mem_commonKernel φ)
    (fun x hx y hy => add_mem_commonKernel hx hy)
    (fun d hd => by
      obtain ⟨hdD, hdU⟩ := mem_filter.1 hd
      exact ⟨hdU, (mem_outerPoints.1 hdD).1, (mem_outerPoints.1 hdD).2⟩)
    hne hlt.le

end Average

section OvoidFourKernel

/-- The kernel averaging condition on the fixed complete cap `ovoidFour` with one functional:
`n = 10`, `e₂ = 20`, `e₄ = 0`, `20 · 11 + 4 · 20 + 0 < 2 (4 · 10 + 2 · 90)` (`decide` on the fixed
set `ovoidFour`). -/
theorem kernel_average_condition_ovoidFour :
    (∑ d ∈ outerPoints ovoidFour, (ovoidFour.filter fun a => a + d ∈ ovoidFour).card) *
          (2 ^ 1 + ((outerPoints ovoidFour).card - 1)) +
        4 ^ 1 * ∑ d ∈ outerPoints ovoidFour, (ovoidFour.filter fun a => a + d ∈ ovoidFour).card +
        2 ^ 1 * ∑ d ∈ outerPoints ovoidFour, ∑ e ∈ (outerPoints ovoidFour).erase d,
          (ovoidFour.filter fun s => s + d ∈ ovoidFour ∧ s + e ∈ ovoidFour ∧
            s + d + e ∈ ovoidFour).card <
      2 * (4 ^ 1 * (outerPoints ovoidFour).card +
        2 ^ 1 * ((outerPoints ovoidFour).card * ((outerPoints ovoidFour).card - 1))) := by
  decide

/-- The kernel averaging law on `ovoidFour`:
`|(ZMod 2)⁴| ≤ 4 cm (capGraph ovoidFour)`. -/
theorem card_le_four_mul_cm_ovoidFour_of_kernel_average :
    Fintype.card FourSpace ≤ 4 * connectedMatchingNumber (capGraph ovoidFour) :=
  card_le_four_mul_cm_of_kernel_average ovoidFour 1 kernel_average_condition_ovoidFour

end OvoidFourKernel


section Energy

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

/-- `|T_d|² = Σ_e |P(d, e)|`: a pair `(a, a')` of `T_d` with `a + a' = e` is the point `a` of
`P(d, e)`. -/
theorem card_sq_eq_sum_card_plane (A : Finset W) (d : W) :
    (A.filter fun a => a + d ∈ A).card ^ 2 =
      ∑ e : W, (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A).card := by
  rw [sq, ← card_product, card_eq_sum_card_fiberwise (f := fun p : W × W => p.1 + p.2)
    (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
  refine sum_congr rfl fun e _ => ?_
  refine card_bij' (fun p _ => p.1) (fun s _ => (s, s + e)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
    have he : p.1 + e = p.2 := by rw [← h5, ← add_assoc, add_self_zmod_two, zero_add]
    refine ⟨h1, h2, he ▸ h3, ?_⟩
    rw [add_assoc, add_comm d e, ← add_assoc, he]
    exact h4
  · intro s hs
    simp only [mem_filter, mem_product] at hs ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hs
    refine ⟨⟨⟨h1, h2⟩, h3, ?_⟩, ?_⟩
    · rw [add_right_comm]
      exact h4
    · rw [← add_assoc, add_self_zmod_two, zero_add]
  · intro p hp
    simp only [mem_filter] at hp
    have he : p.1 + e = p.2 := by rw [← hp.2, ← add_assoc, add_self_zmod_two, zero_add]
    exact Prod.ext rfl he
  · intro s _
    rfl

omit [Module (ZMod 2) W] [Fintype W] in
/-- `P(d, 0) = T_d`. -/
theorem filter_plane_zero_eq (A : Finset W) (d : W) :
    (A.filter fun s => s + d ∈ A ∧ s + 0 ∈ A ∧ s + d + 0 ∈ A) = A.filter fun a => a + d ∈ A := by
  refine filter_congr fun s hs => ?_
  rw [add_zero, add_zero]
  exact ⟨fun h => h.1, fun h => ⟨h, hs, h⟩⟩

/-- Energy bound: `e₄ + 2 e₂ ≤ Σ_{d ∈ D} |T_d|²` (the terms `e = 0` and `e = d` of
`Σ_e |P(d, e)|` are `|T_d|` each). -/
theorem sum_card_plane_add_two_mul_le (A : Finset W) :
    ∑ d ∈ outerPoints A, ∑ e ∈ (outerPoints A).erase d,
        (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A).card +
      2 * ∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card ≤
      ∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card ^ 2 := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have hd0 : d ≠ 0 := (mem_outerPoints.1 hd).1
  have h0 : (0 : W) ∉ insert d ((outerPoints A).erase d) := fun h => by
    rcases mem_insert.1 h with h | h
    · exact hd0 h.symm
    · exact (mem_outerPoints.1 (mem_of_mem_erase h)).1 rfl
  have hd' : d ∉ (outerPoints A).erase d := fun h => ne_of_mem_erase h rfl
  rw [card_sq_eq_sum_card_plane]
  calc ∑ e ∈ (outerPoints A).erase d,
        (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A).card +
        2 * (A.filter fun a => a + d ∈ A).card
      = ∑ e ∈ insert 0 (insert d ((outerPoints A).erase d)),
          (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A).card := by
        rw [sum_insert h0, sum_insert hd', filter_plane_zero_eq, filter_plane_diag_eq]
        ring
    _ ≤ ∑ e : W, (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A).card :=
        sum_le_sum_of_subset (subset_univ _)

/-- The energy form of the kernel averaging law: with `E_D = Σ_{d ∈ D} |T_d|²`,
`e₂ (2^j + n - 1) + 4^j e₂ + 2^j E_D < 2 (4^j n + 2^j n (n - 1)) + 2 · 2^j e₂` gives
`|W| ≤ 4 cm (capGraph A)`. -/
theorem card_le_four_mul_cm_of_energy (A : Finset W) (j : ℕ)
    (h : (∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card) *
          (2 ^ j + ((outerPoints A).card - 1)) +
        4 ^ j * ∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card +
        2 ^ j * ∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card ^ 2 <
      2 * (4 ^ j * (outerPoints A).card +
        2 ^ j * ((outerPoints A).card * ((outerPoints A).card - 1))) +
        2 * 2 ^ j * ∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card) :
    Fintype.card W ≤ 4 * connectedMatchingNumber (capGraph A) := by
  refine card_le_four_mul_cm_of_kernel_average A j ?_
  have hE := Nat.mul_le_mul_left (2 ^ j) (sum_card_plane_add_two_mul_le A)
  rw [mul_add] at hE
  linarith

end Energy

end HadwigerAndPlane
