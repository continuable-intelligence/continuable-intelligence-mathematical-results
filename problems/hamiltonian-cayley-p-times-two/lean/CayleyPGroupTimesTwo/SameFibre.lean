import CayleyPGroupTimesTwo.FrattiniCentral
import CayleyPGroupTimesTwo.CentralEven

set_option autoImplicit false

/-!
# Two labels of one `K × 1`-coset are `x` and `x⁻¹` with `x` odd

For an odd prime `p`, a finite `p`-group `P`, a normal `K ≤ Φ(P)` and an irredundant generating
set `S` of `P × C2`, two distinct labels `x ≠ y` of `S ∪ S⁻¹` with `x⁻¹ y ∈ K × 1` satisfy
`y = x⁻¹`, `x.1 ∈ K` and `x.2 = ζ`.

* **`eq_top_of_sup_prod_bot`**: `H ⊔ (K × 1) = ⊤ → H = ⊤` for `K ≤ Φ(P)` normal: with
  `(a, 1) = h l` (`Subgroup.mem_sup_of_normal_right`) the first coordinates of `H ∩ (P × 1)` and
  `K` generate `P`, so `H ⊇ P × 1` by `frattini_nongenerating`, and `H ⊇ K × 1`.
* **`closure_diff_eq_top_of_mem_sup`**: a label `t ∈ closure (S \ {t}) ⊔ (K × 1)` is redundant.
* **`eq_inv_of_sameFibre`**, **`forall_eq_inv_of_sameFibre`** (the same with its quantifier
  prefix): distinct base labels give a redundant one; the same base label gives `y = x⁻¹`, then
  `x.1 ^ 2 ∈ K` and `x.1 ∈ K` since `x.1` has odd order, and `x.2 = 1` would put the label in
  `K × 1`.
* **`closure_irredundant_of_connected`**: the hypotheses of `NoLiftRemainderMin` give those of
  `eq_inv_of_sameFibre`.

Uniform in `p`, `P`, `K` and `S`; no enumeration of labels or groups.
-/

namespace CayleyPGroupTimesTwo

open Subgroup

section SameFibre

variable {P : Type} [Group P]

/-- **A subgroup of `P × C2` generating together with `K × 1`, `K ≤ Φ(P)` normal, is everything.**
-/
theorem eq_top_of_sup_prod_bot [Finite P] (K : Subgroup P) (hKn : K.Normal)
    (hK : K ≤ frattini P) (H : Subgroup (P × C2)) (hH : H ⊔ K.prod ⊥ = ⊤) : H = ⊤ := by
  have hLn : (K.prod (⊥ : Subgroup C2)).Normal := by
    have := hKn
    infer_instance
  have hP : ∀ a : P, ((a, 1) : P × C2) ∈ H := by
    have hHP : H.comap (MonoidHom.inl P C2) ⊔ K = ⊤ := by
      rw [eq_top_iff]
      intro a _
      have ha : ((a, 1) : P × C2) ∈ H ⊔ K.prod ⊥ := by rw [hH]; exact Subgroup.mem_top _
      obtain ⟨y, hy, z, hz, hyz⟩ := (Subgroup.mem_sup_of_normal_right).1 ha
      rw [Subgroup.mem_prod, Subgroup.mem_bot] at hz
      have hy2 : y.2 = 1 := by
        have h2 := congrArg Prod.snd hyz
        simp only [Prod.snd_mul, hz.2, mul_one] at h2
        exact h2
      have hyP : y.1 ∈ H.comap (MonoidHom.inl P C2) := by
        rw [Subgroup.mem_comap, MonoidHom.inl_apply]
        have hy' : ((y.1, 1) : P × C2) = y := Prod.ext rfl hy2.symm
        rw [hy']
        exact hy
      have ha1 : a = y.1 * z.1 := by
        have h1 := congrArg Prod.fst hyz
        simp only [Prod.fst_mul] at h1
        exact h1.symm
      rw [ha1]
      exact Subgroup.mul_mem_sup hyP hz.1
    have hHP' : H.comap (MonoidHom.inl P C2) ⊔ frattini P = ⊤ := by
      rw [eq_top_iff, ← hHP]
      exact sup_le_sup_left hK _
    have htop := frattini_nongenerating hHP'
    intro a
    have ha : a ∈ H.comap (MonoidHom.inl P C2) := by rw [htop]; exact Subgroup.mem_top a
    rw [Subgroup.mem_comap, MonoidHom.inl_apply] at ha
    exact ha
  have hLH : K.prod ⊥ ≤ H := by
    intro z hz
    rw [Subgroup.mem_prod, Subgroup.mem_bot] at hz
    have hz' : z = (z.1, 1) := Prod.ext rfl hz.2
    rw [hz']
    exact hP z.1
  rw [← hH]
  exact (sup_eq_left.2 hLH).symm

/-- **A label in `closure (S \ {t}) ⊔ (K × 1)` is redundant.** -/
theorem closure_diff_eq_top_of_mem_sup [Finite P] (K : Subgroup P) (hKn : K.Normal)
    (hK : K ≤ frattini P)
    {S : Set (P × C2)} (hS : Subgroup.closure S = ⊤) {t : P × C2}
    (ht : t ∈ Subgroup.closure (S \ {t}) ⊔ K.prod ⊥) : Subgroup.closure (S \ {t}) = ⊤ := by
  apply eq_top_of_sup_prod_bot K hKn hK
  rw [eq_top_iff, ← hS, Subgroup.closure_le]
  intro u hu
  by_cases hut : u = t
  · rw [hut]
    exact ht
  · exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨hu, hut⟩)

/-- An element of odd order whose square lies in a subgroup lies in it. -/
theorem mem_of_mul_self_mem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hP : IsPGroup p P)
    (K : Subgroup P) {a : P} (ha : a * a ∈ K) : a ∈ K := by
  obtain ⟨m, hm⟩ := odd_orderOf_of_isPGroup hp hp2 hP a
  have hx1 : a = (a * a) ^ (m + 1) := by
    rw [← pow_two, ← pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by ring, pow_succ, ← hm,
      pow_orderOf_eq_one, one_mul]
  rw [hx1]
  exact K.pow_mem ha (m + 1)

/-- **Two labels in one `K × 1`-coset** are `x` and `x⁻¹`, with `x.1 ∈ K` and `x.2 = ζ`. -/
theorem eq_inv_of_sameFibre {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) [Finite P] (hP : IsPGroup p P)
    (K : Subgroup P) (hKn : K.Normal) (hK : K ≤ frattini P) (S : Set (P × C2))
    (hS : Subgroup.closure S = ⊤) (hirr : ∀ x ∈ S, Subgroup.closure (S \ {x}) ≠ ⊤)
    (x y : P × C2) (hx : x ∈ S ∨ x⁻¹ ∈ S) (hy : y ∈ S ∨ y⁻¹ ∈ S) (hxy : x ≠ y)
    (hk : x⁻¹ * y ∈ K.prod ⊥) : y = x⁻¹ ∧ x.1 ∈ K ∧ x.2 = zeta := by
  obtain ⟨s, hsS, hxs⟩ : ∃ s ∈ S, x = s ∨ x = s⁻¹ := by
    rcases hx with h | h
    · exact ⟨x, h, Or.inl rfl⟩
    · exact ⟨x⁻¹, h, Or.inr (inv_inv x).symm⟩
  obtain ⟨t, htS, hyt⟩ : ∃ t ∈ S, y = t ∨ y = t⁻¹ := by
    rcases hy with h | h
    · exact ⟨y, h, Or.inl rfl⟩
    · exact ⟨y⁻¹, h, Or.inr (inv_inv y).symm⟩
  have hyx : y = x⁻¹ := by
    by_cases hst : s = t
    · subst hst
      rcases hxs with rfl | rfl <;> rcases hyt with rfl | rfl
      · exact absurd rfl hxy
      · rfl
      · exact (inv_inv _).symm
      · exact absurd rfl hxy
    · exfalso
      apply hirr t htS
      apply closure_diff_eq_top_of_mem_sup K hKn hK hS
      have hxC : x ∈ Subgroup.closure (S \ {t}) := by
        have hs' : s ∈ Subgroup.closure (S \ {t}) := Subgroup.subset_closure ⟨hsS, hst⟩
        rcases hxs with rfl | rfl
        · exact hs'
        · exact Subgroup.inv_mem _ hs'
      have hyC : y ∈ Subgroup.closure (S \ {t}) ⊔ K.prod ⊥ := by
        have hy' : y = x * (x⁻¹ * y) := (mul_inv_cancel_left x y).symm
        rw [hy']
        exact Subgroup.mul_mem_sup hxC hk
      rcases hyt with rfl | rfl
      · exact hyC
      · have hinv := Subgroup.inv_mem _ hyC
        rwa [inv_inv] at hinv
  have hxK : x.1 ∈ K := by
    rw [hyx, Subgroup.mem_prod] at hk
    have h1 := K.inv_mem hk.1
    simp only [Prod.fst_mul, Prod.fst_inv, ← mul_inv_rev, inv_inv] at h1
    exact mem_of_mul_self_mem hp hp2 hP K h1
  refine ⟨hyx, hxK, ?_⟩
  rcases C2_eq_one_or_zeta x.2 with h1 | hz
  · exfalso
    have hxL : x ∈ K.prod (⊥ : Subgroup C2) :=
      Subgroup.mem_prod.2 ⟨hxK, by rw [h1]; exact Subgroup.one_mem _⟩
    have hsL : s ∈ K.prod (⊥ : Subgroup C2) := by
      rcases hxs with rfl | rfl
      · exact hxL
      · have hinv := Subgroup.inv_mem _ hxL
        rwa [inv_inv] at hinv
    exact hirr s hsS (closure_diff_eq_top_of_mem_sup K hKn hK hS (Subgroup.mem_sup_right hsL))
  · exact hz

/-- `eq_inv_of_sameFibre` with its quantifier prefix. -/
theorem forall_eq_inv_of_sameFibre : ∀ p, p.Prime → p ≠ 2 → ∀ (P : Type) [Group P] [Finite P],
    IsPGroup p P → ∀ K : Subgroup P, K.Normal → K ≤ frattini P → ∀ S : Set (P × C2),
      Subgroup.closure S = ⊤ → (∀ x ∈ S, Subgroup.closure (S \ {x}) ≠ ⊤) →
        ∀ x y : P × C2, (x ∈ S ∨ x⁻¹ ∈ S) → (y ∈ S ∨ y⁻¹ ∈ S) → x ≠ y →
          x⁻¹ * y ∈ K.prod ⊥ → y = x⁻¹ ∧ x.1 ∈ K ∧ x.2 = zeta :=
  fun _ hp hp2 _ _ _ hP K hKn hK S hS hirr x y hx hy hxy hk =>
    eq_inv_of_sameFibre hp hp2 hP K hKn hK S hS hirr x y hx hy hxy hk

/-- **The hypotheses of `NoLiftRemainderMin` give those of `eq_inv_of_sameFibre`.** -/
theorem closure_irredundant_of_connected {G : Type} [Group G] (S : Set G)
    (hconn : (SimpleGraph.mulCayley S).Connected)
    (hmin : ∀ x ∈ S, ¬ (SimpleGraph.mulCayley (S \ {x})).Connected) :
    Subgroup.closure S = ⊤ ∧ ∀ x ∈ S, Subgroup.closure (S \ {x}) ≠ ⊤ :=
  ⟨(connected_iff_closure_eq_top S).1 hconn,
    fun x hx h => hmin x hx ((connected_iff_closure_eq_top (S \ {x})).2 h)⟩

end SameFibre

end CayleyPGroupTimesTwo
