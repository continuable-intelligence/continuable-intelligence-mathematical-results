import HadwigerAndPlane.CapSectionMoments

set_option autoImplicit false

/-!
# The pencil law and a section of at most `22` points

Let `ρ` be a ZMod 2-linear map of `W` with `ρ (ρ x) = ρ x + x` and `P` a cap of the projective
space of `W` over `F₄`, `k f = sectionCount ρ P f`.

* `sum_sectionCount_annihilator` (pencil law): for a submodule `V` closed under `ρ`,
  `4 |V| ∑_(f ∈ V^⊥) k f = |W| (|P| + 3 |P ∩ V|)`: a point of `V` lies on every hyperplane
  through `V`, a point off `V` on a quarter of them.
* `sum_sectionCount_solid`: at `|W| = 4096` and `|V| = 256` (a solid of `PG(5, 4)`) the sixteen
  functionals vanishing on `V` carry `∑ k f = 4 |P| + 12 |P ∩ V|`; with `k 0 = |P|` and three
  functionals per hyperplane, the five hyperplanes through `V` carry `|P| + 4 |P ∩ V|`.
* `exists_sectionCount_lt_of_cubic` (cubic section law at threshold `m`):
  `(k - m)(k - s)(k - s - 1) ≥ 0` at every integer `k ≥ m`, so a negative moment sum gives
  `f ≠ 0` with `k f < m`.
* `exists_sectionCount_le_twenty_two`: at `|W| = 4096` every cap with `144 ≤ |P| ≤ 159` has a
  section with at most `22` points (`s = 38` on `144..151`, `s = 40` on `152..157`,
  `s = 41` on `158, 159`).
* `exists_sectionCount_eq_twenty_two`: if moreover every section of a functional `f ≠ 0` has
  at least `22` points, some section has exactly `22`.

Double counting over the functionals vanishing on a submodule, and a cubic certificate in the
moments of `CapSectionMoments`.
-/

namespace HadwigerAndPlane

open Finset

section SectionPencil

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- A submodule closed under `ρ` and not containing `p` meets `⟨p⟩` in `0`. -/
theorem inf_fourLine_eq_bot_of_notMem (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V) {p : W} (hp : p ∉ V) :
    V ⊓ fourLine ρ p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  rw [Submodule.mem_inf] at hx
  exact hp (fourLine_le ρ hV hx.1 (mem_fourLine_of_mem ρ hρ hx.2 hx0))

/-- Adding `⟨p⟩`, `p ∉ V`, to a submodule `V` closed under `ρ` multiplies its size by `4`. -/
theorem natCard_sup_fourLine [Finite W] (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {V : Submodule (ZMod 2) W} (hV : ∀ v ∈ V, ρ v ∈ V) {p : W} (hp : p ∉ V) :
    Nat.card ↥(V ⊔ fourLine ρ p) = 4 * Nat.card V := by
  have hp0 : p ≠ 0 := fun h => hp (h ▸ V.zero_mem)
  rw [natCard_submodule_eq_two_pow, natCard_submodule_eq_two_pow,
    finrank_sup_of_inf_eq_bot (inf_fourLine_eq_bot_of_notMem ρ hρ hV hp),
    finrank_fourLine ρ hρ hp0, pow_add]
  ring

variable [Fintype W] [Fintype (Module.Dual (ZMod 2) W)]

open Classical in
/-- Pencil law: for a submodule `V` closed under `ρ`,
`4 |V| ∑_(f ∈ V^⊥) k f = |W| (|P| + 3 |P ∩ V|)`. -/
theorem sum_sectionCount_annihilator (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V) :
    (∑ f ∈ univ.filter (fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0),
        sectionCount ρ P f) * (4 * Nat.card V) =
      Fintype.card W * (P.card + 3 * (P.filter fun p => p ∈ V).card) := by
  have : Finite W := Finite.of_fintype W
  set A := univ.filter (fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0) with hA
  have e : ∑ f ∈ A, sectionCount ρ P f =
      ∑ p ∈ P, (A.filter fun f => f p = 0 ∧ f (ρ p) = 0).card := by
    unfold sectionCount
    simp only [card_filter]
    exact sum_comm
  have hterm : ∀ p ∈ P, (A.filter fun f => f p = 0 ∧ f (ρ p) = 0).card * (4 * Nat.card V) =
      Fintype.card W * (1 + 3 * (if p ∈ V then 1 else 0)) := by
    intro p hp
    by_cases hpV : p ∈ V
    · have hfa : A.filter (fun f => f p = 0 ∧ f (ρ p) = 0) = A := by
        apply filter_true_of_mem
        intro f hf
        rw [hA, mem_filter] at hf
        exact ⟨hf.2 p hpV, hf.2 (ρ p) (hV p hpV)⟩
      rw [hfa, if_pos hpV, ← card_filter_dual_mul_natCard V]
      ring
    · have hfa : A.filter (fun f => f p = 0 ∧ f (ρ p) = 0) =
          univ.filter (fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V ⊔ fourLine ρ p, f v = 0) := by
        rw [hA, filter_filter]
        apply filter_congr
        intro f _
        rw [forall_sup_iff, forall_fourLine_iff]
      have h := card_filter_dual_mul_natCard (W := W) (V ⊔ fourLine ρ p)
      rw [natCard_sup_fourLine ρ hρ hV hpV] at h
      rw [hfa, if_neg hpV, mul_zero, add_zero, mul_one]
      exact h
  rw [e, sum_mul, sum_congr rfl hterm, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul,
    mul_one, ← mul_sum, ← card_filter]

open Classical in
/-- At `|W| = 4096` and `|V| = 256` (a solid of `PG(5, 4)` closed under `ρ`), the sixteen
functionals vanishing on `V` carry `∑ k f = 4 |P| + 12 |P ∩ V|`. -/
theorem sum_sectionCount_solid (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (V : Submodule (ZMod 2) W) (hV : ∀ v ∈ V, ρ v ∈ V)
    (hW : Fintype.card W = 4096) (hV256 : Nat.card V = 256) :
    ∑ f ∈ univ.filter (fun f : Module.Dual (ZMod 2) W => ∀ v ∈ V, f v = 0),
        sectionCount ρ P f = 4 * P.card + 12 * (P.filter fun p => p ∈ V).card := by
  have h := sum_sectionCount_annihilator (P := P) ρ hρ V hV
  rw [hV256, hW] at h
  omega

omit [Fintype (Module.Dual (ZMod 2) W)] in
/-- Cubic section law at threshold `m`: if
`|W| ((x)_3 - 4 (2s + m - 2)(x)_2 + 16 (s² - s + 2ms) x - 64 m s (s + 1))`
`< 64 (x - m)(x - s)(x - s - 1)` at `x = |P|`, some functional `f ≠ 0` has
`sectionCount ρ P f < m`: the moment sum of `(k - m)(k - s)(k - s - 1)` over `f ≠ 0` is
negative, and the summand is `≥ 0` at integers `k ≥ m`. -/
theorem exists_sectionCount_lt_of_cubic (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q) (m : ℕ) (s : ℤ)
    (hneg : (Fintype.card W : ℤ) * ((P.card : ℤ) * (P.card - 1) * (P.card - 2) -
        4 * (2 * s + m - 2) * ((P.card : ℤ) * (P.card - 1)) +
        16 * (s ^ 2 - s + 2 * m * s) * P.card - 64 * m * s * (s + 1)) <
      64 * (((P.card : ℤ) - m) * (P.card - s) * (P.card - s - 1))) :
    ∃ f : Module.Dual (ZMod 2) W, f ≠ 0 ∧ sectionCount ρ P f < m := by
  have : Finite (Module.Dual (ZMod 2) W) :=
    Finite.of_injective (fun g : Module.Dual (ZMod 2) W => (g : W → ZMod 2))
      fun a b h => LinearMap.ext (congrFun h)
  let _ : Fintype (Module.Dual (ZMod 2) W) := Fintype.ofFinite _
  by_contra hno
  push Not at hno
  set K : Module.Dual (ZMod 2) W → ℤ := fun f => (sectionCount ρ P f : ℤ) with hK
  have hφ : ∀ f : Module.Dual (ZMod 2) W, f ≠ 0 →
      0 ≤ (K f - m) * (K f - s) * (K f - s - 1) := by
    intro f hf
    have hm : (m : ℤ) ≤ K f := by
      have := hno f hf
      simp only [hK]
      exact_mod_cast this
    have hn : 0 ≤ (K f - s) * (K f - s - 1) := by
      rcases le_or_gt (K f - s) 0 with h | h
      · nlinarith
      · nlinarith
    have h1 : 0 ≤ K f - m := by linarith
    rw [mul_assoc]
    exact mul_nonneg h1 hn
  have hK0 : K 0 = P.card := by
    simp only [hK, sectionCount, LinearMap.zero_apply, and_self, filter_true_of_mem,
      implies_true]
  have c0 : ∑ _f : Module.Dual (ZMod 2) W, (1 : ℤ) = Fintype.card W := by
    rw [sum_const, card_univ_dual, nsmul_eq_mul, mul_one]
  have c1 : 4 * ∑ f : Module.Dual (ZMod 2) W, K f = (P.card : ℤ) * Fintype.card W := by
    have := sum_sectionCount ρ hρ hP0
    have h := congrArg (fun n : ℕ => (n : ℤ)) this
    push_cast at h
    simp only [hK]
    linarith
  have c2 : 16 * ∑ f : Module.Dual (ZMod 2) W, K f * (K f - 1) =
      (P.card : ℤ) * (P.card - 1) * Fintype.card W := by
    have := sum_sectionCount_pair ρ hρ hP0 hPdist
    have h := congrArg (fun n : ℕ => (n : ℤ)) this
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at h
    rw [← cast_mul_sub_one P.card]
    simp only [hK, ← cast_mul_sub_one]
    push_cast at h ⊢
    linarith
  have c3 : 64 * ∑ f : Module.Dual (ZMod 2) W, K f * (K f - 1) * (K f - 2) =
      (P.card : ℤ) * (P.card - 1) * (P.card - 2) * Fintype.card W := by
    have := sum_sectionCount_triple ρ hρ hP0 hPdist hPcap
    have h := congrArg (fun n : ℕ => (n : ℤ)) this
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at h
    rw [← cast_mul_sub_one_mul_sub_two P.card]
    simp only [hK, ← cast_mul_sub_one_mul_sub_two]
    push_cast at h ⊢
    linarith
  have hexp : ∑ f : Module.Dual (ZMod 2) W, (K f - m) * (K f - s) * (K f - s - 1) =
      ∑ f : Module.Dual (ZMod 2) W, K f * (K f - 1) * (K f - 2) -
        (2 * s + m - 2) * ∑ f : Module.Dual (ZMod 2) W, K f * (K f - 1) +
        (s ^ 2 - s + 2 * m * s) * ∑ f : Module.Dual (ZMod 2) W, K f -
        m * s * (s + 1) * ∑ _f : Module.Dual (ZMod 2) W, (1 : ℤ) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun f _ => by ring
  have hge : (K 0 - m) * (K 0 - s) * (K 0 - s - 1) ≤
      ∑ f : Module.Dual (ZMod 2) W, (K f - m) * (K f - s) * (K f - s - 1) := by
    rw [← add_sum_erase _ _ (mem_univ (0 : Module.Dual (ZMod 2) W))]
    have : 0 ≤ ∑ f ∈ univ.erase (0 : Module.Dual (ZMod 2) W),
        (K f - m) * (K f - s) * (K f - s - 1) :=
      sum_nonneg fun f hf => hφ f (mem_erase.1 hf).1
    linarith
  rw [hK0] at hge
  have key : 64 * ∑ f : Module.Dual (ZMod 2) W, (K f - m) * (K f - s) * (K f - s - 1) =
      (Fintype.card W : ℤ) * ((P.card : ℤ) * (P.card - 1) * (P.card - 2) -
        4 * (2 * s + m - 2) * ((P.card : ℤ) * (P.card - 1)) +
        16 * (s ^ 2 - s + 2 * m * s) * P.card - 64 * m * s * (s + 1)) := by
    rw [hexp]
    linear_combination c3 - 4 * (2 * s + m - 2) * c2 + 16 * (s ^ 2 - s + 2 * m * s) * c1 -
      64 * m * s * (s + 1) * c0
  linarith

omit [Fintype (Module.Dual (ZMod 2) W)] in
/-- At `|W| = 4096` (the space of `PG(5, 4)`): every cap `P` with `144 ≤ |P| ≤ 159` has a
functional `f ≠ 0` with `sectionCount ρ P f ≤ 22`, by the cubic section law at threshold `23`
(`s = 38` on `144..151`, `s = 40` on `152..157`, `s = 41` on `158, 159`). -/
theorem exists_sectionCount_le_twenty_two (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hW : Fintype.card W = 4096) (hP1 : 144 ≤ P.card) (hP2 : P.card ≤ 159) :
    ∃ f : Module.Dual (ZMod 2) W, f ≠ 0 ∧ sectionCount ρ P f ≤ 22 := by
  have hx1 : (144 : ℤ) ≤ (P.card : ℤ) := by exact_mod_cast hP1
  have hx2 : (P.card : ℤ) ≤ 159 := by exact_mod_cast hP2
  suffices h : ∃ f : Module.Dual (ZMod 2) W, f ≠ 0 ∧ sectionCount ρ P f < 23 by
    obtain ⟨f, hf, hk⟩ := h
    exact ⟨f, hf, by omega⟩
  rcases le_or_gt (P.card : ℤ) 151 with h1 | h1
  · refine exists_sectionCount_lt_of_cubic ρ hρ hP0 hPdist hPcap 23 38 ?_
    rw [hW]
    push_cast
    set x : ℤ := (P.card : ℤ)
    have ha : 0 ≤ x - 144 := by linarith
    have hb : 0 ≤ 151 - x := by linarith
    have hc : 0 ≤ x - 80 := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) hc, sq_nonneg (866 * x - 131577)]
  rcases le_or_gt (P.card : ℤ) 157 with h2 | h2
  · refine exists_sectionCount_lt_of_cubic ρ hρ hP0 hPdist hPcap 23 40 ?_
    rw [hW]
    push_cast
    set x : ℤ := (P.card : ℤ)
    have ha : 0 ≤ x - 152 := by linarith
    have hb : 0 ≤ 157 - x := by linarith
    have hc : 0 ≤ x - 80 := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) hc, sq_nonneg (958 * x - 147763)]
  · refine exists_sectionCount_lt_of_cubic ρ hρ hP0 hPdist hPcap 23 41 ?_
    rw [hW]
    push_cast
    set x : ℤ := (P.card : ℤ)
    have ha : 0 ≤ x - 158 := by linarith
    have hb : 0 ≤ 159 - x := by linarith
    have hc : 0 ≤ x - 80 := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) hc, sq_nonneg (x - 158)]

omit [Fintype (Module.Dual (ZMod 2) W)] in
/-- At `|W| = 4096`: a cap `P` with `144 ≤ |P| ≤ 159` all of whose sections of functionals
`f ≠ 0` have at least `22` points has a section with exactly `22` points. -/
theorem exists_sectionCount_eq_twenty_two (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hW : Fintype.card W = 4096) (hP1 : 144 ≤ P.card) (hP2 : P.card ≤ 159)
    (hcls : ∀ f : Module.Dual (ZMod 2) W, f ≠ 0 → 22 ≤ sectionCount ρ P f) :
    ∃ f : Module.Dual (ZMod 2) W, f ≠ 0 ∧ sectionCount ρ P f = 22 := by
  obtain ⟨f, hf, hk⟩ := exists_sectionCount_le_twenty_two ρ hρ hP0 hPdist hPcap hW hP1 hP2
  exact ⟨f, hf, le_antisymm hk (hcls f hf)⟩

end SectionPencil

end HadwigerAndPlane
