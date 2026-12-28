import HadwigerAndPlane.CapPlaneMoments

set_option autoImplicit false

/-!
# Order-three collineations of a 2-saturated cap: the eigenspace split

Let ρ be a ZMod 2-linear map of W with ρ (ρ x) = ρ x + x (the scalar ω of F₄) and h a
ZMod 2-linear map with h ∘ ρ = ρ ∘ h and h³ = 1. The polynomial x³ - 1 has the three simple roots
1, ω, ω² in F₄, and the three parts

  a x = x + h x + h² x,  b x = x + ρ² h x + ρ h² x,  c x = x + ρ h x + ρ² h² x

satisfy x = a x + b x + c x, h (a x) = a x, h (b x) = ρ (b x), h (c x) = ρ² (c x).

A cap is a finset P of vectors on pairwise distinct lines ⟨p⟩ = span {p, ρ p} (hPdist) with no
three on one line ⟨p⟩ + ⟨q⟩ (hPcap). A secant through x is a pair p ≠ q of P with
x ∈ ⟨p⟩ + ⟨q⟩; P is 2-saturated when every x ≠ 0 on no ⟨p⟩, p ∈ P, lies on two secants given by
distinct unordered pairs. h preserves P when every point of P is sent to a point of P.

* map_not_mem_fourLine_of_eigenParts (moved law): a y ≠ 0 and b y ≠ 0 give h y ∉ ⟨y⟩.
* eigenPart_eq_zero_of_mem_cap (orbit law): if c = 0, a point p of an h-invariant cap has
  a p = 0 or b p = 0; otherwise ⟨p⟩, ⟨h p⟩, ⟨h² p⟩ are three points of the cap on one line,
  since h² p = ρ p + ρ² h p.
* not_twoSaturated_of_skew (skew law): a cap inside the union of two ρ-closed subspaces A, B
  with A ⊓ B = ⊥ is not 2-saturated: for nonzero u ∈ A, v ∈ B the point u + v is off the cap and
  every secant through it has one end on ⟨u⟩ and one on ⟨v⟩, so there is at most one.
* eigen_ne_bot_of_twoSaturated: an h that moves some point and preserves a 2-saturated cap has
  all three eigenspaces nonzero.

At |W| = 1024 (PG(4, 4)) the eigenvalue types with a zero eigenspace, (4,1,0) and (3,2,0), so
stabilise no 2-saturated cap of any size; the types left are (3,1,1) and (2,2,1). The scalar
h = ρ commutes with ρ, has ρ³ = 1 (rho_rho_rho) and fixes every point (map_mem_fourLine); the
hypothesis that h moves a point excludes it and its square.
-/

namespace HadwigerAndPlane

section OrderThreeSplit

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- ρ³ = 1. -/
theorem rho_rho_rho (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) (x : W) :
    ρ (ρ (ρ x)) = x := by
  rw [hρ, hρ]
  abel_nf
  simp only [← Int.cast_smul_eq_zsmul (ZMod 2)]
  reduce_mod_char
  simp

/-- 1 + ω + ω² = 0: x + ρ x + ρ² x = 0. -/
theorem add_rho_add_rho_rho (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) (x : W) :
    x + ρ x + ρ (ρ x) = 0 := by
  rw [hρ]
  abel_nf
  simp only [← Int.cast_smul_eq_zsmul (ZMod 2)]
  reduce_mod_char
  simp

/-- ρ fixes no nonzero vector. -/
theorem eq_zero_of_rho_eq_self (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {z : W}
    (hz : ρ z = z) : z = 0 := by
  have h1 := hρ z
  rw [hz, hz, add_self_zmod_two] at h1
  exact h1

/-- ρ kills no nonzero vector. -/
theorem eq_zero_of_rho_eq_zero (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {z : W}
    (hz : ρ z = 0) : z = 0 := by
  have h1 := hρ z
  rw [hz, map_zero, zero_add] at h1
  exact h1.symm

/-- ρ is injective. -/
theorem eq_of_rho_eq (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {y z : W}
    (hyz : ρ y = ρ z) : y = z := by
  have h0 : y + z = 0 := by
    apply eq_zero_of_rho_eq_zero ρ hρ
    rw [map_add, hyz, add_self_zmod_two]
  exact eq_of_add_eq_zero_of_two h0

/-- h maps the line ⟨q⟩ into the line ⟨h q⟩. -/
theorem map_mem_fourLine_map (ρ h : W →ₗ[ZMod 2] W) (hhρ : ∀ x, h (ρ x) = ρ (h x)) {q x : W}
    (hx : x ∈ fourLine ρ q) : h x ∈ fourLine ρ (h q) := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
  rw [map_add, map_smul, map_smul, hhρ]
  exact (fourLine ρ (h q)).add_mem ((fourLine ρ (h q)).smul_mem a (mem_fourLine_self ρ (h q)))
    ((fourLine ρ (h q)).smul_mem b (map_mem_fourLine ρ (h q)))

/-- The three eigen-parts sum to x. -/
theorem eigenPart_sum (ρ h : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) (x : W) :
    (x + h x + h (h x)) + (x + ρ (ρ (h x)) + ρ (h (h x))) + (x + ρ (h x) + ρ (ρ (h (h x)))) =
      x := by
  simp only [hρ]
  abel_nf
  simp only [← Int.cast_smul_eq_zsmul (ZMod 2)]
  reduce_mod_char
  simp

/-- The part a x is fixed by h. -/
theorem map_eigenPart_one (h : W →ₗ[ZMod 2] W) (hh3 : ∀ x, h (h (h x)) = x) (x : W) :
    h (x + h x + h (h x)) = x + h x + h (h x) := by
  rw [map_add, map_add, hh3]
  abel

/-- The part b x is an eigenvector of eigenvalue ω. -/
theorem map_eigenPart_rho (ρ h : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x) (x : W) :
    h (x + ρ (ρ (h x)) + ρ (h (h x))) = ρ (x + ρ (ρ (h x)) + ρ (h (h x))) := by
  simp only [map_add, hhρ, hh3, rho_rho_rho ρ hρ]
  abel

/-- The part c x is an eigenvector of eigenvalue ω². -/
theorem map_eigenPart_rho_sq (ρ h : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x) (x : W) :
    h (x + ρ (h x) + ρ (ρ (h (h x)))) = ρ (ρ (x + ρ (h x) + ρ (ρ (h (h x))))) := by
  simp only [map_add, hhρ, hh3, rho_rho_rho ρ hρ]
  abel

/-- Moved law: a vector with a y ≠ 0 and b y ≠ 0 is moved off its point, h y ∉ ⟨y⟩. -/
theorem map_not_mem_fourLine_of_eigenParts (ρ h : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x) {y : W}
    (ha : y + h y + h (h y) ≠ 0) (hb : y + ρ (ρ (h y)) + ρ (h (h y)) ≠ 0) :
    h y ∉ fourLine ρ y := by
  intro hy
  obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.1 hy
  rcases zmodTwo_cases α with rfl | rfl <;> rcases zmodTwo_cases β with rfl | rfl
  · simp only [zero_smul, add_zero] at hαβ
    have hy0 : y = 0 := by rw [← hh3 y, ← hαβ, map_zero, map_zero]
    apply ha
    rw [hy0, map_zero, map_zero, add_zero, add_zero]
  · simp only [zero_smul, one_smul, zero_add] at hαβ
    apply ha
    rw [← hαβ, hhρ, ← hαβ]
    exact add_rho_add_rho_rho ρ hρ y
  · simp only [zero_smul, one_smul, add_zero] at hαβ
    apply hb
    rw [← hαβ, ← hαβ, add_right_comm]
    exact add_rho_add_rho_rho ρ hρ y
  · simp only [one_smul] at hαβ
    have e : h y = ρ (ρ y) := by rw [hρ, ← hαβ, add_comm]
    have e2 : h (h y) = ρ y := by rw [e, hhρ, hhρ, e, rho_rho_rho ρ hρ]
    apply ha
    rw [e2, e, add_right_comm]
    exact add_rho_add_rho_rho ρ hρ y

/-- Orbit law: with c = 0, a point p of a cap preserved by h has a p = 0 or b p = 0. Otherwise
⟨p⟩, ⟨h p⟩, ⟨h² p⟩ are three distinct points of the cap and h² p = ρ p + ρ² h p puts the third
on the line of the first two. -/
theorem eigenPart_eq_zero_of_mem_cap (ρ h : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x)
    (hc : ∀ x, x + ρ (h x) + ρ (ρ (h (h x))) = 0) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q) {p : W} (hp : p ∈ P) :
    p + h p + h (h p) = 0 ∨ p + ρ (ρ (h p)) + ρ (h (h p)) = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨ha, hb⟩ := hne
  obtain ⟨q1, hq1, hpq1⟩ := hinv p hp
  obtain ⟨q2, hq2, hq12⟩ := hinv q1 hq1
  have hp0 : p ≠ 0 := fun h0 => hP0 (h0 ▸ hp)
  have hhp0 : h p ≠ 0 := fun h0 => hp0 (by rw [← hh3 p, h0, map_zero, map_zero])
  have hhhp0 : h (h p) ≠ 0 := fun h0 => hp0 (by rw [← hh3 p, h0, map_zero])
  have hmove := map_not_mem_fourLine_of_eigenParts ρ h hρ hhρ hh3 ha hb
  have ha' : h p + h (h p) + h (h (h p)) ≠ 0 := by
    have e : h p + h (h p) + p = p + h p + h (h p) := by abel
    rw [hh3, e]
    exact ha
  have hb' : h p + ρ (ρ (h (h p))) + ρ (h (h (h p))) ≠ 0 := by
    have e : h p + ρ (ρ (h (h p))) + ρ (h (h (h p))) = ρ (p + ρ (ρ (h p)) + ρ (h (h p))) := by
      simp only [map_add, hh3, rho_rho_rho ρ hρ]
      abel
    rw [e]
    exact fun h0 => hb (eq_zero_of_rho_eq_zero ρ hρ h0)
  have hmove' := map_not_mem_fourLine_of_eigenParts ρ h hρ hhρ hh3 ha' hb'
  have hlineM : ∀ {r : W}, ∀ y ∈ fourLine ρ r, ρ y ∈ fourLine ρ r :=
    fun y hy => map_mem_fourLine_of_mem ρ hρ hy
  have hq1mem : q1 ∈ fourLine ρ (h p) := mem_fourLine_of_mem ρ hρ hpq1 hhp0
  have hhh : h (h p) ∈ fourLine ρ q2 :=
    fourLine_le ρ hlineM hq12 (map_mem_fourLine_map ρ h hhρ hpq1)
  have hne01 : p ≠ q1 := by
    rintro rfl
    exact hmove hpq1
  have hne12 : q1 ≠ q2 := by
    rintro rfl
    exact hmove' (fourLine_le ρ hlineM hq1mem hhh)
  have hne02 : p ≠ q2 := by
    rintro rfl
    have h1 := map_mem_fourLine_map ρ h hhρ hhh
    rw [hh3] at h1
    exact hmove (mem_fourLine_of_mem ρ hρ h1 hp0)
  have hcol : h (h p) = ρ p + ρ (ρ (h p)) := by
    have e := congrArg ρ (hc p)
    rw [map_add, map_add, rho_rho_rho ρ hρ, map_zero] at e
    exact (eq_of_add_eq_zero_of_two e).symm
  have hline : h (h p) ∈ fourLine ρ p ⊔ fourLine ρ q1 := by
    rw [hcol]
    exact Submodule.add_mem_sup (map_mem_fourLine ρ p) (hlineM _ (hlineM _ hpq1))
  exact hPcap p hp q1 hq1 q2 hq2 hne01 hne02 hne12 (mem_sup_of_mem_fourLine ρ hρ hhh hhhp0 hline)

/-- A line ⟨p⟩ + ⟨q⟩ through u + v, with u ∈ A and v ∈ B nonzero, A ⊓ B = ⊥ and p, q ∈ A ∪ B,
has one end on ⟨u⟩ and the other on ⟨v⟩. -/
theorem mem_fourLine_of_mem_sup_skew (ρ : W →ₗ[ZMod 2] W) {A B : Submodule (ZMod 2) W}
    (hA : ∀ y ∈ A, ρ y ∈ A) (hB : ∀ y ∈ B, ρ y ∈ B) (hAB : A ⊓ B = ⊥) {u v p q : W}
    (hu : u ∈ A) (hv : v ∈ B) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hp : p ∈ A ∨ p ∈ B)
    (hq : q ∈ A ∨ q ∈ B) (hx : u + v ∈ fourLine ρ p ⊔ fourLine ρ q) :
    (u ∈ fourLine ρ p ∧ v ∈ fourLine ρ q) ∨ (u ∈ fourLine ρ q ∧ v ∈ fourLine ρ p) := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hx
  have hinter : ∀ w, w ∈ A → w ∈ B → w = 0 := fun w hwA hwB => by
    have hw : w ∈ A ⊓ B := Submodule.mem_inf.2 ⟨hwA, hwB⟩
    rwa [hAB, Submodule.mem_bot] at hw
  have e1 : u + y = v + z := by
    calc u + y = u + y + (z + z) := by rw [add_self_zmod_two, add_zero]
      _ = (y + z) + u + z := by abel
      _ = (u + v) + u + z := by rw [hyz]
      _ = v + z + (u + u) := by abel
      _ = v + z := by rw [add_self_zmod_two, add_zero]
  have e2 : u + z = v + y := by
    calc u + z = u + z + (y + y) := by rw [add_self_zmod_two, add_zero]
      _ = (y + z) + u + y := by abel
      _ = (u + v) + u + y := by rw [hyz]
      _ = v + y + (u + u) := by abel
      _ = v + y := by rw [add_self_zmod_two, add_zero]
  have hxv : y + z + u = v := by rw [hyz, add_comm u v, add_assoc, add_self_zmod_two, add_zero]
  have hxu : y + z + v = u := by rw [hyz, add_assoc, add_self_zmod_two, add_zero]
  rcases hp with hpA | hpB <;> rcases hq with hqA | hqB
  · exfalso
    apply hv0
    apply hinter v _ hv
    rw [← hxv]
    exact A.add_mem (A.add_mem (fourLine_le ρ hA hpA hy) (fourLine_le ρ hA hqA hz)) hu
  · left
    have h0 : u + y = 0 :=
      hinter _ (A.add_mem hu (fourLine_le ρ hA hpA hy))
        (e1 ▸ B.add_mem hv (fourLine_le ρ hB hqB hz))
    have h0' : v + z = 0 := e1 ▸ h0
    exact ⟨eq_of_add_eq_zero_of_two h0 ▸ hy, eq_of_add_eq_zero_of_two h0' ▸ hz⟩
  · right
    have h0 : u + z = 0 :=
      hinter _ (A.add_mem hu (fourLine_le ρ hA hqA hz))
        (e2 ▸ B.add_mem hv (fourLine_le ρ hB hpB hy))
    have h0' : v + y = 0 := e2 ▸ h0
    exact ⟨eq_of_add_eq_zero_of_two h0 ▸ hz, eq_of_add_eq_zero_of_two h0' ▸ hy⟩
  · exfalso
    apply hu0
    apply hinter u hu
    rw [← hxu]
    exact B.add_mem (B.add_mem (fourLine_le ρ hB hpB hy) (fourLine_le ρ hB hqB hz)) hv

/-- Skew law: a cap inside A ∪ B, with A, B closed under ρ and A ⊓ B = ⊥, is not 2-saturated once
A and B are nonzero: for nonzero u ∈ A and v ∈ B the point u + v is off the cap and lies on at most
one secant. -/
theorem not_twoSaturated_of_skew (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {A B : Submodule (ZMod 2) W} (hA : ∀ y ∈ A, ρ y ∈ A) (hB : ∀ y ∈ B, ρ y ∈ B)
    (hAB : A ⊓ B = ⊥) {P : Finset W} (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPAB : ∀ p ∈ P, p ∈ A ∨ p ∈ B) {u v : W} (hu : u ∈ A) (hv : v ∈ B) (hu0 : u ≠ 0)
    (hv0 : v ≠ 0) :
    ¬ (∀ x : W, x ≠ 0 → (∀ p ∈ P, x ∉ fourLine ρ p) →
      ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
        ¬ (p = q' ∧ q = p') ∧ x ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          x ∈ fourLine ρ p' ⊔ fourLine ρ q') := by
  intro hsat
  have hinter : ∀ w, w ∈ A → w ∈ B → w = 0 := fun w hwA hwB => by
    have hw : w ∈ A ⊓ B := Submodule.mem_inf.2 ⟨hwA, hwB⟩
    rwa [hAB, Submodule.mem_bot] at hw
  have hx0 : u + v ≠ 0 := by
    intro h0
    apply hu0
    apply hinter u hu
    rw [eq_of_add_eq_zero_of_two h0]
    exact hv
  have hxoff : ∀ p ∈ P, u + v ∉ fourLine ρ p := by
    intro p hp hxp
    rcases hPAB p hp with hpA | hpB
    · apply hv0
      apply hinter v _ hv
      have e : u + v + u = v := by rw [add_comm u v, add_assoc, add_self_zmod_two, add_zero]
      rw [← e]
      exact A.add_mem (fourLine_le ρ hA hpA hxp) hu
    · apply hu0
      apply hinter u hu
      have e : u + v + v = u := by rw [add_assoc, add_self_zmod_two, add_zero]
      rw [← e]
      exact B.add_mem (fourLine_le ρ hB hpB hxp) hv
  obtain ⟨p, hp, q, hq, p', hp', q', hq', -, -, hne1, hne2, hx1, hx2⟩ := hsat (u + v) hx0 hxoff
  have key : ∀ r ∈ P, ∀ r' ∈ P, ∀ w : W, w ≠ 0 → w ∈ fourLine ρ r → w ∈ fourLine ρ r' →
      r = r' := fun r hr r' hr' w hw0 hwr hwr' =>
    eq_of_mem_fourLine ρ hρ hPdist hr hr' hwr hwr' hw0
  rcases mem_fourLine_of_mem_sup_skew ρ hA hB hAB hu hv hu0 hv0 (hPAB p hp) (hPAB q hq) hx1 with
    ⟨hup, hvq⟩ | ⟨huq, hvp⟩ <;>
  rcases mem_fourLine_of_mem_sup_skew ρ hA hB hAB hu hv hu0 hv0 (hPAB p' hp') (hPAB q' hq') hx2
    with ⟨hup', hvq'⟩ | ⟨huq', hvp'⟩
  · exact hne1 ⟨key p hp p' hp' u hu0 hup hup', key q hq q' hq' v hv0 hvq hvq'⟩
  · exact hne2 ⟨key p hp q' hq' u hu0 hup huq', key q hq p' hp' v hv0 hvq hvp'⟩
  · exact hne2 ⟨key p hp q' hq' v hv0 hvp hvq', key q hq p' hp' u hu0 huq hup'⟩
  · exact hne1 ⟨key p hp p' hp' v hv0 hvp hvp', key q hq q' hq' u hu0 huq huq'⟩

/-- With the eigenspace of ω² zero, an h that moves some point preserves no 2-saturated cap: the
cap lies in E₁ ∪ E_ω by the orbit law, and both are nonzero. -/
theorem false_of_twoSaturated_of_eigen_rho_sq (ρ h : W →ₗ[ZMod 2] W)
    (hρ : ∀ x, ρ (ρ x) = ρ x + x) (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x)
    (hc : ∀ y, h y = ρ (ρ y) → y = 0) (hns : ∃ x, h x ∉ fourLine ρ x) {P : Finset W}
    (hP0 : (0 : W) ∉ P) (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q)
    (hsat : ∀ x : W, x ≠ 0 → (∀ p ∈ P, x ∉ fourLine ρ p) →
      ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
        ¬ (p = q' ∧ q = p') ∧ x ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          x ∈ fourLine ρ p' ⊔ fourLine ρ q') : False := by
  have hc0 : ∀ x, x + ρ (h x) + ρ (ρ (h (h x))) = 0 :=
    fun x => hc _ (map_eigenPart_rho_sq ρ h hρ hhρ hh3 x)
  have hsplit : ∀ x, x = (x + h x + h (h x)) + (x + ρ (ρ (h x)) + ρ (h (h x))) := by
    intro x
    have e := eigenPart_sum ρ h hρ x
    rw [hc0 x, add_zero] at e
    exact e.symm
  obtain ⟨A, memA⟩ : ∃ A : Submodule (ZMod 2) W, ∀ y, y ∈ A ↔ h y = y :=
    ⟨LinearMap.ker (h - LinearMap.id), fun y => by simp [sub_eq_zero]⟩
  obtain ⟨B, memB⟩ : ∃ B : Submodule (ZMod 2) W, ∀ y, y ∈ B ↔ h y = ρ y :=
    ⟨LinearMap.ker (h - ρ), fun y => by simp [sub_eq_zero]⟩
  have hA : ∀ y ∈ A, ρ y ∈ A := fun y hy => (memA _).2 (by rw [hhρ, (memA y).1 hy])
  have hB : ∀ y ∈ B, ρ y ∈ B := fun y hy => (memB _).2 (by rw [hhρ, (memB y).1 hy])
  have hAB : A ⊓ B = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hy
    apply eq_zero_of_rho_eq_self ρ hρ
    rw [← (memB y).1 h2, (memA y).1 h1]
  have haA : ∀ x, x + h x + h (h x) ∈ A := fun x => (memA _).2 (map_eigenPart_one h hh3 x)
  have hbB : ∀ x, x + ρ (ρ (h x)) + ρ (h (h x)) ∈ B :=
    fun x => (memB _).2 (map_eigenPart_rho ρ h hρ hhρ hh3 x)
  obtain ⟨x0, hx0⟩ := hns
  have hu0 : x0 + h x0 + h (h x0) ≠ 0 := by
    intro h0
    apply hx0
    have e : x0 = x0 + ρ (ρ (h x0)) + ρ (h (h x0)) := by
      have e' := hsplit x0
      rw [h0, zero_add] at e'
      exact e'
    have hb := (memB _).1 (hbB x0)
    rw [← e] at hb
    rw [hb]
    exact map_mem_fourLine ρ x0
  have hv0 : x0 + ρ (ρ (h x0)) + ρ (h (h x0)) ≠ 0 := by
    intro h0
    apply hx0
    have e : x0 = x0 + h x0 + h (h x0) := by
      have e' := hsplit x0
      rw [h0, add_zero] at e'
      exact e'
    have ha := (memA _).1 (haA x0)
    rw [← e] at ha
    rw [ha]
    exact mem_fourLine_self ρ x0
  have hPAB : ∀ p ∈ P, p ∈ A ∨ p ∈ B := by
    intro p hp
    rcases eigenPart_eq_zero_of_mem_cap ρ h hρ hhρ hh3 hc0 hP0 hPcap hinv hp with h0 | h0
    · right
      have e := hsplit p
      rw [h0, zero_add] at e
      rw [e]
      exact hbB p
    · left
      have e := hsplit p
      rw [h0, add_zero] at e
      rw [e]
      exact haA p
  exact not_twoSaturated_of_skew ρ hρ hA hB hAB hPdist hPAB (haA x0) (hbB x0) hu0 hv0 hsat

/-- An additive h with h ∘ ρ = ρ ∘ h and h³ = 1 that moves some point and preserves a 2-saturated
cap has all three eigenspaces nonzero: the types with a zero eigenspace are excluded. -/
theorem eigen_ne_bot_of_twoSaturated (ρ h : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    (hhρ : ∀ x, h (ρ x) = ρ (h x)) (hh3 : ∀ x, h (h (h x)) = x)
    (hns : ∃ x, h x ∉ fourLine ρ x) {P : Finset W} (hP0 : (0 : W) ∉ P)
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    (hinv : ∀ p ∈ P, ∃ q ∈ P, h p ∈ fourLine ρ q)
    (hsat : ∀ x : W, x ≠ 0 → (∀ p ∈ P, x ∉ fourLine ρ p) →
      ∃ p ∈ P, ∃ q ∈ P, ∃ p' ∈ P, ∃ q' ∈ P, p ≠ q ∧ p' ≠ q' ∧ ¬ (p = p' ∧ q = q') ∧
        ¬ (p = q' ∧ q = p') ∧ x ∈ fourLine ρ p ⊔ fourLine ρ q ∧
          x ∈ fourLine ρ p' ⊔ fourLine ρ q') :
    (∃ y, y ≠ 0 ∧ h y = y) ∧ (∃ y, y ≠ 0 ∧ h y = ρ y) ∧ (∃ y, y ≠ 0 ∧ h y = ρ (ρ y)) := by
  have hlineM : ∀ {r : W}, ∀ y ∈ fourLine ρ r, ρ y ∈ fourLine ρ r :=
    fun y hy => map_mem_fourLine_of_mem ρ hρ hy
  refine ⟨?_, ?_, ?_⟩
  · by_contra hne
    push Not at hne
    refine false_of_twoSaturated_of_eigen_rho_sq ρ (ρ ∘ₗ ρ ∘ₗ h) hρ ?_ ?_ ?_ ?_ hP0 hPdist
      hPcap ?_ hsat
    · intro x
      simp only [LinearMap.comp_apply, hhρ]
    · intro x
      simp only [LinearMap.comp_apply, hhρ, hh3, rho_rho_rho ρ hρ]
    · intro y hy
      simp only [LinearMap.comp_apply] at hy
      by_contra hy0
      exact hne y hy0 (eq_of_rho_eq ρ hρ (eq_of_rho_eq ρ hρ hy))
    · obtain ⟨x, hx⟩ := hns
      refine ⟨x, fun hm => hx ?_⟩
      simp only [LinearMap.comp_apply] at hm
      have h1 := hlineM _ hm
      rwa [rho_rho_rho ρ hρ] at h1
    · intro p hp
      obtain ⟨q, hq, hpq⟩ := hinv p hp
      exact ⟨q, hq, hlineM _ (hlineM _ hpq)⟩
  · by_contra hne
    push Not at hne
    refine false_of_twoSaturated_of_eigen_rho_sq ρ (ρ ∘ₗ h) hρ ?_ ?_ ?_ ?_ hP0 hPdist
      hPcap ?_ hsat
    · intro x
      simp only [LinearMap.comp_apply, hhρ]
    · intro x
      simp only [LinearMap.comp_apply, hhρ, hh3, rho_rho_rho ρ hρ]
    · intro y hy
      simp only [LinearMap.comp_apply] at hy
      by_contra hy0
      exact hne y hy0 (eq_of_rho_eq ρ hρ hy)
    · obtain ⟨x, hx⟩ := hns
      refine ⟨x, fun hm => hx ?_⟩
      simp only [LinearMap.comp_apply] at hm
      have h1 := hlineM _ (hlineM _ hm)
      rwa [rho_rho_rho ρ hρ] at h1
    · intro p hp
      obtain ⟨q, hq, hpq⟩ := hinv p hp
      exact ⟨q, hq, hlineM _ hpq⟩
  · by_contra hne
    push Not at hne
    refine false_of_twoSaturated_of_eigen_rho_sq ρ h hρ hhρ hh3 ?_ hns hP0 hPdist hPcap hinv
      hsat
    intro y hy
    by_contra hy0
    exact hne y hy0 hy

end OrderThreeSplit

end HadwigerAndPlane
