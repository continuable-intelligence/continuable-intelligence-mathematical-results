import HadwigerAndPlane.CapOuterSecantCount

set_option autoImplicit false

/-!
# Bases of point sets over a scalar of order three

Let `ρ` be a ZMod 2-linear map of `W` with `ρ (ρ x) = ρ x + x`: multiplication by a primitive
element of `F₄`, which makes `W` an `F₄`-space. The `F₄`-line of `p` is
`⟨p⟩ = span {p, ρ p}` (`fourLine`), with the nonzero points `p, ρ p, p + ρ p`. Let `P` be a
finset of vectors on pairwise distinct lines with no three on a common plane `⟨p⟩ + ⟨q⟩`, a cap of
the projective space of `W` over `F₄`, and `X_P = {0} ∪ ⋃_(p ∈ P) {p, ρ p, p + ρ p}`
(`pointBase`).

* `pointBase_add_ne_zero`: at every outer direction `d` of `X_P`, no three distinct points of
  `T_d` sum to `0`; a nonzero point of `⟨p⟩` spans `⟨p⟩`, the partners of a pair on one line
  lie on two lines, and three points of `P` on one plane are excluded.
* `card_pointBase_le`: `|X_P| ≤ 3 |P| + 1`.
* `card_le_eight_mul_cm_of_pointBase`: `(3 |P| + 1)² + 27 (3 |P| + 1) < 28 (|W| - 1)` gives
  `|W × U| ≤ 8 cm (capGraph S)` for every `S ⊆ W × U` with first coordinates in `X_P`.
* `card_le_eight_mul_cm_of_pointBase_of_le`: at `|W| = 4096` (the space of `PG(5, 4)`) every
  cap with `|P| ≤ 108` closes every such `S`.
* `card_le_eight_mul_cm_of_pointBase_six`: the hypotheses hold on the fixed space
  `Fin 6 → ZMod 2 × ZMod 2` with `ρ (a, b) = (b, a + b)` in each coordinate and one point.

The index-eight law of `CapOuterSecantCount` with the count of sums; spans of pairs over ZMod 2.
-/

namespace HadwigerAndPlane

open Finset

section FourLines

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- The `F₄`-line `span {p, ρ p}`. -/
def fourLine (ρ : W →ₗ[ZMod 2] W) (p : W) : Submodule (ZMod 2) W :=
  Submodule.span (ZMod 2) ({p, ρ p} : Set W)

theorem mem_fourLine_self (ρ : W →ₗ[ZMod 2] W) (p : W) : p ∈ fourLine ρ p :=
  Submodule.subset_span (Set.mem_insert p _)

theorem map_mem_fourLine (ρ : W →ₗ[ZMod 2] W) (p : W) : ρ p ∈ fourLine ρ p :=
  Submodule.subset_span (Set.mem_insert_of_mem p (Set.mem_singleton (ρ p)))

/-- The line `⟨p⟩` is closed under `ρ`. -/
theorem map_mem_fourLine_of_mem (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {p x : W}
    (hx : x ∈ fourLine ρ p) : ρ x ∈ fourLine ρ p := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
  rw [map_add, map_smul, map_smul, hρ]
  exact (fourLine ρ p).add_mem ((fourLine ρ p).smul_mem a (map_mem_fourLine ρ p))
    ((fourLine ρ p).smul_mem b
      ((fourLine ρ p).add_mem (map_mem_fourLine ρ p) (mem_fourLine_self ρ p)))

/-- A submodule closed under `ρ` that contains `x` contains `⟨x⟩`. -/
theorem fourLine_le (ρ : W →ₗ[ZMod 2] W) {M : Submodule (ZMod 2) W} (hM : ∀ y ∈ M, ρ y ∈ M)
    {x : W} (hx : x ∈ M) : fourLine ρ x ≤ M := by
  rw [fourLine, Submodule.span_le]
  intro y hy
  rcases Set.mem_insert_iff.1 hy with rfl | hy
  · exact hx
  · rw [Set.mem_singleton_iff.1 hy]
    exact hM x hx

/-- A nonzero point `x` of `⟨p⟩` spans the same line: `p ∈ ⟨x⟩`. -/
theorem mem_fourLine_of_mem (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {p x : W}
    (hx : x ∈ fourLine ρ p) (hx0 : x ≠ 0) : p ∈ fourLine ρ x := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
  rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl
  · simp at hx0
  · simp only [zero_smul, one_smul, zero_add]
    have h := (fourLine ρ (ρ p)).add_mem (map_mem_fourLine ρ (ρ p)) (mem_fourLine_self ρ (ρ p))
    have e : ρ (ρ p) + ρ p = p := by
      rw [hρ, add_comm (ρ p) p, add_assoc, add_self_zmod_two, add_zero]
    rwa [e] at h
  · simp only [zero_smul, one_smul, add_zero]
    exact mem_fourLine_self ρ p
  · simp only [one_smul]
    have h := map_mem_fourLine ρ (p + ρ p)
    have e : ρ (p + ρ p) = p := by
      rw [map_add, hρ, ← add_assoc, add_self_zmod_two, zero_add]
    rwa [e] at h

/-- The plane `⟨p⟩ + ⟨q⟩` is closed under `ρ`. -/
theorem map_mem_sup_of_mem (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {p q x : W}
    (hx : x ∈ fourLine ρ p ⊔ fourLine ρ q) : ρ x ∈ fourLine ρ p ⊔ fourLine ρ q := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact Submodule.add_mem_sup (map_mem_fourLine_of_mem ρ hρ hy) (map_mem_fourLine_of_mem ρ hρ hz)

/-- A nonzero point of `⟨r⟩` on the plane `⟨p⟩ + ⟨q⟩` puts `r` on that plane. -/
theorem mem_sup_of_mem_fourLine (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x)
    {p q r x : W} (hx : x ∈ fourLine ρ r) (hx0 : x ≠ 0) (hxs : x ∈ fourLine ρ p ⊔ fourLine ρ q) :
    r ∈ fourLine ρ p ⊔ fourLine ρ q :=
  fourLine_le ρ (fun _ hy => map_mem_sup_of_mem ρ hρ hy) hxs (mem_fourLine_of_mem ρ hρ hx hx0)

/-- Two points of `P` whose lines share a nonzero vector are equal. -/
theorem eq_of_mem_fourLine (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W}
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p) {p q x : W} (hp : p ∈ P) (hq : q ∈ P)
    (hxp : x ∈ fourLine ρ p) (hxq : x ∈ fourLine ρ q) (hx0 : x ≠ 0) : p = q := by
  by_contra hpq
  exact hPdist q hq p hp (Ne.symm hpq) (fourLine_le ρ (fun _ hy => map_mem_fourLine_of_mem ρ hρ hy)
    hxq (mem_fourLine_of_mem ρ hρ hxp hx0))

variable [DecidableEq W]

/-- The base `X_P = {0} ∪ ⋃_(p ∈ P) {p, ρ p, p + ρ p}`. -/
def pointBase (ρ : W →ₗ[ZMod 2] W) (P : Finset W) : Finset W :=
  insert 0 (P.biUnion fun p => ({p, ρ p, p + ρ p} : Finset W))

theorem exists_of_mem_pointBase (ρ : W →ₗ[ZMod 2] W) {P : Finset W} {x : W}
    (hx : x ∈ pointBase ρ P) (hx0 : x ≠ 0) : ∃ p ∈ P, x ∈ fourLine ρ p := by
  rw [pointBase, mem_insert] at hx
  rcases hx with h | hx
  · exact absurd h hx0
  obtain ⟨p, hp, hxp⟩ := mem_biUnion.1 hx
  refine ⟨p, hp, ?_⟩
  rw [mem_insert, mem_insert, mem_singleton] at hxp
  rcases hxp with h | h | h <;> rw [h]
  · exact mem_fourLine_self ρ p
  · exact map_mem_fourLine ρ p
  · exact (fourLine ρ p).add_mem (mem_fourLine_self ρ p) (map_mem_fourLine ρ p)

theorem mem_pointBase_of_mem (ρ : W →ₗ[ZMod 2] W) {P : Finset W} {p x : W} (hp : p ∈ P)
    (hx : x ∈ fourLine ρ p) : x ∈ pointBase ρ P := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
  rw [pointBase, mem_insert]
  rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl
  · left
    simp
  · right
    exact mem_biUnion.2 ⟨p, hp, by simp⟩
  · right
    exact mem_biUnion.2 ⟨p, hp, by simp⟩
  · right
    exact mem_biUnion.2 ⟨p, hp, by simp⟩

/-- At an outer direction `d` of `X_P` no three distinct points of `T_d` sum to `0`. -/
theorem pointBase_add_ne_zero (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W}
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    {d : W} (hdX : d ∉ pointBase ρ P) :
    ∀ a ∈ pointBase ρ P, ∀ b ∈ pointBase ρ P, ∀ c ∈ pointBase ρ P, a + d ∈ pointBase ρ P →
      b + d ∈ pointBase ρ P → c + d ∈ pointBase ρ P → a ≠ b → a ≠ c → b ≠ c →
        a + b + c ≠ 0 := by
  intro a ha b hb c hc had hbd hcd _ _ _ habc
  have hne0 : ∀ y ∈ pointBase ρ P, y + d ∈ pointBase ρ P → y ≠ 0 := fun y _ hyd h => by
    rw [h, zero_add] at hyd
    exact hdX hyd
  have hned : ∀ y ∈ pointBase ρ P, y + d ≠ 0 := fun y hy h => by
    rw [← eq_of_add_eq_zero_of_two h] at hdX
    exact hdX hy
  have hdl : ∀ p ∈ P, d ∉ fourLine ρ p := fun p hp h => hdX (mem_pointBase_of_mem ρ hp h)
  have hsep : ∀ y p q, y ∈ fourLine ρ p → y + d ∈ fourLine ρ q → p ∈ P → p ≠ q := by
    intro y p q hy hyd hp hpq
    subst hpq
    have h := (fourLine ρ p).add_mem hy hyd
    rw [← add_assoc, add_self_zmod_two, zero_add] at h
    exact hdl p hp h
  obtain ⟨pa, hpa, ha'⟩ := exists_of_mem_pointBase ρ ha (hne0 a ha had)
  obtain ⟨pb, hpb, hb'⟩ := exists_of_mem_pointBase ρ hb (hne0 b hb hbd)
  obtain ⟨pc, hpc, hc'⟩ := exists_of_mem_pointBase ρ hc (hne0 c hc hcd)
  obtain ⟨qa, hqa, ha''⟩ := exists_of_mem_pointBase ρ had (hned a ha)
  obtain ⟨qb, hqb, hb''⟩ := exists_of_mem_pointBase ρ hbd (hned b hb)
  have hc0 : c ≠ 0 := hne0 c hc hcd
  have hc_eq : c = a + b := (eq_of_add_eq_zero_of_two habc).symm
  by_cases hpab : pa = pb
  · subst hpab
    have hcl : c ∈ fourLine ρ pa := hc_eq ▸ (fourLine ρ pa).add_mem ha' hb'
    have e : (a + d) + (b + d) = a + b := by
      have e' : (a + d) + (b + d) = a + b + (d + d) := by abel
      rw [e', add_self_zmod_two, add_zero]
    by_cases hqab : qa = qb
    · subst hqab
      have hcq : c ∈ fourLine ρ qa := by
        rw [hc_eq, ← e]
        exact (fourLine ρ qa).add_mem ha'' hb''
      exact hsep a pa qa ha' ha'' hpa (eq_of_mem_fourLine ρ hρ hPdist hpa hqa hcl hcq hc0)
    · have hcs : c ∈ fourLine ρ qa ⊔ fourLine ρ qb := by
        rw [hc_eq, ← e]
        exact Submodule.add_mem_sup ha'' hb''
      exact hPcap qa hqa qb hqb pa hpa hqab (Ne.symm (hsep a pa qa ha' ha'' hpa))
        (Ne.symm (hsep b pa qb hb' hb'' hpa)) (mem_sup_of_mem_fourLine ρ hρ hcl hc0 hcs)
  · have hcs : c ∈ fourLine ρ pa ⊔ fourLine ρ pb := hc_eq ▸ Submodule.add_mem_sup ha' hb'
    by_cases hca : pc = pa
    · subst hca
      have hb_eq : b = a + c := by rw [hc_eq, ← add_assoc, add_self_zmod_two, zero_add]
      have hbl : b ∈ fourLine ρ pc := hb_eq ▸ (fourLine ρ pc).add_mem ha' hc'
      exact hpab (eq_of_mem_fourLine ρ hρ hPdist hpc hpb hbl hb' (hne0 b hb hbd))
    by_cases hcb : pc = pb
    · subst hcb
      have ha_eq : a = b + c := by
        rw [hc_eq, add_comm a b, ← add_assoc, add_self_zmod_two, zero_add]
      have hal : a ∈ fourLine ρ pc := ha_eq ▸ (fourLine ρ pc).add_mem hb' hc'
      exact hpab (eq_of_mem_fourLine ρ hρ hPdist hpa hpc ha' hal (hne0 a ha had))
    exact hPcap pa hpa pb hpb pc hpc hpab (Ne.symm hca) (Ne.symm hcb)
      (mem_sup_of_mem_fourLine ρ hρ hc' hc0 hcs)

/-- `|X_P| ≤ 3 |P| + 1`. -/
theorem card_pointBase_le (ρ : W →ₗ[ZMod 2] W) (P : Finset W) :
    (pointBase ρ P).card ≤ 3 * P.card + 1 := by
  rw [pointBase]
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine card_biUnion_le.trans ?_
  calc ∑ p ∈ P, ({p, ρ p, p + ρ p} : Finset W).card ≤ ∑ _p ∈ P, 3 :=
        sum_le_sum fun p _ => card_le_three
    _ = 3 * P.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Count law on `X_P`: `(3 |P| + 1)² + 27 (3 |P| + 1) < 28 (|W| - 1)` gives
`|W × U| ≤ 8 cm (capGraph S)` for every `S ⊆ W × U` with first coordinates in `X_P`. -/
theorem card_le_eight_mul_cm_of_pointBase {U : Type} [AddCommGroup U] [Fintype W] [Fintype U]
    (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W}
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    {S : Finset (W × U)} (hSX : ∀ s ∈ S, s.1 ∈ pointBase ρ P)
    (h : (3 * P.card + 1) * (3 * P.card + 1) + 27 * (3 * P.card + 1) <
      28 * (Fintype.card W - 1)) :
    Fintype.card (W × U) ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have hX := card_pointBase_le ρ P
  have hm := Nat.mul_le_mul hX hX
  refine card_le_eight_mul_cm_of_base_sq_add_lt hSX
    (fun _ _ hdX => pointBase_add_ne_zero ρ hρ hPdist hPcap hdX) ?_
  omega

/-- At `|W| = 4096` (the space of `PG(5, 4)`): every cap `P` with `|P| ≤ 108` closes every
`S ⊆ W × U` with first coordinates in `X_P`. -/
theorem card_le_eight_mul_cm_of_pointBase_of_le {U : Type} [AddCommGroup U] [Fintype W]
    [Fintype U] (ρ : W →ₗ[ZMod 2] W) (hρ : ∀ x, ρ (ρ x) = ρ x + x) {P : Finset W}
    (hPdist : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → q ∉ fourLine ρ p)
    (hPcap : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      r ∉ fourLine ρ p ⊔ fourLine ρ q)
    {S : Finset (W × U)} (hSX : ∀ s ∈ S, s.1 ∈ pointBase ρ P) (hW : Fintype.card W = 4096)
    (hP : P.card ≤ 108) :
    Fintype.card (W × U) ≤ 8 * connectedMatchingNumber (capGraph S) := by
  refine card_le_eight_mul_cm_of_pointBase ρ hρ hPdist hPcap hSX ?_
  have h1 : 3 * P.card + 1 ≤ 325 := by omega
  have h2 := Nat.mul_le_mul h1 h1
  rw [hW]
  omega

end FourLines

section FixedSpace

/-- Multiplication by a primitive element of `F₄ = ZMod 2 × ZMod 2`: `(a, b) ↦ (b, a + b)`. -/
def fourScalar : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
  (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)).prod
    (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2) + LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))

theorem fourScalar_apply (y : ZMod 2 × ZMod 2) : fourScalar y = (y.2, y.1 + y.2) := rfl

theorem fourScalar_sq (y : ZMod 2 × ZMod 2) : fourScalar (fourScalar y) = fourScalar y + y := by
  obtain ⟨a, b⟩ := y
  rw [fourScalar_apply, fourScalar_apply]
  change ((a + b : ZMod 2), (b + (a + b) : ZMod 2)) = ((b + a : ZMod 2), (a + b + b : ZMod 2))
  rw [add_comm b a, add_comm b (a + b)]

/-- `fourScalar` in each of six coordinates. -/
def sixScalar : (Fin 6 → ZMod 2 × ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2 × ZMod 2) :=
  LinearMap.pi fun i => fourScalar.comp (LinearMap.proj i)

theorem sixScalar_sq (x : Fin 6 → ZMod 2 × ZMod 2) : sixScalar (sixScalar x) = sixScalar x + x := by
  funext i
  exact fourScalar_sq (x i)

/-- The point `(1, 0)` in the first coordinate. -/
def sixPoint : Fin 6 → ZMod 2 × ZMod 2 := Pi.single 0 (1, 0)

/-- The hypotheses on the fixed space `Fin 6 → ZMod 2 × ZMod 2` of `4096` points with the scalar
`sixScalar` and the one point `sixPoint`. -/
theorem card_le_eight_mul_cm_of_pointBase_six {U : Type} [AddCommGroup U] [Fintype U]
    {S : Finset ((Fin 6 → ZMod 2 × ZMod 2) × U)}
    (hSX : ∀ s ∈ S, s.1 ∈ pointBase sixScalar {sixPoint}) :
    Fintype.card ((Fin 6 → ZMod 2 × ZMod 2) × U) ≤ 8 * connectedMatchingNumber (capGraph S) :=
  card_le_eight_mul_cm_of_pointBase_of_le sixScalar sixScalar_sq (by simp) (by simp) hSX
    (by simp) (by simp)

end FixedSpace

end HadwigerAndPlane
