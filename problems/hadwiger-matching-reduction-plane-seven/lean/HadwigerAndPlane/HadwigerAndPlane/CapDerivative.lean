import HadwigerAndPlane.CapPlaneCount
import HadwigerAndPlane.CapWeight

set_option autoImplicit false

/-!
# Derivatives of a function constant on a cap

For `S : Finset V` in a finite ZMod 2-module `V`, `T_d = {s ∈ S | s + d ∈ S}` and
`P(d, f) = {w | w, w + d, w + f, w + d + f ∈ S}`. A function `C : V → ZMod 2` constant on `S`
has derivative `C (x + d) + C x = 0` on `T_d` and second derivative
`C w + C (w + d) + C (w + f) + C (w + d + f) = 0` on `P(d, f)`: the zero sets of its
derivatives contain the obstruction sets of the coset law and of the law of several directions.

* `card_le_two_mul_cm_of_derivative` (derivative section law): a subgroup `H` through an outer
  `d` on which the derivative along `d` never vanishes gives `|H| ≤ 2 cm`.
* `exists_const_derivative_iff`: for every set `H` and `d ≠ 0`, a function constant on `S` whose
  derivative along `d` never vanishes on `H` exists iff `H` has no point of `T_d`; without a
  bound on the degree the derivative certificate is the section condition itself.
* `exists_derivative_eq_of_lt`: if `8 cm + 4 < |V|`, then for every function constant on `S`,
  every subgroup `H` of index at most four and every outer `d ∈ H`, the derivative along `d`
  vanishes somewhere on `H`, whatever the degree of the function.
* `card_le_eight_mul_cm_of_two_forms`, `card_le_eight_mul_cm_of_rank_two`: a derivative that
  never vanishes on `{α = β = 0}` for linear `α, β` with `α d = β d = 0`, in particular a
  derivative `C (x + d) + C x + C d + C 0 = u x * v x + l x` of rank at most two with
  `C d ≠ C 0`, gives `|V| ≤ 8 cm`; `not_rank_two_of_lt`: if `8 cm + 4 < |V|` no such derivative
  occurs.
* `exists_const_of_finrank` (count law): a space `F` of functions with `|S| + 2 ≤ dim F` has a
  member vanishing on `S` with `C d ≠ C 0` for some `d ∉ S`.
* `card_mul_card_le_cm_of_derivative_directions`: the law of several directions on one subgroup
  with derivative certificates in place of `K ∩ T_d = ∅` and `(y + K) ∩ P(d, f) = ∅`.
-/

namespace HadwigerAndPlane

open Finset

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

omit [Module (ZMod 2) V] in
/-- A function constant on `S` has derivative zero along `d` at every point of `T_d`. -/
theorem derivative_eq_of_mem {S : Finset V} (C : V → ZMod 2) {ε : ZMod 2}
    (hS : ∀ s ∈ S, C s = ε) {x d : V} (hx : x ∈ S) (hxd : x + d ∈ S) : C (x + d) = C x := by
  rw [hS _ hxd, hS _ hx]

omit [Module (ZMod 2) V] in
/-- A function constant on `S` has second derivative zero along `d, f` at every point of
`P(d, f)`. -/
theorem second_derivative_eq_zero_of_plane {S : Finset V} (C : V → ZMod 2) {ε : ZMod 2}
    (hS : ∀ s ∈ S, C s = ε) {w d f : V}
    (h : w ∈ S ∧ w + d ∈ S ∧ w + f ∈ S ∧ w + d + f ∈ S) :
    C w + C (w + d) + C (w + f) + C (w + d + f) = 0 := by
  have c2 : (2 : ZMod 2) = 0 := rfl
  rw [hS _ h.1, hS _ h.2.1, hS _ h.2.2.1, hS _ h.2.2.2]
  linear_combination (2 * ε) * c2

/-- Derivative section law: a subgroup `H` through an outer `d ≠ 0` on which the derivative of a
function constant on `S` along `d` never vanishes gives `|H| ≤ 2 cm (capGraph S)`. -/
theorem card_le_two_mul_cm_of_derivative [Finite V] {S H : Finset V} (C : V → ZMod 2)
    {ε : ZMod 2} (hS : ∀ s ∈ S, C s = ε) {d : V} (hH0 : (0 : V) ∈ H)
    (hHadd : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) (hdH : d ∈ H) (hd0 : d ≠ 0) (hdS : d ∉ S)
    (hC : ∀ x ∈ H, C (x + d) ≠ C x) :
    H.card ≤ 2 * connectedMatchingNumber (capGraph S) :=
  card_le_two_mul_cm_of_section hH0 hHadd hdH hd0 hdS fun s hs hsH hsd =>
    hC s hsH (derivative_eq_of_mem C hS hs hsd)

/-- Without a bound on the degree the derivative certificate is the section condition: for every
set `H` and `d ≠ 0`, a function constant on `S` whose derivative along `d` never vanishes on `H`
exists iff no `x ∈ H` has `x ∈ S` and `x + d ∈ S`. -/
theorem exists_const_derivative_iff {S : Finset V} (H : Finset V) {d : V} (hd0 : d ≠ 0) :
    (∃ C : V → ZMod 2, ∃ ε : ZMod 2, (∀ s ∈ S, C s = ε) ∧ ∀ x ∈ H, C (x + d) ≠ C x) ↔
      ∀ x ∈ H, ¬ (x ∈ S ∧ x + d ∈ S) := by
  classical
  constructor
  · rintro ⟨C, ε, hS, hC⟩ x hx ⟨hxS, hxdS⟩
    exact hC x hx (derivative_eq_of_mem C hS hxS hxdS)
  · intro hT
    have c2 : (2 : ZMod 2) = 0 := rfl
    obtain ⟨χ, hχ, -⟩ := Submodule.exists_le_ker_of_notMem (K := ZMod 2) (p := ⊥)
      (v := d) (by simpa using hd0)
    have hχ1 : χ d = 1 := by
      rcases zmod_two_cases (χ d) with h | h
      · exact absurd h hχ
      · linear_combination h - c2
    refine ⟨fun x => if x ∈ S then 0 else if x + d ∈ S then 1 else χ x, 0,
      fun s hs => by simp only [hs, if_true], fun x hx => ?_⟩
    have hdd : x + d + d = x := by rw [add_assoc, add_self_zmod_two, add_zero]
    by_cases hxS : x ∈ S
    · have hxd : x + d ∉ S := fun h => hT x hx ⟨hxS, h⟩
      simp only [hxS, hxd, hdd, if_true, if_false]
      exact one_ne_zero
    · by_cases hxd : x + d ∈ S
      · simp only [hxS, hxd, if_true, if_false]
        exact zero_ne_one
      · simp only [hxS, hxd, hdd, if_false, map_add, hχ1]
        intro h
        have h1 : (1 : ZMod 2) = 0 := by linear_combination h
        exact one_ne_zero h1

/-- If `8 cm + 4 < |V|`, then for every function `C` constant on `S`, every subgroup `H` with
`|V| ≤ 4 |H|` and every outer `d ∈ H`, the derivative of `C` along `d` vanishes at some point of
`H`, whatever the degree of `C`. -/
theorem exists_derivative_eq_of_lt [Fintype V] {S H : Finset V} (C : V → ZMod 2) {ε : ZMod 2}
    (hS : ∀ s ∈ S, C s = ε) (hH0 : (0 : V) ∈ H) (hHadd : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H)
    (hH : Fintype.card V ≤ 4 * H.card)
    (hlt : 8 * connectedMatchingNumber (capGraph S) + 4 < Fintype.card V)
    {d : V} (hdH : d ∈ H) (hd0 : d ≠ 0) (hdS : d ∉ S) : ∃ x ∈ H, C (x + d) = C x := by
  by_contra h
  have hC : ∀ x ∈ H, C (x + d) ≠ C x := fun x hx hx' => h ⟨x, hx, hx'⟩
  have := card_le_two_mul_cm_of_derivative C hS hH0 hHadd hdH hd0 hdS hC
  omega

/-- Two linear forms vanishing at an outer `d ≠ 0` cut a subgroup of index at most four through
`d`; if the derivative of a function constant on `S` along `d` never vanishes on it, then
`|V| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_two_forms [Fintype V] {S : Finset V} (C : V → ZMod 2)
    {ε : ZMod 2} (hS : ∀ s ∈ S, C s = ε) {d : V} (hd0 : d ≠ 0) (hdS : d ∉ S)
    (α β : V →ₗ[ZMod 2] ZMod 2) (hαd : α d = 0) (hβd : β d = 0)
    (hC : ∀ x, α x = 0 → β x = 0 → C (x + d) ≠ C x) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  obtain ⟨H1, hH1⟩ : ∃ H1 : Finset V, H1 = (univ : Finset V).filter fun x => α x = 0 :=
    ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Finset V, H = H1.filter fun x => β x = 0 := ⟨_, rfl⟩
  have hH1add : ∀ x ∈ H1, ∀ y ∈ H1, x + y ∈ H1 := by
    intro x hx y hy
    rw [hH1, mem_filter] at hx hy ⊢
    exact ⟨mem_univ _, by rw [map_add, hx.2, hy.2, add_zero]⟩
  have hHadd : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H := by
    intro x hx y hy
    rw [hH, mem_filter] at hx hy ⊢
    exact ⟨hH1add x hx.1 y hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩
  have hmem : ∀ x, x ∈ H ↔ α x = 0 ∧ β x = 0 := fun x => by
    rw [hH, hH1, mem_filter, mem_filter]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨mem_univ _, h.1⟩, h.2⟩⟩
  have hH0 : (0 : V) ∈ H := (hmem 0).2 ⟨map_zero α, map_zero β⟩
  have hdH : d ∈ H := (hmem d).2 ⟨hαd, hβd⟩
  have h2 := card_le_two_mul_cm_of_derivative C hS hH0 hHadd hdH hd0 hdS
    fun x hx => hC x ((hmem x).1 hx).1 ((hmem x).1 hx).2
  have h3 := card_le_two_mul_card_filter (U := (univ : Finset V)) (fun x _ y _ => mem_univ _) α
  rw [← hH1, card_univ] at h3
  have h4 := card_le_two_mul_card_filter hH1add β
  rw [← hH] at h4
  omega

/-- Rank-two derivative law: if the derivative of a function `C` constant on `S` along an outer
`d ≠ 0` with `C d ≠ C 0` has the form `C (x + d) + C x + C d + C 0 = u x * v x + l x` for linear
`u, v, l`, then `|V| ≤ 8 cm (capGraph S)`. The derivative has period `d`, so
`u x * v d + u d * v x + u d * v d + l d = 0` for every `x`; the forms `(u, l)`, `(v, l)` or
`(u + l, u + l)` cut a subgroup of index at most four through `d` on which the derivative is
`C d + C 0 = 1`. -/
theorem card_le_eight_mul_cm_of_rank_two [Fintype V] {S : Finset V} (C : V → ZMod 2)
    {ε : ZMod 2} (hS : ∀ s ∈ S, C s = ε) {d : V} (hd0 : d ≠ 0) (hdS : d ∉ S)
    (hCd : C d ≠ C 0) (u v l : V →ₗ[ZMod 2] ZMod 2)
    (hrank : ∀ x, C (x + d) + C x + C d + C 0 = u x * v x + l x) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have c2 : (2 : ZMod 2) = 0 := rfl
  have c11 : (1 + 1 : ZMod 2) = 0 := rfl
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := fun t =>
    (zmod_two_cases t).imp id fun h => by linear_combination h - c2
  have hdd : ∀ x : V, x + d + d = x := fun x => by rw [add_assoc, add_self_zmod_two, add_zero]
  have key : ∀ x, C (x + d) + C x + C d + C 0 = 0 → C (x + d) ≠ C x := by
    intro x hx heq
    rw [heq] at hx
    exact hCd (by linear_combination hx - (C x + C 0) * c2)
  have hper : ∀ x, u x * v d + u d * v x + u d * v d + l d = 0 := by
    intro x
    have h1 := hrank (x + d)
    have h2 := hrank x
    rw [hdd, map_add, map_add, map_add] at h1
    linear_combination h2 - h1
  have hl0 : l d = u d * v d := by
    have h := hper 0
    simp only [map_zero, zero_mul, mul_zero, zero_add] at h
    linear_combination h - (u d * v d) * c2
  rcases h01 (u d) with hu | hu
  · refine card_le_eight_mul_cm_of_two_forms C hS hd0 hdS u l hu
      (by rw [hl0, hu, zero_mul]) fun x hux hlx => key x ?_
    rw [hrank, hux, hlx, zero_mul, add_zero]
  · rcases h01 (v d) with hv | hv
    · refine card_le_eight_mul_cm_of_two_forms C hS hd0 hdS v l hv
        (by rw [hl0, hv, mul_zero]) fun x hvx hlx => key x ?_
      rw [hrank, hvx, hlx, mul_zero, add_zero]
    · have hl1 : l d = 1 := by rw [hl0, hu, hv, mul_one]
      have huv : ∀ x, v x = u x := fun x => by
        have h := hper x
        rw [hu, hv, hl1, mul_one, one_mul, mul_one] at h
        linear_combination h - (u x + 1) * c2
      refine card_le_eight_mul_cm_of_two_forms C hS hd0 hdS (u + l) (u + l)
        (by rw [LinearMap.add_apply, hu, hl1, c11]) (by rw [LinearMap.add_apply, hu, hl1, c11])
        fun x hx _ => key x ?_
      rw [hrank, huv]
      rw [LinearMap.add_apply] at hx
      rcases h01 (u x) with h | h
      · rw [h] at hx ⊢
        linear_combination hx
      · rw [h] at hx ⊢
        linear_combination hx

/-- If `8 cm + 4 < |V|`, no function constant on `S` has a derivative of rank at most two along
an outer `d ≠ 0` with `C d ≠ C 0`. -/
theorem not_rank_two_of_lt [Fintype V] {S : Finset V} (C : V → ZMod 2) {ε : ZMod 2}
    (hS : ∀ s ∈ S, C s = ε)
    (hlt : 8 * connectedMatchingNumber (capGraph S) + 4 < Fintype.card V) {d : V} (hd0 : d ≠ 0)
    (hdS : d ∉ S) (hCd : C d ≠ C 0) (u v l : V →ₗ[ZMod 2] ZMod 2) :
    ¬ ∀ x, C (x + d) + C x + C d + C 0 = u x * v x + l x := fun hrank => by
  have := card_le_eight_mul_cm_of_rank_two C hS hd0 hdS hCd u v l hrank
  omega

omit [Module (ZMod 2) V] in
/-- Count law: a space `F` of functions `V → ZMod 2` with `|S| + 2 ≤ dim F` has a member `C`
vanishing on `S` with `C d ≠ C 0` for some `d ∉ S`. The restriction to `S` has a kernel of
dimension at least two, so of at least four elements, while the functions vanishing on `S` and
constant off `S` are only `0` and the indicator of the complement of `S`. -/
theorem exists_const_of_finrank [Finite V] (F : Submodule (ZMod 2) (V → ZMod 2))
    (S : Finset V) (h : S.card + 2 ≤ Module.finrank (ZMod 2) F) :
    ∃ C ∈ F, (∀ s ∈ S, C s = 0) ∧ ∃ d, d ∉ S ∧ C d ≠ C 0 := by
  classical
  have := Fintype.ofFinite V
  have c2 : (2 : ZMod 2) = 0 := rfl
  obtain ⟨R, hR⟩ : ∃ R : F →ₗ[ZMod 2] (S → ZMod 2),
      R = (LinearMap.funLeft (ZMod 2) (ZMod 2) (fun s : S => (s : V))).comp F.subtype :=
    ⟨_, rfl⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker R
  have hle : Module.finrank (ZMod 2) (LinearMap.range R) ≤ S.card := by
    have := Submodule.finrank_le (LinearMap.range R)
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  have hker : 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker R) := by omega
  have hcard : 4 ≤ Fintype.card (LinearMap.ker R) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker R), ZMod.card]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ Module.finrank (ZMod 2) (LinearMap.ker R) :=
        Nat.pow_le_pow_right (by norm_num) hker
  by_contra hno
  obtain ⟨g0, hg0⟩ : ∃ g0 : V → ZMod 2, g0 = fun x => if x ∈ S then 0 else 1 := ⟨_, rfl⟩
  have hmaps : ∀ k : LinearMap.ker R,
      ((k : F) : V → ZMod 2) ∈ ({0, g0} : Finset (V → ZMod 2)) := by
    intro k
    have hk : R k = 0 := LinearMap.mem_ker.1 k.2
    have hS0 : ∀ s ∈ S, ((k : F) : V → ZMod 2) s = 0 := fun s hs => by
      have := congrFun hk ⟨s, hs⟩
      simpa [hR, LinearMap.funLeft_apply] using this
    have hconst : ∀ x, x ∉ S → ((k : F) : V → ZMod 2) x = ((k : F) : V → ZMod 2) 0 := by
      intro x hx
      by_contra hne
      exact hno ⟨_, (k : F).2, hS0, x, hx, hne⟩
    rcases zmod_two_cases (((k : F) : V → ZMod 2) 0) with h0 | h0
    · refine mem_insert.2 (Or.inl (funext fun x => ?_))
      by_cases hx : x ∈ S
      · rw [hS0 x hx]
        rfl
      · rw [hconst x hx, h0]
        rfl
    · refine mem_insert.2 (Or.inr (mem_singleton.2 (funext fun x => ?_)))
      by_cases hx : x ∈ S
      · rw [hS0 x hx, hg0]
        simp only [hx, if_true]
      · rw [hconst x hx, hg0]
        simp only [hx, if_false]
        linear_combination h0 - c2
  have hinj : Function.Injective fun k : LinearMap.ker R => ((k : F) : V → ZMod 2) :=
    Subtype.val_injective.comp Subtype.val_injective
  have hcount := card_le_card_of_injOn (s := (univ : Finset (LinearMap.ker R)))
    (t := ({0, g0} : Finset (V → ZMod 2))) (fun k : LinearMap.ker R => ((k : F) : V → ZMod 2))
    (fun k _ => mem_coe.2 (hmaps k)) hinj.injOn
  rw [card_univ] at hcount
  have h2 := card_le_two (a := (0 : V → ZMod 2)) (b := g0)
  omega

/-- The law of several directions on one subgroup with derivative certificates: `K` closed
under `+`, directions `d a ∉ S ∪ K` with `C (u + d a) ≠ C u` on `K` (so `K ∩ T_(d a) = ∅`),
cosets `y a` with `y a + y b ∉ K + {0, d a, d b, d a + d b}` and a nonzero second derivative
along `d a, d b` on `y a + y b + K` (so `(y a + y b + K) ∩ P(d a, d b) = ∅`) give
`|I| |K| ≤ cm (capGraph S)`. -/
theorem card_mul_card_le_cm_of_derivative_directions {ι : Type} [Finite V]
    {S K : Finset V} {I : Finset ι} {d y : ι → V} (C : V → ZMod 2) {ε : ZMod 2}
    (hS : ∀ s ∈ S, C s = ε)
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hdS : ∀ a ∈ I, d a ∉ S) (hdK : ∀ a ∈ I, d a ∉ K)
    (hC : ∀ a ∈ I, ∀ u ∈ K, C (u + d a) ≠ C u)
    (hY : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → y a + y b ∉ K ∧ y a + y b + d a ∉ K ∧
      y a + y b + d b ∉ K ∧ y a + y b + d a + d b ∉ K)
    (hC2 : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ w ∈ K,
      C (w + (y a + y b)) + C (w + (y a + y b) + d a) + C (w + (y a + y b) + d b) +
        C (w + (y a + y b) + d a + d b) ≠ 0) :
    I.card * K.card ≤ connectedMatchingNumber (capGraph S) :=
  card_mul_card_le_cm_of_directions hKadd hdS hdK
    (fun a ha u hu h => hC a ha u hu (derivative_eq_of_mem C hS h.1 h.2)) hY
    (fun a ha b hb hab w hw h => hC2 a ha b hb hab w hw
      (second_derivative_eq_zero_of_plane C hS h))

end HadwigerAndPlane
