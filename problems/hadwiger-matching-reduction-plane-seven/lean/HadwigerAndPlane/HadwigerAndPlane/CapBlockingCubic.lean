import HadwigerAndPlane.CapBlockingDirections
import HadwigerAndPlane.CapSaturationCount

set_option autoImplicit false

/-!
# Caps meeting every subspace of codimension three

For a finite `ZMod 2`-module `W`, a cap `X` (`a + b ∉ X` for `a, b ∈ X`) and a functional `φ`,
the sign sum `s φ = ∑_{x ∈ X} bitSign (φ x)` equals `2 |X ∩ ker φ| - |X|`. Over the dual,
`∑ s = 0`, `∑ s² = |X| |W*|` and `∑ s³ = 0`, since three points of a cap never sum to `0`.

* `card_lt_sq_of_sections`: if every section `X ∩ ker φ` has at least `g ≥ 1` points, then
  `2 g < |X|` and `|X| < (|X| - 2 g)²`: with `m = |X| - 2 g` every term of
  `∑_φ (s φ + m) (m s φ - |X|)²` is nonnegative, the sum is `m |X| |W*| (m² - |X|)` and its
  term at `φ = 0` is `(|X| + m) |X|² (m - 1)²`.
* `five_le_card_of_cap_of_one`, `fourteen_le_card_of_cap_of_two`,
  `thirty_four_le_card_of_cap_of_three`: a cap meeting every common kernel of one, two, three
  functionals has at least `5`, `14`, `34` points.
* `sixty_eight_le_card_filter_of_saturated`: on the class (`8 cm < |V|`, saturation at index
  `16`) every outer direction `d` has `68 ≤ |T_d|`; the half `T_d ∩ ker ψ` (`ψ d = 1`) meets
  every common kernel of three functionals.
* `sixty_eight_mul_card_le_sq_of_saturated`: a cap of the class has
  `68 |V| ≤ |S|² + 67 |S| + 68`.

No enumeration: three moment identities over the dual and one square; `bitSign_add` checks the
four pairs of bits by `decide`.
-/

namespace HadwigerAndPlane

open Finset

section BlockingCubic

/-- The sign of a bit: `1` at `0` and `-1` at `1`. -/
def bitSign (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

/-- `bitSign` turns addition into multiplication; the four pairs of bits are checked by
`decide`. -/
theorem bitSign_add (a b : ZMod 2) : bitSign (a + b) = bitSign a * bitSign b := by
  fin_cases a <;> fin_cases b <;> decide

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- The sign sum of `X` at `φ` is `2 |X ∩ ker φ| - |X|`. -/
theorem sum_bitSign_eq (φ : Module.Dual (ZMod 2) W) (X : Finset W) :
    ∑ x ∈ X, bitSign (φ x) = 2 * ((X.filter fun x => φ x = 0).card : ℤ) - X.card := by
  have hc : ((X.filter fun x => φ x = 0).card : ℤ) +
      ((X.filter fun x => ¬ φ x = 0).card : ℤ) = X.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := X) (fun x => φ x = 0)
  simp only [bitSign]
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  linarith

variable [Fintype (Module.Dual (ZMod 2) W)]

/-- Orthogonality of the signs: `∑_φ bitSign (φ v)` is `|W*|` at `v = 0` and `0` otherwise. -/
theorem sum_bitSign_dual [DecidableEq W] (v : W) :
    ∑ φ : Module.Dual (ZMod 2) W, bitSign (φ v) =
      if v = 0 then (Fintype.card (Module.Dual (ZMod 2) W) : ℤ) else 0 := by
  by_cases hv : v = 0
  · subst hv
    simp [bitSign]
  · rw [if_neg hv]
    have h := two_mul_card_filter_dual_eq (V := W) hv
    have hc := card_filter_add_card_filter_not
      (s := (univ : Finset (Module.Dual (ZMod 2) W))) (fun φ => φ v = 0)
    rw [card_univ] at hc
    have heq : (univ.filter fun φ : Module.Dual (ZMod 2) W => φ v = 0).card =
        (univ.filter fun φ : Module.Dual (ZMod 2) W => ¬ φ v = 0).card := by omega
    simp only [bitSign]
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, heq]
    ring

/-- First moment: for `0 ∉ X` the sign sums add up to `0` over the dual. -/
theorem sum_dual_sum_bitSign {X : Finset W} (hX0 : (0 : W) ∉ X) :
    ∑ φ : Module.Dual (ZMod 2) W, ∑ x ∈ X, bitSign (φ x) = 0 := by
  classical
  rw [sum_comm]
  refine sum_eq_zero fun x hx => ?_
  rw [sum_bitSign_dual, if_neg (fun h : x = 0 => hX0 (h ▸ hx))]

/-- Second moment: the squares of the sign sums add up to `|X| |W*|`. -/
theorem sum_dual_sq_sum_bitSign (X : Finset W) :
    ∑ φ : Module.Dual (ZMod 2) W, (∑ x ∈ X, bitSign (φ x)) ^ 2 =
      X.card * (Fintype.card (Module.Dual (ZMod 2) W) : ℤ) := by
  classical
  have h : ∀ φ : Module.Dual (ZMod 2) W, (∑ x ∈ X, bitSign (φ x)) ^ 2 =
      ∑ x ∈ X, ∑ y ∈ X, bitSign (φ (x + y)) := by
    intro φ
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [map_add, bitSign_add]
  simp_rw [h]
  rw [sum_comm]
  have hx : ∀ x ∈ X, ∑ φ : Module.Dual (ZMod 2) W, ∑ y ∈ X, bitSign (φ (x + y)) =
      (Fintype.card (Module.Dual (ZMod 2) W) : ℤ) := by
    intro x hx
    rw [sum_comm]
    simp_rw [sum_bitSign_dual]
    have hiff : ∀ y : W, x + y = 0 ↔ y = x := fun y =>
      ⟨fun h => by
        calc y = x + x + y := by rw [add_self_zmod_two, zero_add]
          _ = x + (x + y) := by abel
          _ = x := by rw [h, add_zero],
       fun h => by rw [h, add_self_zmod_two]⟩
    simp_rw [hiff]
    rw [sum_ite_eq' X x, if_pos hx]
  rw [sum_congr rfl hx, sum_const, nsmul_eq_mul]

/-- Third moment: for a cap the cubes of the sign sums add up to `0`. -/
theorem sum_dual_cube_sum_bitSign {X : Finset W} (hcap : ∀ a ∈ X, ∀ b ∈ X, a + b ∉ X) :
    ∑ φ : Module.Dual (ZMod 2) W, (∑ x ∈ X, bitSign (φ x)) ^ 3 = 0 := by
  classical
  have h : ∀ φ : Module.Dual (ZMod 2) W, (∑ x ∈ X, bitSign (φ x)) ^ 3 =
      ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, bitSign (φ (x + y + z)) := by
    intro φ
    rw [pow_succ, sq, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [map_add, map_add, bitSign_add, bitSign_add]
  simp_rw [h]
  rw [sum_comm]
  refine sum_eq_zero fun x hx => ?_
  rw [sum_comm]
  refine sum_eq_zero fun y hy => ?_
  rw [sum_comm]
  refine sum_eq_zero fun z hz => ?_
  rw [sum_bitSign_dual, if_neg]
  intro h0
  apply hcap x hx y hy
  have hz' : z = x + y := by
    calc z = (x + y) + (x + y) + z := by rw [add_self_zmod_two, zero_add]
      _ = (x + y) + (x + y + z) := by abel
      _ = x + y := by rw [h0, add_zero]
  rw [← hz']
  exact hz

end BlockingCubic

section BlockingCubicLaw

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Finite W]

/-- Moment law of sections: if `1 ≤ g` and every section `X ∩ ker φ` of a cap `X` has at least
`g` points, then `2 g < |X|` and `|X| < (|X| - 2 g)²`. -/
theorem card_lt_sq_of_sections {X : Finset W} (hcap : ∀ a ∈ X, ∀ b ∈ X, a + b ∉ X) {g : ℕ}
    (hg : 1 ≤ g)
    (hsec : ∀ φ : Module.Dual (ZMod 2) W, g ≤ (X.filter fun x => φ x = 0).card) :
    2 * g < X.card ∧ X.card < (X.card - 2 * g) ^ 2 := by
  classical
  have : Finite (Module.Dual (ZMod 2) W) :=
    Finite.of_injective (fun g : Module.Dual (ZMod 2) W => (g : W → ZMod 2))
      fun a b h => LinearMap.ext (congrFun h)
  let _ : Fintype (Module.Dual (ZMod 2) W) := Fintype.ofFinite _
  have hX0 : (0 : W) ∉ X := fun h0 => hcap 0 h0 0 h0 (by rw [add_zero]; exact h0)
  have hgn : g ≤ X.card := by
    have h := hsec 0
    simpa using h
  have hDpos : (0 : ℤ) < (Fintype.card (Module.Dual (ZMod 2) W) : ℤ) := by
    exact_mod_cast Fintype.card_pos
  have h1 := sum_dual_sum_bitSign (W := W) hX0
  have h2 := sum_dual_sq_sum_bitSign (W := W) X
  have h3 := sum_dual_cube_sum_bitSign (W := W) hcap
  generalize hD : (Fintype.card (Module.Dual (ZMod 2) W) : ℤ) = D at hDpos h2
  generalize hs : (fun φ : Module.Dual (ZMod 2) W => ∑ x ∈ X, bitSign (φ x)) = s
  have hs' : ∀ φ, ∑ x ∈ X, bitSign (φ x) = s φ := fun φ => by rw [← hs]
  simp only [hs'] at h1 h2 h3
  set n : ℤ := (X.card : ℤ) with hn
  set m : ℤ := n - 2 * g with hm
  have hsk : ∀ φ : Module.Dual (ZMod 2) W, s φ + m =
      2 * (((X.filter fun x => φ x = 0).card : ℤ) - g) := by
    intro φ
    rw [← hs', sum_bitSign_eq, hm, hn]
    ring
  have hlin : ∀ φ : Module.Dual (ZMod 2) W, 0 ≤ s φ + m := by
    intro φ
    rw [hsk]
    have h : (g : ℤ) ≤ ((X.filter fun x => φ x = 0).card : ℤ) := by exact_mod_cast hsec φ
    linarith
  have hterm : ∀ φ : Module.Dual (ZMod 2) W, 0 ≤ (s φ + m) * (m * s φ - n) ^ 2 :=
    fun φ => mul_nonneg (hlin φ) (sq_nonneg _)
  have hs0 : s 0 = n := by
    rw [← hs']
    simp [bitSign, hn]
  have hcard : ((univ : Finset (Module.Dual (ZMod 2) W)).card : ℤ) = D := by
    rw [card_univ, hD]
  have hval : ∑ φ : Module.Dual (ZMod 2) W, (s φ + m) * (m * s φ - n) ^ 2 =
      m * n * D * (m ^ 2 - n) := by
    have hexp : ∑ φ : Module.Dual (ZMod 2) W, (s φ + m) * (m * s φ - n) ^ 2 =
        ∑ φ : Module.Dual (ZMod 2) W, (m ^ 2 * s φ ^ 3 + (m ^ 3 - 2 * m * n) * s φ ^ 2 +
          (n ^ 2 - 2 * m ^ 2 * n) * s φ + m * n ^ 2) := by
      refine sum_congr rfl fun φ _ => ?_
      ring
    rw [hexp, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, h1, h2, h3, sum_const, nsmul_eq_mul, hcard]
    ring
  have hlinsum : ∑ φ : Module.Dual (ZMod 2) W, (s φ + m) = m * D := by
    rw [sum_add_distrib, h1, sum_const, nsmul_eq_mul, hcard]
    ring
  have hA1 : n + m ≤ m * D := by
    have h := single_le_sum (fun φ _ => hlin φ) (mem_univ (0 : Module.Dual (ZMod 2) W))
    rw [hlinsum, hs0] at h
    exact h
  have hA2 : (n + m) * (m * n - n) ^ 2 ≤ m * n * D * (m ^ 2 - n) := by
    have h := single_le_sum (fun φ _ => hterm φ) (mem_univ (0 : Module.Dual (ZMod 2) W))
    rw [hval, hs0] at h
    exact h
  have hg1 : (1 : ℤ) ≤ g := by exact_mod_cast hg
  have hgn' : (g : ℤ) ≤ n := by rw [hn]; exact_mod_cast hgn
  have hm1 : 1 ≤ m := by
    by_contra h
    push Not at h
    by_cases hm0' : m = 0
    · rw [hm0', zero_mul] at hA1
      linarith
    · have hneg : m < 0 := by
        rcases lt_or_gt_of_ne hm0' with h' | h'
        · exact h'
        · linarith [show m < 1 from h, show (0 : ℤ) < m from h']
      have := mul_neg_of_neg_of_pos hneg hDpos
      linarith
  have hnpos : 0 < n := by linarith
  have hlt : n < m ^ 2 := by
    by_contra h
    push Not at h
    have hR : m * n * D * (m ^ 2 - n) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have hL := hA2.trans hR
    have hq0 : (m * n - n) ^ 2 ≤ 0 := by
      by_contra hq
      push Not at hq
      have := mul_pos (show 0 < n + m by linarith) hq
      linarith
    have hq : m * n - n = 0 := by
      have h0 := le_antisymm hq0 (sq_nonneg _)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    have hm_one : m = 1 := by
      have h' : n * (m - 1) = 0 := by linarith
      rcases mul_eq_zero.1 h' with h'' | h''
      · linarith
      · linarith
    rw [hm_one] at hA2
    have : n * D * (1 - n) < 0 := mul_neg_of_pos_of_neg (mul_pos hnpos hDpos) (by linarith)
    nlinarith
  have h2g : 2 * g < X.card := by
    have : (2 * g : ℤ) < X.card := by linarith
    exact_mod_cast this
  refine ⟨h2g, ?_⟩
  have hcast : ((X.card - 2 * g : ℕ) : ℤ) = m := by
    rw [Nat.cast_sub h2g.le, hm, hn]
    push_cast
    ring
  have : (X.card : ℤ) < ((X.card - 2 * g : ℕ) : ℤ) ^ 2 := by
    rw [hcast]
    exact hlt
  exact_mod_cast this

/-- A cap meeting the kernel of every functional has at least `5` points. -/
theorem five_le_card_of_cap_of_one {X : Finset W} (hcap : ∀ a ∈ X, ∀ b ∈ X, a + b ∉ X)
    (h1 : ∀ φ : Module.Dual (ZMod 2) W, ∃ x ∈ X, φ x = 0) : 5 ≤ X.card := by
  have hsec : ∀ φ : Module.Dual (ZMod 2) W, 1 ≤ (X.filter fun x => φ x = 0).card := by
    intro φ
    obtain ⟨x, hx, hφ⟩ := h1 φ
    exact card_pos.2 ⟨x, mem_filter.2 ⟨hx, hφ⟩⟩
  obtain ⟨h2, h3⟩ := card_lt_sq_of_sections hcap le_rfl hsec
  by_contra hlt
  have hj : X.card - 2 * 1 ≤ 2 := by omega
  have hsq : (X.card - 2 * 1) ^ 2 ≤ 2 * (X.card - 2 * 1) := by
    rw [sq]
    exact Nat.mul_le_mul_right _ hj
  generalize (X.card - 2 * 1) ^ 2 = Q at h3 hsq
  omega

/-- A cap meeting every common kernel of two functionals has at least `14` points: each section
`X ∩ ker φ` meets the kernel of every functional, so it has at least `5` points. -/
theorem fourteen_le_card_of_cap_of_two {X : Finset W} (hcap : ∀ a ∈ X, ∀ b ∈ X, a + b ∉ X)
    (h2 : ∀ φ ψ : Module.Dual (ZMod 2) W, ∃ x ∈ X, φ x = 0 ∧ ψ x = 0) : 14 ≤ X.card := by
  have hsec : ∀ φ : Module.Dual (ZMod 2) W, 5 ≤ (X.filter fun x => φ x = 0).card := by
    intro φ
    refine five_le_card_of_cap_of_one (fun a ha b hb h =>
      hcap a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 (mem_filter.1 h).1) fun ψ => ?_
    obtain ⟨x, hx, hφ, hψ⟩ := h2 φ ψ
    exact ⟨x, mem_filter.2 ⟨hx, hφ⟩, hψ⟩
  obtain ⟨h2', h3⟩ := card_lt_sq_of_sections hcap (by norm_num) hsec
  by_contra hlt
  have hj : X.card - 2 * 5 ≤ 3 := by omega
  have hsq : (X.card - 2 * 5) ^ 2 ≤ 3 * (X.card - 2 * 5) := by
    rw [sq]
    exact Nat.mul_le_mul_right _ hj
  generalize (X.card - 2 * 5) ^ 2 = Q at h3 hsq
  omega

/-- A cap meeting every common kernel of three functionals has at least `34` points: each
section `X ∩ ker φ` meets every common kernel of two functionals, so it has at least `14`
points. -/
theorem thirty_four_le_card_of_cap_of_three {X : Finset W}
    (hcap : ∀ a ∈ X, ∀ b ∈ X, a + b ∉ X)
    (h3 : ∀ φ ψ χ : Module.Dual (ZMod 2) W, ∃ x ∈ X, φ x = 0 ∧ ψ x = 0 ∧ χ x = 0) :
    34 ≤ X.card := by
  have hsec : ∀ φ : Module.Dual (ZMod 2) W, 14 ≤ (X.filter fun x => φ x = 0).card := by
    intro φ
    refine fourteen_le_card_of_cap_of_two (fun a ha b hb h =>
      hcap a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 (mem_filter.1 h).1) fun ψ χ => ?_
    obtain ⟨x, hx, hφ, hψ, hχ⟩ := h3 φ ψ χ
    exact ⟨x, mem_filter.2 ⟨hx, hφ⟩, hψ, hχ⟩
  obtain ⟨h2', h3'⟩ := card_lt_sq_of_sections hcap (by norm_num) hsec
  by_contra hlt
  have hj : X.card - 2 * 14 ≤ 5 := by omega
  have hsq : (X.card - 2 * 14) ^ 2 ≤ 5 * (X.card - 2 * 14) := by
    rw [sq]
    exact Nat.mul_le_mul_right _ hj
  generalize (X.card - 2 * 14) ^ 2 = Q at h3' hsq
  omega

end BlockingCubicLaw

section SaturatedBlocking

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Blocking law of the class: for a cap `S` with `8 cm (capGraph S) < |V|`, saturated at every
subgroup of index `16`, every outer direction `d` has `68 ≤ |T_d|`. -/
theorem sixty_eight_le_card_filter_of_saturated [Fintype V] [DecidableEq V] {S : Finset V}
    (hcap : ∀ a ∈ S, ∀ a' ∈ S, a + a' ∉ S)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S)
    {d : V} (hd0 : d ≠ 0) (hdS : d ∉ S) :
    68 ≤ (S.filter fun a => a + d ∈ S).card := by
  classical
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hd0
  have hXS : ∀ a ∈ (S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0), a ∈ S :=
    fun a ha => (mem_filter.1 (mem_filter.1 ha).1).1
  have hXcap : ∀ a ∈ (S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0),
      ∀ b ∈ (S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0),
        a + b ∉ (S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0) :=
    fun a ha b hb h => hcap a (hXS a ha) b (hXS b hb) (hXS _ h)
  have h3 : ∀ φ₁ φ₂ φ₃ : Module.Dual (ZMod 2) V,
      ∃ x ∈ (S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0),
        φ₁ x = 0 ∧ φ₂ x = 0 ∧ φ₃ x = 0 := by
    intro φ₁ φ₂ φ₃
    let f : Fin 4 → Module.Dual (ZMod 2) V := ![φ₁, φ₂, φ₃, ψ]
    have hK0 : (0 : V) ∈ univ.filter fun v : V => ∀ i, f i v = 0 :=
      mem_filter.2 ⟨mem_univ _, fun i => map_zero (f i)⟩
    have hKadd : ∀ x ∈ univ.filter (fun v : V => ∀ i, f i v = 0),
        ∀ y ∈ univ.filter (fun v : V => ∀ i, f i v = 0),
          x + y ∈ univ.filter fun v : V => ∀ i, f i v = 0 := fun x hx y hy =>
      mem_filter.2 ⟨mem_univ _, fun i => by
        rw [map_add, (mem_filter.1 hx).2 i, (mem_filter.1 hy).2 i, add_zero]⟩
    have hdK : d ∉ univ.filter fun v : V => ∀ i, f i v = 0 := fun h => by
      have h4 : ψ d = 0 := (mem_filter.1 h).2 3
      rw [hψ] at h4
      exact one_ne_zero h4
    by_contra hno
    have hTK : ∀ u ∈ univ.filter (fun v : V => ∀ i, f i v = 0), ¬ (u ∈ S ∧ u + d ∈ S) := by
      rintro u hu ⟨huS, hud⟩
      have hfu := (mem_filter.1 hu).2
      exact hno ⟨u, mem_filter.2 ⟨mem_filter.2 ⟨huS, hud⟩, hfu 3⟩, hfu 0, hfu 1, hfu 2⟩
    have h32 := thirty_two_mul_card_le_of_avoid hcm hsat hdS hK0 hKadd hdK hTK
    have hKpos : 0 < (univ.filter fun v : V => ∀ i, f i v = 0).card := card_pos.2 ⟨0, hK0⟩
    rcases card_eq_or_le_of_pi_dual f with h | h <;> omega
  have h34 := thirty_four_le_card_of_cap_of_three hXcap h3
  have hswap : ((S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0)).card =
      ((S.filter fun a => a + d ∈ S).filter (fun a => ¬ ψ a = 0)).card := by
    refine card_nbij' (fun a => a + d) (fun a => a + d) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [mem_coe, mem_filter] at ha ⊢
      refine ⟨⟨ha.1.2, ?_⟩, ?_⟩
      · rw [add_assoc, add_self_zmod_two, add_zero]
        exact ha.1.1
      · rw [map_add, ha.2, hψ, zero_add]
        exact one_ne_zero
    · intro a ha
      simp only [mem_coe, mem_filter] at ha ⊢
      refine ⟨⟨ha.1.2, ?_⟩, ?_⟩
      · rw [add_assoc, add_self_zmod_two, add_zero]
        exact ha.1.1
      · rw [map_add, hψ]
        rcases zmod_two_cases (ψ a) with h | h
        · exact absurd h ha.2
        · exact h
    · intro a _
      simp only [add_assoc, add_self_zmod_two, add_zero]
    · intro a _
      simp only [add_assoc, add_self_zmod_two, add_zero]
  have hsplit := card_filter_add_card_filter_not (s := S.filter fun a => a + d ∈ S)
    (fun a => ψ a = 0)
  omega

/-- On the class a cap has `68 |V| ≤ |S|² + 67 |S| + 68`. -/
theorem sixty_eight_mul_card_le_sq_of_saturated [Fintype V] {S : Finset V}
    (hcap : ∀ a ∈ S, ∀ a' ∈ S, a + a' ∉ S)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S) :
    68 * Fintype.card V ≤ S.card * S.card + 67 * S.card + 68 := by
  classical
  by_contra hlt
  replace hlt := not_le.1 hlt
  have h : S.card * S.card + 67 * S.card < (67 + 1) * (Fintype.card V - 1) := by
    generalize S.card * S.card = Q at hlt ⊢
    omega
  obtain ⟨d, hd0, hdS, hd⟩ := exists_light_of_sq_lt hcap 67 h
  have h68 := sixty_eight_le_card_filter_of_saturated hcap hcm hsat hd0 hdS
  omega

end SaturatedBlocking

end HadwigerAndPlane
