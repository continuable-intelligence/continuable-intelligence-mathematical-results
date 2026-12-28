import HadwigerAndPlane.CapBlockingQuartic
import HadwigerAndPlane.CapSumsetPowerTwo

set_option autoImplicit false

/-!
# Walsh sums over a subgroup of the dual and the codimension-four blocking level

For a `ZMod 2`-module `W`, a finite set `X` and a subgroup `L` of the dual (a finset with `0` and
closed under addition), write `L^⊥` for the points where every functional of `L` vanishes. The
Poisson identity reads `∑_{ξ ∈ L} ∑_{x ∈ X} bitSign (ξ x) = |L| |X ∩ L^⊥|`.

* `sum_subgroup_dual_sum_bitSign`: the Poisson identity.
* `card_filter_annihilator_le_iff`: `|X ∩ L^⊥| ≤ x` iff the sign sums over `L \ {0}` add up to at
  most `|L| x - |X|`; `exists_heavy_of_card_filter_annihilator_le`: then one of them, times
  `|L| - 1`, is at most `|L| x - |X|`.
* `exists_mem_annihilator_of_flat`: for `Y` with `Y + d = Y` and `ξ₀ ∈ L` with `ξ₀ d = 1`, if
  `(|L| - 2) s ξ > -2 |Y|` at every `ξ ≠ 0` of `L` with `ξ d = 0`, then `Y` meets `L^⊥`.
* `eighty_seven_le_card_of_cap_of_four`: a cap meeting every common kernel of four functionals
  has at least `87` points.
* `one_hundred_seventy_four_le_card_filter_of_index`: on the class, if every subgroup of index
  `32` avoiding `T_d ∪ {d}` forces `|V| ≤ 8 cm`, then `174 ≤ |T_d|`.
* `one_hundred_seventy_four_le_card_filter_of_flat`: on any cap, if
  `15 ∑_{a ∈ T_d} bitSign (ξ a) > -|T_d|` at every `ξ ≠ 0` with `ξ d = 0`, then `174 ≤ |T_d|`.
* `two_hundred_fifty_six_le_of_index`, `two_hundred_fifty_six_le_of_flat`: one such direction
  bounds every `M` of the outer sumsets by `256 ≤ M`.
* `not_band_twenty`: the outer band premise fails at `N = 2 ^ 20` on the floors
  `68 N ≤ s² + 67 s + 68` and `256 ≤ M`.

No enumeration: an involution on `L`, the Poisson identity, the quartic law at `g = 38`.
-/

namespace HadwigerAndPlane

open Finset

open scoped Pointwise

section WalshAnnihilator

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- The sign sum at `v` vanishes over a subgroup `L` of the dual holding `ξ₀` with `ξ₀ v = 1`:
`ξ ↦ ξ + ξ₀` permutes `L` and changes the sign at `v`. -/
theorem sum_bitSign_eq_zero_of_mem_dual {L : Finset (Module.Dual (ZMod 2) W)}
    (hLadd : ∀ ξ ∈ L, ∀ η ∈ L, ξ + η ∈ L) {ξ₀ : Module.Dual (ZMod 2) W} (hξ₀ : ξ₀ ∈ L)
    {v : W} (hv : ξ₀ v = 1) : ∑ ξ ∈ L, bitSign (ξ v) = 0 := by
  have hone : bitSign (1 : ZMod 2) = -1 := by
    unfold bitSign
    exact if_neg one_ne_zero
  have h : ∑ ξ ∈ L, bitSign (ξ v) = ∑ ξ ∈ L, bitSign ((ξ + ξ₀) v) := by
    refine sum_nbij' (fun ξ => ξ + ξ₀) (fun ξ => ξ + ξ₀) ?_ ?_ ?_ ?_ ?_
    · intro ξ hξ
      exact hLadd ξ hξ ξ₀ hξ₀
    · intro ξ hξ
      exact hLadd ξ hξ ξ₀ hξ₀
    · intro ξ _
      simp only [add_add_cancel_two]
    · intro ξ _
      simp only [add_add_cancel_two]
    · intro ξ _
      simp only [add_add_cancel_two]
  have h' : ∑ ξ ∈ L, bitSign ((ξ + ξ₀) v) = -∑ ξ ∈ L, bitSign (ξ v) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun ξ _ => ?_
    rw [LinearMap.add_apply, bitSign_add, hv, hone]
    ring
  linarith

/-- Orthogonality over a subgroup `L` of the dual: the sign sum at `v` is `|L|` when every
functional of `L` vanishes at `v`, and `0` otherwise. -/
theorem sum_bitSign_subgroup_dual {L : Finset (Module.Dual (ZMod 2) W)}
    (hLadd : ∀ ξ ∈ L, ∀ η ∈ L, ξ + η ∈ L) (v : W) :
    ∑ ξ ∈ L, bitSign (ξ v) = if ∀ ξ ∈ L, ξ v = 0 then (L.card : ℤ) else 0 := by
  split_ifs with h
  · have hzero : bitSign (0 : ZMod 2) = 1 := by
      unfold bitSign
      exact if_pos rfl
    have h1 : ∀ ξ ∈ L, bitSign (ξ v) = 1 := fun ξ hξ => by rw [h ξ hξ, hzero]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
  · push Not at h
    obtain ⟨ξ₀, hξ₀, hv⟩ := h
    exact sum_bitSign_eq_zero_of_mem_dual hLadd hξ₀ (eq_one_of_ne_zero_of_zmod_two hv)

/-- The Poisson identity for a subgroup `L` of the dual:
`∑_{ξ ∈ L} ∑_{x ∈ X} bitSign (ξ x) = |L| |X ∩ L^⊥|`. -/
theorem sum_subgroup_dual_sum_bitSign {L : Finset (Module.Dual (ZMod 2) W)}
    (hLadd : ∀ ξ ∈ L, ∀ η ∈ L, ξ + η ∈ L) (X : Finset W) :
    ∑ ξ ∈ L, ∑ x ∈ X, bitSign (ξ x) =
      L.card * ((X.filter fun x => ∀ ξ ∈ L, ξ x = 0).card : ℤ) := by
  rw [sum_comm]
  have hpt : ∀ x ∈ X, ∑ ξ ∈ L, bitSign (ξ x) =
      if ∀ ξ ∈ L, ξ x = 0 then (L.card : ℤ) else 0 :=
    fun x _ => sum_bitSign_subgroup_dual hLadd x
  rw [sum_congr rfl hpt, ← sum_filter, sum_const, nsmul_eq_mul]
  ring

/-- The Walsh mass on `L`: `|X ∩ L^⊥| ≤ x` iff the sign sums over `L \ {0}` add up to at most
`|L| x - |X|`. -/
theorem card_filter_annihilator_le_iff [DecidableEq (Module.Dual (ZMod 2) W)]
    {L : Finset (Module.Dual (ZMod 2) W)} (hL0 : 0 ∈ L)
    (hLadd : ∀ ξ ∈ L, ∀ η ∈ L, ξ + η ∈ L) (X : Finset W) (x : ℕ) :
    (X.filter fun y => ∀ ξ ∈ L, ξ y = 0).card ≤ x ↔
      ∑ ξ ∈ L.erase 0, ∑ y ∈ X, bitSign (ξ y) ≤ L.card * (x : ℤ) - X.card := by
  have hP := sum_subgroup_dual_sum_bitSign hLadd X
  have hE : ∑ y ∈ X, bitSign ((0 : Module.Dual (ZMod 2) W) y) +
      ∑ ξ ∈ L.erase 0, ∑ y ∈ X, bitSign (ξ y) = ∑ ξ ∈ L, ∑ y ∈ X, bitSign (ξ y) :=
    add_sum_erase L (fun ξ => ∑ y ∈ X, bitSign (ξ y)) hL0
  have h0 : ∑ y ∈ X, bitSign ((0 : Module.Dual (ZMod 2) W) y) = X.card := by
    have hzero : bitSign (0 : ZMod 2) = 1 := by
      unfold bitSign
      exact if_pos rfl
    simp only [LinearMap.zero_apply, hzero, sum_const, nsmul_eq_mul, mul_one]
  have hLpos : (0 : ℤ) < L.card := by exact_mod_cast card_pos.2 ⟨0, hL0⟩
  constructor
  · intro h
    have hc : ((X.filter fun y => ∀ ξ ∈ L, ξ y = 0).card : ℤ) ≤ x := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hc hLpos.le
    linarith
  · intro h
    have hc : (L.card : ℤ) * (X.filter fun y => ∀ ξ ∈ L, ξ y = 0).card ≤ L.card * x := by
      linarith
    exact_mod_cast le_of_mul_le_mul_left hc hLpos

/-- A light annihilator needs a heavy coefficient: if `|X ∩ L^⊥| ≤ x` and `2 ≤ |L|`, some
`ξ ≠ 0` of `L` has `(|L| - 1) ∑_{y ∈ X} bitSign (ξ y) ≤ |L| x - |X|`. -/
theorem exists_heavy_of_card_filter_annihilator_le {L : Finset (Module.Dual (ZMod 2) W)}
    (hL0 : 0 ∈ L) (hLadd : ∀ ξ ∈ L, ∀ η ∈ L, ξ + η ∈ L) (hL2 : 2 ≤ L.card) (X : Finset W)
    {x : ℕ} (hx : (X.filter fun y => ∀ ξ ∈ L, ξ y = 0).card ≤ x) :
    ∃ ξ ∈ L, ξ ≠ 0 ∧
      ((L.card : ℤ) - 1) * ∑ y ∈ X, bitSign (ξ y) ≤ L.card * (x : ℤ) - X.card := by
  classical
  have hsum := (card_filter_annihilator_le_iff hL0 hLadd X x).1 hx
  by_contra hno
  push Not at hno
  have hne : (L.erase 0).Nonempty := by
    rw [← card_pos, card_erase_of_mem hL0]
    omega
  have hlt : ∑ ξ ∈ L.erase 0, ((L.card : ℤ) * x - X.card) <
      ∑ ξ ∈ L.erase 0, ((L.card : ℤ) - 1) * ∑ y ∈ X, bitSign (ξ y) :=
    sum_lt_sum_of_nonempty hne fun ξ hξ => hno ξ (mem_of_mem_erase hξ) (ne_of_mem_erase hξ)
  rw [sum_const, card_erase_of_mem hL0, ← mul_sum, nsmul_eq_mul] at hlt
  have hc : ((L.card - 1 : ℕ) : ℤ) = (L.card : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ L.card), Nat.cast_one]
  rw [hc] at hlt
  have hpos : (0 : ℤ) ≤ (L.card : ℤ) - 1 := by
    have : (2 : ℤ) ≤ L.card := by exact_mod_cast hL2
    linarith
  have := mul_le_mul_of_nonneg_left hsum hpos
  linarith

/-- A set with `Y + d = Y` has sign sum `0` at every `ξ` with `ξ d = 1`. -/
theorem sum_bitSign_eq_zero_of_invariant {Y : Finset W} {d : W} (hY : ∀ y ∈ Y, y + d ∈ Y)
    {ξ : Module.Dual (ZMod 2) W} (hξ : ξ d = 1) : ∑ y ∈ Y, bitSign (ξ y) = 0 := by
  have hone : bitSign (1 : ZMod 2) = -1 := by
    unfold bitSign
    exact if_neg one_ne_zero
  have h : ∑ y ∈ Y, bitSign (ξ y) = ∑ y ∈ Y, bitSign (ξ (y + d)) := by
    refine sum_nbij' (fun y => y + d) (fun y => y + d) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      exact hY y hy
    · intro y hy
      exact hY y hy
    · intro y _
      simp only [add_add_cancel_two]
    · intro y _
      simp only [add_add_cancel_two]
    · intro y _
      simp only [add_add_cancel_two]
  have h' : ∑ y ∈ Y, bitSign (ξ (y + d)) = -∑ y ∈ Y, bitSign (ξ y) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [map_add, bitSign_add, hξ, hone]
    ring
  linarith

/-- Halving: in a subgroup `K` holding `k₀` with `c k₀ = 1`, for an additive `c` to `ZMod 2`,
the zeros of `c` are half of `K`. -/
theorem two_mul_card_filter_eq_of_mem {G : Type} [AddCommGroup G] [Module (ZMod 2) G]
    {K : Finset G} (hKadd : ∀ a ∈ K, ∀ b ∈ K, a + b ∈ K) (c : G → ZMod 2)
    (hc : ∀ a b, c (a + b) = c a + c b) {k₀ : G} (hk₀ : k₀ ∈ K) (h1 : c k₀ = 1) :
    2 * (K.filter fun a => c a = 0).card = K.card := by
  have hswap : (K.filter fun a => c a = 0).card = (K.filter fun a => ¬ c a = 0).card := by
    refine card_nbij' (fun a => a + k₀) (fun a => a + k₀) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [mem_coe, mem_filter] at ha ⊢
      refine ⟨hKadd a ha.1 k₀ hk₀, ?_⟩
      rw [hc, ha.2, h1, zero_add]
      exact one_ne_zero
    · intro a ha
      simp only [mem_coe, mem_filter] at ha ⊢
      refine ⟨hKadd a ha.1 k₀ hk₀, ?_⟩
      rw [hc, h1, eq_one_of_ne_zero_of_zmod_two ha.2]
      exact add_self_zmod_two (1 : ZMod 2)
    · intro a _
      simp only [add_add_cancel_two]
    · intro a _
      simp only [add_add_cancel_two]
  have hsplit := card_filter_add_card_filter_not (s := K) (fun a => c a = 0)
  omega

/-- Flatness law: for a nonempty `Y` with `Y + d = Y` and a subgroup `L` of the dual holding `ξ₀`
with `ξ₀ d = 1`, if `-2 |Y| < (|L| - 2) ∑_{y ∈ Y} bitSign (ξ y)` at every `ξ ≠ 0` of `L` with
`ξ d = 0`, then some point of `Y` lies in `L^⊥`. -/
theorem exists_mem_annihilator_of_flat {Y : Finset W} {d : W} (hYd : ∀ y ∈ Y, y + d ∈ Y)
    (hY : Y.Nonempty) {L : Finset (Module.Dual (ZMod 2) W)} (hL0 : 0 ∈ L)
    (hLadd : ∀ ξ ∈ L, ∀ η ∈ L, ξ + η ∈ L) {ξ₀ : Module.Dual (ZMod 2) W} (hξ₀ : ξ₀ ∈ L)
    (hξ₀d : ξ₀ d = 1)
    (hflat : ∀ ξ ∈ L, ξ ≠ 0 → ξ d = 0 →
      -2 * (Y.card : ℤ) < ((L.card : ℤ) - 2) * ∑ y ∈ Y, bitSign (ξ y)) :
    ∃ y ∈ Y, ∀ ξ ∈ L, ξ y = 0 := by
  classical
  have hP := sum_subgroup_dual_sum_bitSign hLadd Y
  set L₀ := L.filter (fun ξ : Module.Dual (ZMod 2) W => ξ d = 0) with hL₀
  have hsplit : ∑ ξ ∈ L₀, ∑ y ∈ Y, bitSign (ξ y) +
      ∑ ξ ∈ L.filter (fun ξ : Module.Dual (ZMod 2) W => ¬ ξ d = 0), ∑ y ∈ Y, bitSign (ξ y) =
        ∑ ξ ∈ L, ∑ y ∈ Y, bitSign (ξ y) :=
    sum_filter_add_sum_filter_not L (fun ξ : Module.Dual (ZMod 2) W => ξ d = 0)
      (fun ξ => ∑ y ∈ Y, bitSign (ξ y))
  have hodd : ∑ ξ ∈ L.filter (fun ξ : Module.Dual (ZMod 2) W => ¬ ξ d = 0),
      ∑ y ∈ Y, bitSign (ξ y) = 0 :=
    sum_eq_zero fun ξ hξ =>
      sum_bitSign_eq_zero_of_invariant hYd (eq_one_of_ne_zero_of_zmod_two (mem_filter.1 hξ).2)
  have hL0f : (0 : Module.Dual (ZMod 2) W) ∈ L₀ := mem_filter.2 ⟨hL0, LinearMap.zero_apply d⟩
  have heven : ∑ y ∈ Y, bitSign ((0 : Module.Dual (ZMod 2) W) y) +
      ∑ ξ ∈ L₀.erase 0, ∑ y ∈ Y, bitSign (ξ y) = ∑ ξ ∈ L₀, ∑ y ∈ Y, bitSign (ξ y) :=
    add_sum_erase L₀ (fun ξ => ∑ y ∈ Y, bitSign (ξ y)) hL0f
  have h0 : ∑ y ∈ Y, bitSign ((0 : Module.Dual (ZMod 2) W) y) = Y.card := by
    have hzero : bitSign (0 : ZMod 2) = 1 := by
      unfold bitSign
      exact if_pos rfl
    simp only [LinearMap.zero_apply, hzero, sum_const, nsmul_eq_mul, mul_one]
  have hhalf : 2 * L₀.card = L.card :=
    two_mul_card_filter_eq_of_mem hLadd (fun ξ : Module.Dual (ZMod 2) W => ξ d)
      (fun ξ η => LinearMap.add_apply ξ η d) hξ₀ hξ₀d
  have hm := card_erase_add_one hL0f
  have hLc : (L.card : ℤ) - 2 = 2 * ((L₀.erase 0).card : ℤ) := by
    have h2 : L.card = 2 * (L₀.erase 0).card + 2 := by omega
    rw [h2]
    push_cast
    ring
  have hterm : ∀ ξ ∈ L₀.erase 0,
      1 - (Y.card : ℤ) ≤ ((L₀.erase 0).card : ℤ) * ∑ y ∈ Y, bitSign (ξ y) := by
    intro ξ hξ
    have hξL := mem_filter.1 (mem_of_mem_erase hξ)
    have h := hflat ξ hξL.1 (ne_of_mem_erase hξ) hξL.2
    rw [hLc, mul_assoc] at h
    generalize ((L₀.erase 0).card : ℤ) * ∑ y ∈ Y, bitSign (ξ y) = Q at h ⊢
    omega
  have hsum : ((L₀.erase 0).card : ℤ) * (1 - (Y.card : ℤ)) ≤
      ((L₀.erase 0).card : ℤ) * ∑ ξ ∈ L₀.erase 0, ∑ y ∈ Y, bitSign (ξ y) := by
    rw [mul_sum]
    calc ((L₀.erase 0).card : ℤ) * (1 - (Y.card : ℤ)) =
          ∑ ξ ∈ L₀.erase 0, (1 - (Y.card : ℤ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum hterm
  have hYpos : (0 : ℤ) < Y.card := by exact_mod_cast card_pos.2 hY
  have hpos : 0 < ∑ ξ ∈ L, ∑ y ∈ Y, bitSign (ξ y) := by
    rcases Nat.eq_zero_or_pos (L₀.erase 0).card with hm0 | hm0
    · rw [card_eq_zero.1 hm0, sum_empty] at heven
      linarith
    · have hmz : (0 : ℤ) < ((L₀.erase 0).card : ℤ) := by exact_mod_cast hm0
      have := le_of_mul_le_mul_left hsum hmz
      linarith
  rw [hP] at hpos
  have hc : 0 < (Y.filter fun y => ∀ ξ ∈ L, ξ y = 0).card := by
    by_contra hc0
    have h00 : (Y.filter fun y => ∀ ξ ∈ L, ξ y = 0).card = 0 := by omega
    rw [h00] at hpos
    simp at hpos
  obtain ⟨y, hy⟩ := card_pos.1 hc
  exact ⟨y, (mem_filter.1 hy).1, (mem_filter.1 hy).2⟩

end WalshAnnihilator

section CodimensionFour

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Finite W]

/-- A cap meeting every common kernel of four functionals has at least `87` points: each section
has at least `38` points, so `|X| ≤ (|X| - 77)² + 1` with `|X| ≥ 77`. -/
theorem eighty_seven_le_card_of_cap_of_four {X : Finset W}
    (hcap : ∀ a ∈ X, ∀ b ∈ X, a + b ∉ X)
    (h4 : ∀ φ ψ χ ω : Module.Dual (ZMod 2) W,
      ∃ x ∈ X, φ x = 0 ∧ ψ x = 0 ∧ χ x = 0 ∧ ω x = 0) :
    87 ≤ X.card := by
  have hsec : ∀ φ : Module.Dual (ZMod 2) W, 38 ≤ (X.filter fun x => φ x = 0).card := by
    intro φ
    refine thirty_eight_le_card_of_cap_of_three (fun a ha b hb h =>
      hcap a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 (mem_filter.1 h).1) fun ψ χ ω => ?_
    obtain ⟨x, hx, hφ, hψ, hχ, hω⟩ := h4 φ ψ χ ω
    exact ⟨x, mem_filter.2 ⟨hx, hφ⟩, hψ, hχ, hω⟩
  obtain ⟨h2g, -⟩ := card_lt_sq_of_sections hcap (by norm_num) hsec
  have hq := card_le_sq_add_one_of_sections hcap (by norm_num) hsec
  by_contra hlt
  have hj : X.card - 2 * 38 - 1 ≤ 9 := by omega
  have hsq : (X.card - 2 * 38 - 1) ^ 2 ≤ 9 * (X.card - 2 * 38 - 1) := by
    rw [sq]
    exact Nat.mul_le_mul_right _ hj
  generalize (X.card - 2 * 38 - 1) ^ 2 = Q at hq hsq
  omega

end CodimensionFour

section IndexThirtyTwo

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- The common kernel of five functionals has index at most `32`. -/
theorem card_le_thirty_two_mul_card_of_pi_dual [Fintype V]
    (f : Fin 5 → Module.Dual (ZMod 2) V) :
    Fintype.card V ≤ 32 * (univ.filter fun v : V => ∀ i, f i v = 0).card := by
  classical
  set Φ : V →+ (Fin 5 → ZMod 2) := (LinearMap.pi f).toAddMonoidHom with hΦ
  have hmem : ∀ v, v ∈ Φ.ker ↔ ∀ i, f i v = 0 := by
    intro v
    rw [AddMonoidHom.mem_ker, funext_iff]
    exact Iff.rfl
  have hK : Nat.card Φ.ker = (univ.filter fun v : V => ∀ i, f i v = 0).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight hmem)
  have hidx := AddSubgroup.index_mul_card (H := Φ.ker)
  rw [AddSubgroup.index_ker, hK, Nat.card_eq_fintype_card (α := V)] at hidx
  have h32 : Nat.card (Fin 5 → ZMod 2) = 32 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  have hdvd : Nat.card Φ.range ∣ 32 := h32 ▸ AddSubgroup.card_addSubgroup_dvd_card Φ.range
  have hle : Nat.card Φ.range ≤ 32 := Nat.le_of_dvd (by norm_num) hdvd
  rw [← hidx]
  exact Nat.mul_le_mul_right _ hle

/-- Index-`32` avoidance at one outer direction gives the codimension-five blocking floor: on
the class, if every subgroup `P` of index `32` with `d ∉ P` and no point of `T_d` forces
`|V| ≤ 8 cm`, then `174 ≤ |T_d|`. -/
theorem one_hundred_seventy_four_le_card_filter_of_index [Fintype V] [DecidableEq V]
    {S : Finset V} (hcap : ∀ a ∈ S, ∀ a' ∈ S, a + a' ∉ S)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S)
    {d : V} (hd0 : d ≠ 0) (hdS : d ∉ S)
    (hindex : ∀ P : Finset V, (0 : V) ∈ P → (∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) →
      Fintype.card V = 32 * P.card → d ∉ P → (∀ u ∈ P, ¬ (u ∈ S ∧ u + d ∈ S)) →
        Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S)) :
    174 ≤ (S.filter fun a => a + d ∈ S).card := by
  classical
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hd0
  have hXS : ∀ a ∈ (S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0), a ∈ S :=
    fun a ha => (mem_filter.1 (mem_filter.1 ha).1).1
  have hXcap : ∀ a ∈ (S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0),
      ∀ b ∈ (S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0),
        a + b ∉ (S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0) :=
    fun a ha b hb h => hcap a (hXS a ha) b (hXS b hb) (hXS _ h)
  have h4 : ∀ φ₁ φ₂ φ₃ φ₄ : Module.Dual (ZMod 2) V,
      ∃ x ∈ (S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0),
        φ₁ x = 0 ∧ φ₂ x = 0 ∧ φ₃ x = 0 ∧ φ₄ x = 0 := by
    intro φ₁ φ₂ φ₃ φ₄
    let f : Fin 5 → Module.Dual (ZMod 2) V := ![φ₁, φ₂, φ₃, φ₄, ψ]
    have hK0 : (0 : V) ∈ univ.filter fun v : V => ∀ i, f i v = 0 :=
      mem_filter.2 ⟨mem_univ _, fun i => map_zero (f i)⟩
    have hKadd : ∀ x ∈ univ.filter (fun v : V => ∀ i, f i v = 0),
        ∀ y ∈ univ.filter (fun v : V => ∀ i, f i v = 0),
          x + y ∈ univ.filter fun v : V => ∀ i, f i v = 0 := fun x hx y hy =>
      mem_filter.2 ⟨mem_univ _, fun i => by
        rw [map_add, (mem_filter.1 hx).2 i, (mem_filter.1 hy).2 i, add_zero]⟩
    have hdK : d ∉ univ.filter fun v : V => ∀ i, f i v = 0 := fun h => by
      have h5 : ψ d = 0 := (mem_filter.1 h).2 4
      rw [hψ] at h5
      exact one_ne_zero h5
    by_contra hno
    have hTK : ∀ u ∈ univ.filter (fun v : V => ∀ i, f i v = 0), ¬ (u ∈ S ∧ u + d ∈ S) := by
      rintro u hu ⟨huS, hud⟩
      have hfu := (mem_filter.1 hu).2
      exact hno ⟨u, mem_filter.2 ⟨mem_filter.2 ⟨huS, hud⟩, hfu 4⟩, hfu 0, hfu 1, hfu 2, hfu 3⟩
    have h32 := thirty_two_mul_card_le_of_avoid hcm hsat hdS hK0 hKadd hdK hTK
    have hle := card_le_thirty_two_mul_card_of_pi_dual f
    have h8 := hindex _ hK0 hKadd (by omega) hdK hTK
    omega
  have h87 := eighty_seven_le_card_of_cap_of_four hXcap h4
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

/-- One outer direction with that index-`32` law bounds every `M` of the outer sumsets on the class:
`256 ≤ M`, from `174 ≤ |T_d|` and the power-of-two sumset law at `k = 8`. -/
theorem two_hundred_fifty_six_le_of_index [Fintype V] [DecidableEq V] {S : Finset V} {M : ℕ}
    (hcap : ∀ a ∈ S, ∀ a' ∈ S, a + a' ∉ S)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S)
    {d : V} (hd0 : d ≠ 0) (hdS : d ∉ S)
    (hindex : ∀ P : Finset V, (0 : V) ∈ P → (∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) →
      Fintype.card V = 32 * P.card → d ∉ P → (∀ u ∈ P, ¬ (u ∈ S ∧ u + d ∈ S)) →
        Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S))
    (hM : ∀ e : V, e ≠ 0 → e ∉ S →
      ((S.filter fun a => a + e ∈ S) + (S.filter fun a => a + e ∈ S)).card ≤ M) :
    256 ≤ M := by
  have h174 := one_hundred_seventy_four_le_card_filter_of_index hcap hcm hsat hd0 hdS hindex
  have hne : (S.filter fun a => a + d ∈ S).Nonempty := card_pos.1 (by omega)
  have h8 : (2 : ℕ) ^ 8 = 256 := by norm_num
  have h := two_pow_le_card_add_of_lt 8 hne hne (by rw [h8]; omega)
  rw [h8] at h
  exact h.trans (hM d hd0 hdS)

/-- Flatness at `1/15` gives the codimension-five blocking floor on any cap: if
`-|T_d| < 15 ∑_{a ∈ T_d} bitSign (ξ a)` at every `ξ ≠ 0` with `ξ d = 0`, then `174 ≤ |T_d|`. -/
theorem one_hundred_seventy_four_le_card_filter_of_flat [Finite V] [DecidableEq V]
    {S : Finset V} (hcap : ∀ a ∈ S, ∀ a' ∈ S, a + a' ∉ S) {d : V} (hd0 : d ≠ 0)
    (hT : (S.filter fun a => a + d ∈ S).Nonempty)
    (hflat : ∀ ξ : Module.Dual (ZMod 2) V, ξ ≠ 0 → ξ d = 0 →
      -((S.filter fun a => a + d ∈ S).card : ℤ) <
        15 * ∑ a ∈ S.filter (fun a => a + d ∈ S), bitSign (ξ a)) :
    174 ≤ (S.filter fun a => a + d ∈ S).card := by
  classical
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hd0
  have hXS : ∀ a ∈ (S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0), a ∈ S :=
    fun a ha => (mem_filter.1 (mem_filter.1 ha).1).1
  have hXcap : ∀ a ∈ (S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0),
      ∀ b ∈ (S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0),
        a + b ∉ (S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0) :=
    fun a ha b hb h => hcap a (hXS a ha) b (hXS b hb) (hXS _ h)
  have hTd : ∀ a ∈ S.filter (fun a => a + d ∈ S), a + d ∈ S.filter (fun a => a + d ∈ S) := by
    intro a ha
    have h := mem_filter.1 ha
    refine mem_filter.2 ⟨h.2, ?_⟩
    rw [add_add_cancel_two]
    exact h.1
  have hTpos : (0 : ℤ) < (S.filter fun a => a + d ∈ S).card := by exact_mod_cast card_pos.2 hT
  have h4 : ∀ φ₁ φ₂ φ₃ φ₄ : Module.Dual (ZMod 2) V,
      ∃ x ∈ (S.filter fun a => a + d ∈ S).filter (fun a => ψ a = 0),
        φ₁ x = 0 ∧ φ₂ x = 0 ∧ φ₃ x = 0 ∧ φ₄ x = 0 := by
    intro φ₁ φ₂ φ₃ φ₄
    let f : Fin 5 → Module.Dual (ZMod 2) V := ![φ₁, φ₂, φ₃, φ₄, ψ]
    obtain ⟨L, hL0, hLadd, hfL, hLcard⟩ : ∃ L : Finset (Module.Dual (ZMod 2) V), 0 ∈ L ∧
        (∀ ξ ∈ L, ∀ η ∈ L, ξ + η ∈ L) ∧ (∀ i, f i ∈ L) ∧ L.card ≤ 32 := by
      refine ⟨univ.image fun c : Fin 5 → ZMod 2 => ∑ i, c i • f i, ?_, ?_, ?_, ?_⟩
      · exact mem_image.2 ⟨0, mem_univ _, by simp⟩
      · intro ξ hξ η hη
        obtain ⟨c, -, rfl⟩ := mem_image.1 hξ
        obtain ⟨c', -, rfl⟩ := mem_image.1 hη
        exact mem_image.2 ⟨c + c', mem_univ _, by simp [add_smul, sum_add_distrib]⟩
      · intro i
        refine mem_image.2 ⟨Pi.single i 1, mem_univ _, ?_⟩
        rw [sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
          (fun h => absurd (mem_univ i) h), Pi.single_eq_same, one_smul]
      · refine card_image_le.trans ?_
        simp [ZMod.card]
    have hψL : ψ ∈ L := hfL 4
    have hψ0 : ψ ≠ 0 := fun h => by
      rw [h, LinearMap.zero_apply] at hψ
      exact zero_ne_one hψ
    have hL2 : 1 < L.card := one_lt_card.2 ⟨0, hL0, ψ, hψL, hψ0.symm⟩
    have hflatL : ∀ ξ ∈ L, ξ ≠ 0 → ξ d = 0 →
        -2 * ((S.filter fun a => a + d ∈ S).card : ℤ) <
          ((L.card : ℤ) - 2) * ∑ a ∈ S.filter (fun a => a + d ∈ S), bitSign (ξ a) := by
      intro ξ _ hξ0 hξd
      have h := hflat ξ hξ0 hξd
      have hc : (L.card : ℤ) ≤ 32 := by exact_mod_cast hLcard
      have hc2 : (2 : ℤ) ≤ L.card := by exact_mod_cast hL2
      rcases le_or_gt 0 (∑ a ∈ S.filter (fun a => a + d ∈ S), bitSign (ξ a)) with ht | ht
      · have := mul_nonneg (by linarith : (0 : ℤ) ≤ (L.card : ℤ) - 2) ht
        linarith
      · have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℤ) ≤ 32 - (L.card : ℤ)) ht.le
        linarith
    obtain ⟨y, hy, hyL⟩ := exists_mem_annihilator_of_flat hTd hT hL0 hLadd hψL hψ hflatL
    exact ⟨y, mem_filter.2 ⟨hy, hyL ψ hψL⟩, hyL _ (hfL 0), hyL _ (hfL 1), hyL _ (hfL 2),
      hyL _ (hfL 3)⟩
  have h87 := eighty_seven_le_card_of_cap_of_four hXcap h4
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

/-- One outer direction with flatness at `1/15` bounds every `M` of the outer sumsets: `256 ≤ M`. -/
theorem two_hundred_fifty_six_le_of_flat [Finite V] [DecidableEq V] {S : Finset V} {M : ℕ}
    (hcap : ∀ a ∈ S, ∀ a' ∈ S, a + a' ∉ S) {d : V} (hd0 : d ≠ 0) (hdS : d ∉ S)
    (hT : (S.filter fun a => a + d ∈ S).Nonempty)
    (hflat : ∀ ξ : Module.Dual (ZMod 2) V, ξ ≠ 0 → ξ d = 0 →
      -((S.filter fun a => a + d ∈ S).card : ℤ) <
        15 * ∑ a ∈ S.filter (fun a => a + d ∈ S), bitSign (ξ a))
    (hM : ∀ e : V, e ≠ 0 → e ∉ S →
      ((S.filter fun a => a + e ∈ S) + (S.filter fun a => a + e ∈ S)).card ≤ M) :
    256 ≤ M := by
  have h174 := one_hundred_seventy_four_le_card_filter_of_flat hcap hd0 hT hflat
  have h8 : (2 : ℕ) ^ 8 = 256 := by norm_num
  have h := two_pow_le_card_add_of_lt 8 hT hT (by rw [h8]; omega)
  rw [h8] at h
  exact h.trans (hM d hd0 hdS)

end IndexThirtyTwo

section OuterBandTwenty

/-- The outer band is empty on the floors at `n = 20`: `N = 2 ^ 20`, `68 N ≤ s² + 67 s + 68` and
`256 ≤ M`. -/
theorem not_band_twenty {N s M : ℕ} (i : ℕ) (hN : N = 2 ^ 20) (hsN : s ≤ N)
    (h68 : 68 * N ≤ s * s + 67 * s + 68) (hM : 256 ≤ M) :
    ¬ (s * s + 2 ^ (i + 3) * s + 2 ^ (i + 3) * (2 ^ (i + 3) - 1) * ((2 ^ i - 1) * (M + 1)) <
      (2 ^ (i + 3) - 1) * N) := by
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  rw [h20] at hN
  exact not_band_of_floor i (by omega) hsN h68 (by omega)

end OuterBandTwenty

end HadwigerAndPlane
