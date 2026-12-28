import HadwigerAndPlane.CapZeroFibre
import HadwigerAndPlane.CapCliquePartners

set_option autoImplicit false

/-!
# Zero fibrations and triples off a submodule

For a ZMod 2-module `V` and `S : Finset V`, `capGraph S` joins distinct `x, y` with `x + y ∉ S`.
A cap `S` is fibred over a submodule `N` with a free zero fibre when no `a, b, c ∈ S` outside
`N` have `a + b + c ∈ N`: the image of `S \ N` in `V ⧸ N` is then a cap and every point of
`S` maps to `0` or into it.

* `card_le_eight_mul_cm_of_zero_fibration`: such a fibration over `N` with
  `|V| = 2 ^ j * |N|` and `CapBound j` gives `|V| ≤ 8 cm`.
* `exists_add_add_add_mem_of_capBound`, `exists_add_add_add_mem_of_le_seventeen`,
  `exists_add_add_add_mem_of_least`: a cap with `8 cm < |V|` has `a, b, c ∈ S` outside `N`
  with `a + b + c ∈ N` for every `N` of index `2 ^ j`, `3 ≤ j ≤ 17`, and for every `N ≠ 0`
  of index at least `8` when `CapBound m` holds for `3 ≤ m < n`.
* `exists_add_add_add_mem_of_disjoint`, `exists_add_add_add_mem_of_index_le_eight`: the triple
  is forced on `N` disjoint from `S` when every nonzero vector lies in `3 S`, and on `N` of
  index `4` or `8` for a cap with `8 cm + 4 < |V|`.
* `capBound_of_zero_fibre_free`: `CapBound n` for every `n ≥ 3` follows from `2 ^ n ≤ 8 cm`
  on complete caps with every nonzero vector in `3 S`, `64 |S| < 5 * 2 ^ n`, `n ≥ 18`, and the
  triple on every submodule `N ≠ 0` of index at least `8`.
-/

namespace HadwigerAndPlane

open Finset

section ZeroFibration

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Zero-fibration law: if no `a, b, c ∈ S` outside a submodule `N` have `a + b + c ∈ N`,
`|V| = 2 ^ j * |N|` and `CapBound j` holds, then `|V| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_zero_fibration [Fintype V] {j : ℕ} (hj : CapBound j)
    {S : Finset V} (N : Submodule (ZMod 2) V) (hN : Fintype.card V = 2 ^ j * Nat.card N)
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ∉ N → b ∉ N → c ∉ N → a + b + c ∉ N) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  have : Finite (V ⧸ N) := Finite.of_surjective _ (Submodule.mkQ_surjective N)
  let _ : Fintype (V ⧸ N) := Fintype.ofFinite _
  set π : V →+ V ⧸ N := N.mkQ.toAddMonoidHom with hπ
  have hker : ∀ x : V, π x = 0 ↔ x ∈ N := fun x => by
    rw [hπ, LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hsurj : Function.Surjective π := Submodule.mkQ_surjective N
  have hc := Submodule.card_eq_card_quotient_mul_card N
  rw [Nat.card_eq_fintype_card (α := V), Nat.card_eq_fintype_card (α := V ⧸ N)] at hc
  have hpos : 0 < Nat.card N := Nat.card_pos
  have hW : Fintype.card (V ⧸ N) = 2 ^ j :=
    Nat.eq_of_mul_eq_mul_left hpos (by rw [← hc, hN]; ring)
  set T := S.filter fun s => s ∉ N with hT
  have h3' : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, π (a + b + c) ≠ 0 := by
    intro a ha b hb c hc' h
    rw [mem_filter] at ha hb hc'
    exact h3 a ha.1 b hb.1 c hc'.1 ha.2 hb.2 hc'.2 ((hker _).1 h)
  have hcap1 := image_cap_of_add_add_ne π h3'
  have hS1 : ∀ s ∈ S, π s = 0 ∨ π s ∈ T.image π := by
    intro s hs
    by_cases hsN : s ∈ N
    · exact Or.inl ((hker s).2 hsN)
    · exact Or.inr (mem_image_of_mem π (mem_filter.2 ⟨hs, hsN⟩))
  exact card_le_eight_mul_cm_of_zero_fibre_of_capBound hj hW π hsurj hcap1 hS1

/-- Under `CapBound j`, a cap with `8 cm < |V|` has `a, b, c ∈ S` outside a submodule `N` of
index `2 ^ j` with `a + b + c ∈ N`. -/
theorem exists_add_add_add_mem_of_capBound [Fintype V] {j : ℕ} (hj : CapBound j)
    {S : Finset V} (N : Submodule (ZMod 2) V) (hN : Fintype.card V = 2 ^ j * Nat.card N)
    (hlt : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ∉ N ∧ b ∉ N ∧ c ∉ N ∧ a + b + c ∈ N := by
  by_contra h
  refine absurd (card_le_eight_mul_cm_of_zero_fibration hj N hN ?_) (not_le.2 hlt)
  intro a ha b hb c hc haN hbN hcN habc
  exact h ⟨a, ha, b, hb, c, hc, haN, hbN, hcN, habc⟩

/-- `CapBound j` for `3 ≤ j ≤ 17`. -/
theorem capBound_of_le_seventeen {j : ℕ} (hj3 : 3 ≤ j) (hj : j ≤ 17) : CapBound j := by
  intro W _ _ _ hW S hcap
  exact two_pow_le_eight_mul_cm_of_le_seventeen hW hj3 hj hcap

/-- A cap with `8 cm < |V|` has `a, b, c ∈ S` outside `N` with `a + b + c ∈ N` for every
submodule `N` of index `2 ^ j`, `3 ≤ j ≤ 17`, in every dimension. -/
theorem exists_add_add_add_mem_of_le_seventeen [Fintype V] {j : ℕ} (hj3 : 3 ≤ j) (hj : j ≤ 17)
    {S : Finset V} (N : Submodule (ZMod 2) V) (hN : Fintype.card V = 2 ^ j * Nat.card N)
    (hlt : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ∉ N ∧ b ∉ N ∧ c ∉ N ∧ a + b + c ∈ N :=
  exists_add_add_add_mem_of_capBound (capBound_of_le_seventeen hj3 hj) N hN hlt

/-- In the least dimension: if `CapBound m` holds for `3 ≤ m < n`, a cap with `8 cm < 2 ^ n`
in a space of `2 ^ n` elements has `a, b, c ∈ S` outside `N` with `a + b + c ∈ N` for every
submodule `N ≠ 0` with `8 |N| ≤ 2 ^ n`. -/
theorem exists_add_add_add_mem_of_least [Fintype V] {n : ℕ} (hV : Fintype.card V = 2 ^ n)
    (hleast : ∀ m, 3 ≤ m → m < n → CapBound m) {S : Finset V}
    (N : Submodule (ZMod 2) V) (hN0 : N ≠ ⊥) (hN8 : 8 * Nat.card N ≤ 2 ^ n)
    (hlt : 8 * connectedMatchingNumber (capGraph S) < 2 ^ n) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ∉ N ∧ b ∉ N ∧ c ∉ N ∧ a + b + c ∈ N := by
  have hc := Submodule.card_eq_card_quotient_mul_card N
  rw [Nat.card_eq_fintype_card (α := V), hV] at hc
  obtain ⟨k, hkn, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hc.symm)
  obtain ⟨x, hxN, hx0⟩ := (Submodule.ne_bot_iff N).1 hN0
  have h1 : 1 < Nat.card N := Finite.one_lt_card_iff_nontrivial.2
    (nontrivial_of_ne (⟨x, hxN⟩ : N) 0 fun h => hx0 (by simpa using congrArg Subtype.val h))
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [hk, h0, pow_zero] at h1
      omega
    · exact h0
  have hk3 : k + 3 ≤ n := by
    by_contra h
    have h2 : 2 ^ n ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
    have h5 : 0 < 2 ^ k := Nat.two_pow_pos k
    rw [hk] at hN8
    omega
  refine exists_add_add_add_mem_of_capBound (hleast (n - k) (by omega) (by omega)) N ?_
    (by rw [hV]; exact hlt)
  rw [hV, hk, ← pow_add, Nat.sub_add_cancel hkn]

/-- The triple is forced on a submodule `N ≠ 0` disjoint from `S` when every nonzero vector is
a sum of three points of `S`. -/
theorem exists_add_add_add_mem_of_disjoint {S : Finset V} (N : Submodule (ZMod 2) V)
    (h3 : ∀ f : V, f ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b + c = f)
    (hdisj : ∀ s ∈ S, s ∉ N) (hN0 : N ≠ ⊥) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ∉ N ∧ b ∉ N ∧ c ∉ N ∧ a + b + c ∈ N := by
  obtain ⟨f, hfN, hf0⟩ := (Submodule.ne_bot_iff N).1 hN0
  obtain ⟨a, ha, b, hb, c, hc, habc⟩ := h3 f hf0
  exact ⟨a, ha, b, hb, c, hc, hdisj a ha, hdisj b hb, hdisj c hc, habc ▸ hfN⟩

/-- The triple is forced on every submodule `N` of index `4` or `8` for a cap with
`8 cm + 4 < 2 ^ n`: the cap meets every coset of `N`. -/
theorem exists_add_add_add_mem_of_index_le_eight [Fintype V] {S : Finset V} {n : ℕ}
    (hn : 3 ≤ n) (hV : Fintype.card V = 2 ^ n) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (N : Submodule (ZMod 2) V) (hN8 : 2 ^ n ≤ 8 * Nat.card N) (hN4 : 4 * Nat.card N ≤ 2 ^ n)
    (hlt : 8 * connectedMatchingNumber (capGraph S) + 4 < 2 ^ n) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ∉ N ∧ b ∉ N ∧ c ∉ N ∧ a + b + c ∈ N := by
  classical
  set U := (univ : Finset V).filter fun x => x ∈ N with hU
  have hUc : U.card = Nat.card N := by
    rw [hU, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hU0 : (0 : V) ∈ U := mem_filter.2 ⟨mem_univ _, N.zero_mem⟩
  have hUadd : ∀ y ∈ U, ∀ z ∈ U, y + z ∈ U := fun y hy z hz =>
    mem_filter.2 ⟨mem_univ _, N.add_mem (mem_filter.1 hy).2 (mem_filter.1 hz).2⟩
  have hU8 : 2 ^ n ≤ 8 * U.card := by rw [hUc]; exact hN8
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  obtain ⟨x, hx⟩ : ∃ x : V, x ∉ N := by
    by_contra h
    have hall : U = univ := eq_univ_of_forall fun x =>
      mem_filter.2 ⟨mem_univ _, by_contra fun hx => h ⟨x, hx⟩⟩
    rw [hall, card_univ, hV] at hUc
    omega
  obtain ⟨y, hy, hxy⟩ : ∃ y : V, y ∉ N ∧ x + y ∉ N := by
    by_contra h
    have hall : ∀ y : V, y ∈ U ∪ U.image (fun u => u + x) := by
      intro y
      by_cases hyN : y ∈ N
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hyN⟩)
      · have hxyN : x + y ∈ N := by_contra fun h' => h ⟨y, hyN, h'⟩
        refine mem_union_right _ (mem_image.2 ⟨x + y, mem_filter.2 ⟨mem_univ _, hxyN⟩, ?_⟩)
        rw [add_assoc]
        exact add_add_self_comm x y
    have hle : Fintype.card V ≤ 2 * U.card :=
      calc Fintype.card V = (univ : Finset V).card := card_univ.symm
        _ ≤ (U ∪ U.image (fun u => u + x)).card := card_le_card fun y _ => hall y
        _ ≤ U.card + (U.image (fun u => u + x)).card := card_union_le _ _
        _ ≤ U.card + U.card := Nat.add_le_add_left card_image_le _
        _ = 2 * U.card := by ring
    rw [hV, hUc] at hle
    omega
  have hcos : ∀ z : V, z ∉ N → ∃ s ∈ S, s ∉ N ∧ s + z ∈ N := by
    intro z hz
    obtain ⟨s, hs, hsz⟩ := exists_mem_coset_of_witness hn hV hcap hU0 hUadd hU8 hlt z
    have hszN : s + z ∈ N := (mem_filter.1 hsz).2
    refine ⟨s, hs, fun hsN => hz ?_, hszN⟩
    have := N.sub_mem hszN hsN
    rwa [add_sub_cancel_left] at this
  obtain ⟨a, ha, haN, hax⟩ := hcos x hx
  obtain ⟨b, hb, hbN, hby⟩ := hcos y hy
  obtain ⟨c, hc, hcN, hcxy⟩ := hcos (x + y) hxy
  refine ⟨a, ha, b, hb, c, hc, haN, hbN, hcN, ?_⟩
  have e : (a + x) + (b + y) + (c + (x + y)) = a + b + c + ((x + x) + (y + y)) := by abel
  rw [add_self_zmod_two, add_self_zmod_two, add_zero, add_zero] at e
  rw [← e]
  exact N.add_mem (N.add_mem hax hby) hcxy

/-- Reduction to caps with no zero fibration: if for every `n ≥ 18` every complete cap with
every nonzero vector in `3 S`, `64 |S| < 5 * 2 ^ n` and `a, b, c ∈ S` outside `N` with
`a + b + c ∈ N` for every submodule `N ≠ 0` with `8 |N| ≤ 2 ^ n`, in a space of `2 ^ n`
elements, has `2 ^ n ≤ 8 cm`, then `CapBound n` holds for every `n ≥ 3`. -/
theorem capBound_of_zero_fibre_free
    (hzf : ∀ n, 18 ≤ n → ∀ (W : Type) [AddCommGroup W] [Module (ZMod 2) W] [Fintype W],
      Fintype.card W = 2 ^ n → ∀ S : Finset W, (∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) →
      (∀ x : W, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x) →
      (∀ f : W, f ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b + c = f) →
      64 * S.card < 5 * 2 ^ n →
      (∀ N : Submodule (ZMod 2) W, N ≠ ⊥ → 8 * Nat.card N ≤ 2 ^ n →
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ∉ N ∧ b ∉ N ∧ c ∉ N ∧ a + b + c ∈ N) →
      2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S)) :
    ∀ n, 3 ≤ n → CapBound n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn3 W _ _ _ hW S hcap
  by_cases hn : n ≤ 17
  · exact two_pow_le_eight_mul_cm_of_le_seventeen hW hn3 hn hcap
  obtain ⟨S', hSS', hcap', hcomp⟩ := exists_complete_cap hcap
  refine le_trans ?_ (Nat.mul_le_mul_left 8 (cm_capGraph_le_of_subset hSS'))
  by_cases h5 : 5 * 2 ^ n ≤ 64 * S'.card
  · exact two_pow_le_eight_mul_cm_of_five_mul_le hW (by omega) hcap' h5
  by_cases h3 : ∀ f : W, f ≠ 0 → ∃ a ∈ S', ∃ b ∈ S', ∃ c ∈ S', a + b + c = f
  · by_cases hle : 2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S')
    · exact hle
    refine hzf n (by omega) W hW S' hcap' hcomp h3 (by omega) ?_
    intro N hN0 hN8
    exact exists_add_add_add_mem_of_least hW (fun m hm3 hmn => ih m hmn hm3) N hN0 hN8
      (by omega)
  · obtain ⟨f, hf⟩ := not_forall.1 h3
    obtain ⟨hf0, hf3⟩ := Classical.not_imp.1 hf
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine two_pow_le_eight_mul_cm_of_add_add_ne (ih m (by omega) (by omega)) hW hcap' hf0 ?_
    intro a ha b hb c hc habc
    exact hf3 ⟨a, ha, b, hb, c, hc, habc⟩

end ZeroFibration

end HadwigerAndPlane
