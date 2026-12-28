import HadwigerAndPlane.CapChainStarts

set_option autoImplicit false

/-!
# Periods of complete caps and the quotient descent of the bound `|V| ≤ 8 cm`

For a cap `S` in a finite
ZMod 2-module `V` (no sum of two elements of `S` lies in `S`), `3S = S + S + S` and
`T_f = S ∩ (S + f)`.

* `image_cap_of_add_add_ne`: the image of `S` under an additive map is a cap when no element of
  `3S` lies in the kernel.
* `two_mul_card_image_add_card_filter`: for a map with kernel `{0, f}`,
  `2 |π S| + |T_f| = 2 |S|`; the density increment of one quotient step is `(|S| - |T_f|) / |V|`.
* `add_add_ne_iff_add_mem`: in a complete cap (`S ∪ (S + S)` contains every nonzero vector),
  `f ∉ 3S` iff `f` is a period, `S + f ⊆ S`.
* `exists_complete_cap`: every cap lies in a complete cap.
* `card_quotient_of_mem_iff`, `two_pow_le_eight_mul_cm_of_add_add_ne`: one quotient step in
  every dimension: the bound in dimension `n` gives it in dimension `n + 1` for every cap with a
  nonzero `f ∉ 3S`.
* `not_cap_of_complete_of_aperiodic`: a complete cap with no nonzero period has no lift: no
  additive map with a nonzero kernel element carries it into a cap.
* `capBound_of_aperiodic`: the bound `2 ^ n ≤ 8 cm` for all caps and all `n ≥ 3` follows from the
  bound for complete aperiodic caps with `n ≥ 16` and `64 |S| < 5 * 2 ^ n`.
* `exists_aperiodic_witness`: a cap with `8 cm + 4 < 2 ^ n` yields such a complete aperiodic cap
  in a dimension `16 ≤ m ≤ n` with density at least that of `S`.
* `card_le_eight_mul_cm_of_product`: a product with a factor satisfying the bound satisfies it.

No enumeration: the complete cap is a largest cap containing `S` (an extremal support), the
descent is an induction on the dimension, and every count is a sum over fibres.
-/

namespace HadwigerAndPlane

open Finset

section Period

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- In characteristic two, `x + y = 0` gives `x = y`. -/
theorem eq_of_add_eq_zero_of_two {x y : V} (h : x + y = 0) : x = y :=
  calc x = x + (y + y) := by rw [add_self_zmod_two, add_zero]
    _ = x + y + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

/-- A cap has no `a + b + c = 0` with `a, b, c ∈ S`. -/
theorem add_add_ne_zero_of_cap {S : Finset V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b + c ≠ 0 := fun a ha b hb c hc h =>
  hcap a ha b hb (by rw [eq_of_add_eq_zero_of_two h]; exact hc)

omit [Module (ZMod 2) V] in
/-- The image of `S` under an additive map `π` is a cap when no `a + b + c` with
`a, b, c ∈ S` lies in the kernel of `π`. -/
theorem image_cap_of_add_add_ne {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]
    (π : V →+ W) {S : Finset V} (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, π (a + b + c) ≠ 0) :
    ∀ x ∈ S.image π, ∀ y ∈ S.image π, x + y ∉ S.image π := by
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
  obtain ⟨c, hc, hcab⟩ := mem_image.1 hxy
  refine h3 a ha b hb c hc ?_
  rw [map_add, map_add, hcab, add_self_zmod_two]

/-- Density of one quotient step: for an additive map with kernel `{0, f}`, `f ≠ 0`,
`2 |π S| + |T_f| = 2 |S|` with `T_f = {s ∈ S | s + f ∈ S}`. -/
theorem two_mul_card_image_add_card_filter [DecidableEq V] {W : Type} [AddCommGroup W]
    [DecidableEq W] (π : V →+ W) {f : V} (hf : f ≠ 0)
    (hker : ∀ x : V, π x = 0 ↔ x = 0 ∨ x = f) (S : Finset V) :
    2 * (S.image π).card + (S.filter fun s => s + f ∈ S).card = 2 * S.card := by
  set T := S.filter fun s => s + f ∈ S with hT
  have hfib : ∀ s x : V, π x = π s ↔ x = s ∨ x = s + f := by
    intro s x
    rw [← sub_eq_zero, ← map_sub, hker, sub_eq_zero, sub_eq_iff_eq_add, add_comm f s]
  have key : ∀ w ∈ S.image π, 2 + (T.filter fun x => π x = w).card =
      2 * (S.filter fun x => π x = w).card := by
    intro w hw
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hw
    have hne : s ≠ s + f := ne_add_of_ne_zero hf s
    by_cases hsf : s + f ∈ S
    · have h1 : (S.filter fun x => π x = π s) = {s, s + f} := by
        ext x
        rw [mem_filter, hfib s x, mem_insert, mem_singleton]
        constructor
        · exact fun h => h.2
        · intro h
          refine ⟨?_, h⟩
          rcases h with h | h
          · rw [h]; exact hs
          · rw [h]; exact hsf
      have h2 : (T.filter fun x => π x = π s) = {s, s + f} := by
        ext x
        rw [mem_filter, hT, mem_filter, hfib s x, mem_insert, mem_singleton]
        constructor
        · exact fun h => h.2
        · intro h
          refine ⟨⟨?_, ?_⟩, h⟩
          · rcases h with h | h
            · rw [h]; exact hs
            · rw [h]; exact hsf
          · rcases h with h | h
            · rw [h]; exact hsf
            · rw [h, add_assoc, add_self_zmod_two, add_zero]; exact hs
      rw [h1, h2, card_pair hne]
    · have h1 : (S.filter fun x => π x = π s) = {s} := by
        ext x
        rw [mem_filter, hfib s x, mem_singleton]
        constructor
        · rintro ⟨hx, h | h⟩
          · exact h
          · rw [h] at hx; exact absurd hx hsf
        · intro h
          rw [h]
          exact ⟨hs, Or.inl rfl⟩
      have h2 : (T.filter fun x => π x = π s) = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        rw [mem_filter, hT, mem_filter, hfib s x] at hx
        obtain ⟨⟨hx, hxf⟩, h | h⟩ := hx
        · rw [h] at hxf; exact hsf hxf
        · rw [h] at hx; exact hsf hx
      rw [h1, h2, card_singleton, card_empty]
  have hS : S.card = ∑ w ∈ S.image π, (S.filter fun x => π x = w).card :=
    card_eq_sum_card_image π S
  have hTc : T.card = ∑ w ∈ S.image π, (T.filter fun x => π x = w).card :=
    card_eq_sum_card_fiberwise fun x hx => mem_image_of_mem π (mem_filter.1 hx).1
  have hsum := sum_congr rfl key
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hsum
  rw [hS, hTc]
  omega

/-- In a complete cap every `f ∉ 3S` is a period: `s + f ∈ S` for every `s ∈ S`. -/
theorem add_mem_of_complete_of_add_add_ne {S : Finset V}
    (hcomp : ∀ x : V, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x) {f : V}
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b + c ≠ f) : ∀ s ∈ S, s + f ∈ S := by
  intro s hs
  have hne : s + f ≠ 0 := by
    intro h
    apply h3 s hs s hs s hs
    rw [add_self_zmod_two, zero_add]
    exact eq_of_add_eq_zero_of_two h
  rcases hcomp (s + f) hne with h | ⟨a, ha, b, hb, hab⟩
  · exact h
  · exact (h3 s hs a ha b hb (by rw [add_assoc, hab, add_add_self_left])).elim

/-- A period `f` of a cap lies outside `3S`. -/
theorem add_add_ne_of_add_mem {S : Finset V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {f : V}
    (hf : ∀ s ∈ S, s + f ∈ S) : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b + c ≠ f := by
  intro a ha b hb c hc h
  refine hcap a ha b hb ?_
  have e : a + b = c + f := by rw [← h, add_comm (a + b) c, add_add_self_left]
  rw [e]
  exact hf c hc

/-- In a complete cap, `f ∉ 3S` iff `f` is a period. -/
theorem add_add_ne_iff_add_mem {S : Finset V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hcomp : ∀ x : V, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x) (f : V) :
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b + c ≠ f) ↔ ∀ s ∈ S, s + f ∈ S :=
  ⟨add_mem_of_complete_of_add_add_ne hcomp, add_add_ne_of_add_mem hcap⟩

/-- Every cap lies in a complete cap: a cap of largest size containing `S` has every nonzero
vector in `S ∪ (S + S)`. -/
theorem exists_complete_cap [Finite V] {S : Finset V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    ∃ S' : Finset V, S ⊆ S' ∧ (∀ x ∈ S', ∀ y ∈ S', x + y ∉ S') ∧
      ∀ x : V, x ≠ 0 → x ∈ S' ∨ ∃ a ∈ S', ∃ b ∈ S', a + b = x := by
  classical
  have := Fintype.ofFinite V
  set C := (univ : Finset (Finset V)).filter
    fun T => S ⊆ T ∧ ∀ x ∈ T, ∀ y ∈ T, x + y ∉ T with hC
  have hSC : S ∈ C := mem_filter.2 ⟨mem_univ _, subset_refl _, hcap⟩
  obtain ⟨S', hS'C, hmax⟩ := exists_max_image C card ⟨S, hSC⟩
  obtain ⟨-, hSS', hcap'⟩ := mem_filter.1 hS'C
  refine ⟨S', hSS', hcap', fun x hx0 => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨hxS, h2⟩ := hno
  have h0 : (0 : V) ∉ S' := fun h => hcap' 0 h 0 h (by rw [add_zero]; exact h)
  have hins : insert x S' ∈ C := by
    refine mem_filter.2 ⟨mem_univ _, hSS'.trans (subset_insert _ _), ?_⟩
    intro u hu v hv huv
    rcases mem_insert.1 hu with hux | hu' <;> rcases mem_insert.1 hv with hvx | hv'
    · rw [hux, hvx, add_self_zmod_two] at huv
      rcases mem_insert.1 huv with h | h
      · exact hx0 h.symm
      · exact h0 h
    · rw [hux] at huv
      rcases mem_insert.1 huv with h | h
      · exact h0 (add_left_cancel (h.trans (add_zero x).symm) ▸ hv')
      · exact h2 (x + v) h v hv' (by rw [add_assoc, add_self_zmod_two, add_zero])
    · rw [hvx] at huv
      rcases mem_insert.1 huv with h | h
      · exact h0 (add_right_cancel (h.trans (zero_add x).symm) ▸ hu')
      · exact h2 u hu' (u + x) h (add_add_self_left u x)
    · rcases mem_insert.1 huv with h | h
      · exact h2 u hu' v hv' h
      · exact hcap' u hu' v hv' h
  have hle := hmax _ hins
  rw [card_insert_of_notMem hxS] at hle
  omega

/-- Over ZMod 2 the line of `f` is `{0, f}`. -/
theorem mem_span_singleton_two {f : V} (x : V) :
    x ∈ Submodule.span (ZMod 2) ({f} : Set V) ↔ x = 0 ∨ x = f := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rcases zmod_two_cases a with h | h
    · left
      rw [h, zero_smul]
    · right
      rw [eq_of_add_eq_zero_of_two h, one_smul]
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

/-- A quotient by a submodule with exactly the elements `0, f`, `f ≠ 0`, has half as many
elements. -/
theorem card_quotient_of_mem_iff [Fintype V] {p : Submodule (ZMod 2) V} {f : V} (hf : f ≠ 0)
    (hp : ∀ x : V, x ∈ p ↔ x = 0 ∨ x = f) {n : ℕ} (hV : Fintype.card V = 2 ^ (n + 1))
    [Fintype (V ⧸ p)] : Fintype.card (V ⧸ p) = 2 ^ n := by
  classical
  have hc := card_eq_card_ker_mul p.mkQ.toAddMonoidHom (Submodule.mkQ_surjective p)
  have hk : ((univ : Finset V).filter fun x => p.mkQ.toAddMonoidHom x = 0) = {0, f} := by
    ext x
    rw [mem_filter, LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, hp, mem_insert, mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  rw [hk, card_pair (Ne.symm hf), hV, pow_succ] at hc
  omega

end Period

/-- The bound `2 ^ n ≤ 8 cm (capGraph S)` for every cap in every ZMod 2-module with `2 ^ n`
elements. -/
def CapBound (n : ℕ) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module (ZMod 2) W] [Fintype W], Fintype.card W = 2 ^ n →
    ∀ S : Finset W, (∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) →
      2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S)

section Descent

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- One quotient step in every dimension: under `CapBound n`, a cap in a space of `2 ^ (n + 1)`
elements with a nonzero `f ∉ 3S` has `2 ^ (n + 1) ≤ 8 cm`. -/
theorem two_pow_le_eight_mul_cm_of_add_add_ne [Fintype V] {n : ℕ} (hn : CapBound n)
    (hV : Fintype.card V = 2 ^ (n + 1)) {S : Finset V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    {f : V} (hf : f ≠ 0) (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b + c ≠ f) :
    2 ^ (n + 1) ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  set p := Submodule.span (ZMod 2) ({f} : Set V) with hp
  have hpf : ∀ x : V, x ∈ p ↔ x = 0 ∨ x = f := fun x => by rw [hp]; exact mem_span_singleton_two x
  have : Finite (V ⧸ p) := Finite.of_surjective _ (Submodule.mkQ_surjective p)
  let _ : Fintype (V ⧸ p) := Fintype.ofFinite _
  set π : V →+ V ⧸ p := p.mkQ.toAddMonoidHom with hπ
  have hker : ∀ x : V, π x = 0 ↔ x = 0 ∨ x = f := fun x => by
    rw [hπ, LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hpf x
  have hW : Fintype.card (V ⧸ p) = 2 ^ n := card_quotient_of_mem_iff hf hpf hV
  have h3' : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, π (a + b + c) ≠ 0 := by
    intro a ha b hb c hc h
    rcases (hker _).1 h with h | h
    · exact add_add_ne_zero_of_cap hcap a ha b hb c hc h
    · exact h3 a ha b hb c hc h
  have hcap1 := image_cap_of_add_add_ne π h3'
  have h0 : (0 : V ⧸ p) ∉ S.image π := fun h => hcap1 0 h 0 h (by rw [add_zero]; exact h)
  have hsurj : Function.Surjective π := Submodule.mkQ_surjective p
  have key := card_le_eight_mul_cm_of_lift π hsurj h0 (fun s hs => mem_image_of_mem π hs)
    (by rw [hW]; exact hn _ hW _ hcap1)
  rwa [hV] at key

/-- A complete cap with no nonzero period has no lift: no additive map with a nonzero kernel
element carries it into a cap. -/
theorem not_cap_of_complete_of_aperiodic {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    (π : V →+ W) {S : Finset V}
    (hcomp : ∀ x : V, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x)
    (hap : ∀ f : V, (∀ s ∈ S, s + f ∈ S) → f = 0) {k : V} (hk : k ≠ 0) (hπk : π k = 0)
    {S1 : Finset W} (hS : ∀ s ∈ S, π s ∈ S1) : ¬ ∀ x ∈ S1, ∀ y ∈ S1, x + y ∉ S1 := by
  intro hcap1
  refine hk (hap k (add_mem_of_complete_of_add_add_ne hcomp ?_))
  intro a ha b hb c hc h
  have h' : π a + π b + π c = 0 := by rw [← map_add, ← map_add, h, hπk]
  refine hcap1 (π a) (hS a ha) (π b) (hS b hb) ?_
  rw [eq_of_add_eq_zero_of_two h']
  exact hS c hc

omit [Module (ZMod 2) V] in
/-- A product with a factor satisfying the bound satisfies it: if `S2` is a cap with
`|V2| ≤ 8 cm (capGraph S2)`, then `|V1 × V2| ≤ 8 cm (capGraph (S1 ×ˢ S2))` for every `S1`. -/
theorem card_le_eight_mul_cm_of_product {V1 V2 : Type} [AddCommGroup V1] [Module (ZMod 2) V1]
    [AddCommGroup V2] [Module (ZMod 2) V2] [Fintype V1] [Fintype V2] (S1 : Finset V1)
    {S2 : Finset V2} (hcap2 : ∀ x ∈ S2, ∀ y ∈ S2, x + y ∉ S2)
    (h2 : Fintype.card V2 ≤ 8 * connectedMatchingNumber (capGraph S2)) :
    Fintype.card (V1 × V2) ≤ 8 * connectedMatchingNumber (capGraph (S1 ×ˢ S2)) := by
  have h0 : (0 : V2) ∉ S2 := fun h => hcap2 0 h 0 h (by rw [add_zero]; exact h)
  exact card_le_eight_mul_cm_of_lift (AddMonoidHom.snd V1 V2) (fun y => ⟨(0, y), rfl⟩) h0
    (fun s hs => (mem_product.1 hs).2) h2

omit [Module (ZMod 2) V] in
/-- A product of caps is a cap. -/
theorem product_cap {V1 V2 : Type} [AddCommGroup V1] [AddCommGroup V2] {S1 : Finset V1}
    {S2 : Finset V2} (hcap1 : ∀ x ∈ S1, ∀ y ∈ S1, x + y ∉ S1) :
    ∀ x ∈ S1 ×ˢ S2, ∀ y ∈ S1 ×ˢ S2, x + y ∉ S1 ×ˢ S2 := fun x hx y hy hxy =>
  hcap1 x.1 (mem_product.1 hx).1 y.1 (mem_product.1 hy).1 (mem_product.1 hxy).1

/-- Reduction to complete aperiodic caps: if for every `n ≥ 16` every complete cap with no
nonzero period and `64 |S| < 5 * 2 ^ n` in a space of `2 ^ n` elements has `2 ^ n ≤ 8 cm`, then
`CapBound n` holds for every `n ≥ 3`. -/
theorem capBound_of_aperiodic
    (hap : ∀ n, 16 ≤ n → ∀ (W : Type) [AddCommGroup W] [Module (ZMod 2) W] [Fintype W],
      Fintype.card W = 2 ^ n → ∀ S : Finset W, (∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) →
      (∀ x : W, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x) →
      (∀ f : W, (∀ s ∈ S, s + f ∈ S) → f = 0) → 64 * S.card < 5 * 2 ^ n →
      2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S)) :
    ∀ n, 3 ≤ n → CapBound n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn3 W _ _ _ hW S hcap
  by_cases hn : n ≤ 15
  · exact two_pow_le_eight_mul_cm_of_le_fifteen hW hn3 hn hcap
  obtain ⟨S', hSS', hcap', hcomp⟩ := exists_complete_cap hcap
  refine le_trans ?_ (Nat.mul_le_mul_left 8 (cm_capGraph_le_of_subset hSS'))
  by_cases h5 : 5 * 2 ^ n ≤ 64 * S'.card
  · exact two_pow_le_eight_mul_cm_of_five_mul_le hW (by omega) hcap' h5
  by_cases hper : ∀ f : W, (∀ s ∈ S', s + f ∈ S') → f = 0
  · exact hap n (by omega) W hW S' hcap' hcomp hper (by omega)
  obtain ⟨f, hf⟩ := not_forall.1 hper
  obtain ⟨hfS, hf0⟩ := Classical.not_imp.1 hf
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact two_pow_le_eight_mul_cm_of_add_add_ne (ih m (by omega) (by omega)) hW hcap' hf0
    (add_add_ne_of_add_mem hcap' hfS)

/-- A witness descends to a complete aperiodic witness: a cap with `8 cm + 4 < 2 ^ n` in a space
of `2 ^ n` elements gives, after `n - m` quotient steps, a complete cap `S1` with no nonzero
period in a space of `2 ^ m` elements, `16 ≤ m ≤ n`, with `64 |S1| < 5 * 2 ^ m`,
`8 cm (capGraph S1) + 4 < 2 ^ m` and density `2 ^ m |S| ≤ 2 ^ n |S1|`. -/
theorem exists_aperiodic_witness :
    ∀ n (X : Type) [AddCommGroup X] [Module (ZMod 2) X] [Fintype X], Fintype.card X = 2 ^ n →
    ∀ S : Finset X, (∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) →
    8 * connectedMatchingNumber (capGraph S) + 4 < 2 ^ n →
    ∃ m, 16 ≤ m ∧ m ≤ n ∧ ∃ (W : Type) (_ : AddCommGroup W) (_ : Module (ZMod 2) W)
      (_ : Fintype W), Fintype.card W = 2 ^ m ∧ ∃ S1 : Finset W,
      (∀ x ∈ S1, ∀ y ∈ S1, x + y ∉ S1) ∧
      (∀ x : W, x ≠ 0 → x ∈ S1 ∨ ∃ a ∈ S1, ∃ b ∈ S1, a + b = x) ∧
      (∀ f : W, (∀ s ∈ S1, s + f ∈ S1) → f = 0) ∧ 64 * S1.card < 5 * 2 ^ m ∧
      8 * connectedMatchingNumber (capGraph S1) + 4 < 2 ^ m ∧
      2 ^ m * S.card ≤ 2 ^ n * S1.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X _ _ _ hX S hcap hlt
  classical
  have hn : 16 ≤ n := by
    by_contra h
    exact not_eight_mul_cm_add_four_lt_of_le_fifteen hX (by omega) hcap hlt
  obtain ⟨S', hSS', hcap', hcomp⟩ := exists_complete_cap hcap
  have hcm := cm_capGraph_le_of_subset hSS'
  have hlt' : 8 * connectedMatchingNumber (capGraph S') + 4 < 2 ^ n := by omega
  have hcard := card_le_card hSS'
  by_cases hper : ∀ f : X, (∀ s ∈ S', s + f ∈ S') → f = 0
  · exact ⟨n, hn, le_rfl, X, inferInstance, inferInstance, inferInstance, hX, S', hcap', hcomp,
      hper, sixty_four_mul_card_lt_of_eight_mul_cm_add_four_lt hX (by omega) hcap' hlt', hlt',
      Nat.mul_le_mul_left _ hcard⟩
  obtain ⟨f, hf⟩ := not_forall.1 hper
  obtain ⟨hfS, hf0⟩ := Classical.not_imp.1 hf
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set p := Submodule.span (ZMod 2) ({f} : Set X) with hp
  have hpf : ∀ x : X, x ∈ p ↔ x = 0 ∨ x = f := fun x => by rw [hp]; exact mem_span_singleton_two x
  have : Finite (X ⧸ p) := Finite.of_surjective _ (Submodule.mkQ_surjective p)
  let _ : Fintype (X ⧸ p) := Fintype.ofFinite _
  set π : X →+ X ⧸ p := p.mkQ.toAddMonoidHom with hπ
  have hker : ∀ x : X, π x = 0 ↔ x = 0 ∨ x = f := fun x => by
    rw [hπ, LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hpf x
  have hW : Fintype.card (X ⧸ p) = 2 ^ k := card_quotient_of_mem_iff hf0 hpf hX
  have h3 := add_add_ne_of_add_mem hcap' hfS
  have h3' : ∀ a ∈ S', ∀ b ∈ S', ∀ c ∈ S', π (a + b + c) ≠ 0 := by
    intro a ha b hb c hc h
    rcases (hker _).1 h with h | h
    · exact add_add_ne_zero_of_cap hcap' a ha b hb c hc h
    · exact h3 a ha b hb c hc h
  have hcap1 := image_cap_of_add_add_ne π h3'
  have h0 : (0 : X ⧸ p) ∉ S'.image π := fun h => hcap1 0 h 0 h (by rw [add_zero]; exact h)
  have hsurj : Function.Surjective π := Submodule.mkQ_surjective p
  have hlift := card_ker_mul_cm_le π hsurj h0 (fun s hs => mem_image_of_mem π hs)
  have hk2 : ((univ : Finset X).filter fun x => π x = 0).card = 2 := by
    have e : ((univ : Finset X).filter fun x => π x = 0) = {0, f} := by
      ext x
      rw [mem_filter, hker, mem_insert, mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    rw [e]
    exact card_pair (Ne.symm hf0)
  rw [hk2] at hlift
  have hdens := two_mul_card_image_add_card_filter π hf0 hker S'
  rw [filter_true_of_mem hfS] at hdens
  have hd2 : S'.card = 2 * (S'.image π).card := by omega
  obtain ⟨j, hj⟩ : ∃ j, 2 ^ k = 8 * j := ⟨2 ^ (k - 3), by
    rw [show k = 3 + (k - 3) by omega, pow_add]
    norm_num⟩
  have hpow : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hlt1 : 8 * connectedMatchingNumber (capGraph (S'.image π)) + 4 < 2 ^ k := by
    rw [hpow] at hlt'
    omega
  obtain ⟨m, hm16, hmk, W, i1, i2, i3, hWm, S1, h1, h2, h4, h5, h6, hd⟩ :=
    ih k (by omega) (X ⧸ p) hW (S'.image π) hcap1 hlt1
  refine ⟨m, hm16, by omega, W, i1, i2, i3, hWm, S1, h1, h2, h4, h5, h6, ?_⟩
  calc 2 ^ m * S.card ≤ 2 ^ m * S'.card := Nat.mul_le_mul_left _ hcard
    _ = 2 * (2 ^ m * (S'.image π).card) := by rw [hd2]; ring
    _ ≤ 2 * (2 ^ k * S1.card) := Nat.mul_le_mul_left _ hd
    _ = 2 ^ (k + 1) * S1.card := by rw [hpow]; ring

end Descent

end HadwigerAndPlane
