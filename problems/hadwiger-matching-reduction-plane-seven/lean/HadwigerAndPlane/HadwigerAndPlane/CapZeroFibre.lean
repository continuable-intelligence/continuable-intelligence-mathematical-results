import HadwigerAndPlane.CapQuadricDoubling
import HadwigerAndPlane.CapSeventeen
import HadwigerAndPlane.CapSumsetStarts

set_option autoImplicit false

/-!
# Lifts with a free zero fibre; unions of shifted graphs

For a ZMod 2-module `V` and `S : Finset V`, `capGraph S` joins distinct `x, y` with `x + y ∉ S`.

* `capGraph_adj_of_map_zero`, `card_ker_mul_cm_le_of_zero_fibre` (zero-fibre lift law): for a
  surjective additive `π : V → W` with `π s = 0 ∨ π s ∈ S₁` for every `s ∈ S`,
  `|ker π| * cm (capGraph S₁) ≤ cm (capGraph S)`. Two lifts `{σ a + k, σ b + k}` and
  `{σ a + k', σ b + k'}` of one edge `{a, b}` touch through `σ a + k` and `σ b + k'`, whose sum
  maps to `a + b ∉ S₁ ∪ {0}`; the points of `S` in the kernel are free.
* `card_le_eight_mul_cm_of_zero_fibre`, `card_le_eight_mul_cm_of_zero_fibre_of_capBound`: the
  bound `|W| ≤ 8 cm` transfers to `|V| ≤ 8 cm`.
* `two_pow_le_eight_mul_cm_of_isolated`: one quotient step at a point `f ∈ S` that is no sum
  `a + b + c` of points of `S` other than `f`: the image of `S \ {f}` in `V / ⟨f⟩` is a cap.
* Unions of shifted graphs `S = {(x, F x + c) | x ∈ X, c ∈ C}` in `W × U`:
  `forall_mem_of_shift_union` (if `0 ∉ X` and `S` is a complete cap, then `X` is sum-free and
  `C = U`, so `(0, e)` is a period, `not_aperiodic_of_shift_union`);
  `add_add_add_eq_zero_of_shift_union` (if `S` is a complete cap with every nonzero vector in
  `3S`, then `F x + F y + F (x + y) + F 0 = 0` whenever `x, y, x + y ∈ X`); for a map `F` with
  `F x + F y + F (x + y) + F 0 ≠ 0` at distinct nonzero `x, y` (almost perfect nonlinear maps)
  `X \ {0}` is a cap (`cap_erase_of_shift_union`), and the zero-fibre lift law along the first
  projection gives `|W × U| ≤ 8 cm` from the bound on `W`
  (`card_le_eight_mul_cm_of_shift_union_of_capBound`).
* `two_pow_le_eight_mul_cm_of_graph`: a cap inside the graph of a map `W → U` with
  `|W| = 2 ^ m`, `|U| = 2 ^ k`, `m + 3 ≤ 3 k` is sparse, so `2 ^ (m + k) ≤ 8 cm`.
-/

namespace HadwigerAndPlane

open Finset

section ZeroFibre

variable {V W : Type} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]

omit [Module (ZMod 2) V] in
/-- An edge of `capGraph S₁` between images lifts to an edge of `capGraph S` when `π` maps `S`
into `S₁ ∪ {0}`. -/
theorem capGraph_adj_of_map_zero (π : V →+ W) {S : Finset V} {S1 : Finset W}
    (hS : ∀ s ∈ S, π s = 0 ∨ π s ∈ S1) {u v : V} (h : (capGraph S1).Adj (π u) (π v)) :
    (capGraph S).Adj u v := by
  refine capGraph_adj.2 ⟨fun huv => (capGraph_adj.1 h).1 (huv ▸ rfl), fun huv => ?_⟩
  rcases hS _ huv with h0 | h1
  · rw [map_add] at h0
    exact (capGraph_adj.1 h).1 (eq_of_add_eq_zero_of_two h0)
  · rw [map_add] at h1
    exact (capGraph_adj.1 h).2 h1

omit [Module (ZMod 2) V] in
/-- Zero-fibre lift law: `|ker π| * cm (capGraph S₁) ≤ cm (capGraph S)` for a surjective additive
`π` with `π s = 0 ∨ π s ∈ S₁` for every `s ∈ S`. -/
theorem card_ker_mul_cm_le_of_zero_fibre [Fintype V] [Finite W] [DecidableEq W] (π : V →+ W)
    (hπ : Function.Surjective π) {S : Finset V} {S1 : Finset W}
    (hS : ∀ s ∈ S, π s = 0 ∨ π s ∈ S1) :
    ((univ : Finset V).filter fun x => π x = 0).card * connectedMatchingNumber (capGraph S1) ≤
      connectedMatchingNumber (capGraph S) := by
  classical
  set K := (univ : Finset V).filter fun x => π x = 0 with hK
  obtain ⟨M, hM, hc⟩ := exists_touchingMatching_card_eq (capGraph S1)
  have hpair : ∀ e ∈ M, ∃ a b : W, a ≠ b ∧ e = {a, b} := fun e he =>
    Finset.card_eq_two.1 (hM.1 e he).1
  choose! a b hab hab' using hpair
  set σ := Function.surjInv hπ with hσ
  have hσπ : ∀ w, π (σ w) = w := Function.surjInv_eq hπ
  have hK0 : ∀ k ∈ K, π k = 0 := fun k hk => (mem_filter.1 hk).2
  have hπl : ∀ w, ∀ k ∈ K, π (σ w + k) = w := fun w k hk => by
    rw [map_add, hσπ, hK0 k hk, add_zero]
  set F : Finset W × V → Finset V := fun p => {σ (a p.1) + p.2, σ (b p.1) + p.2} with hF
  have hmemF : ∀ e ∈ M, ∀ k : V, ∀ v ∈ e, σ v + k ∈ F (e, k) := by
    intro e he k v hv
    rw [hab' e he] at hv
    simp only [hF, mem_insert, mem_singleton] at hv ⊢
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hπF : ∀ e ∈ M, ∀ k ∈ K, ∀ z ∈ F (e, k), π z ∈ e := by
    intro e he k hk z hz
    rw [hab' e he]
    simp only [hF, mem_insert, mem_singleton] at hz ⊢
    rcases hz with rfl | rfl
    · exact Or.inl (hπl _ k hk)
    · exact Or.inr (hπl _ k hk)
  have hadjM : ∀ e ∈ M, (capGraph S1).Adj (a e) (b e) := by
    intro e he
    have hcl := (hM.1 e he).2
    rw [hab' e he, coe_pair] at hcl
    exact SimpleGraph.isClique_pair.1 hcl (hab e he)
  have key := card_le_connectedMatchingNumber_of_family (G := capGraph S) (M ×ˢ K) F
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp q hq hpq => ?_) (fun p hp q hq hpq => ?_)
  · rw [card_product, hc, mul_comm] at key
    exact key
  · obtain ⟨he, hk⟩ := mem_product.1 hp
    refine card_pair fun h => hab p.1 he ?_
    have := congrArg π h
    rwa [hπl _ _ hk, hπl _ _ hk] at this
  · obtain ⟨he, hk⟩ := mem_product.1 hp
    rw [hF, coe_pair]
    refine SimpleGraph.isClique_pair.2 fun _ => capGraph_adj_of_map_zero π hS ?_
    rw [hπl _ _ hk, hπl _ _ hk]
    exact hadjM p.1 he
  · obtain ⟨he, hk⟩ := mem_product.1 hp
    obtain ⟨hf, hk'⟩ := mem_product.1 hq
    refine disjoint_left.2 fun z hzp hzq => ?_
    by_cases hef : p.1 = q.1
    · have hkk : p.2 ≠ q.2 := fun h => hpq (Prod.ext hef h)
      simp only [hF, mem_insert, mem_singleton] at hzp hzq
      rw [← hef] at hzq
      rcases hzp with rfl | rfl <;> rcases hzq with h | h
      · exact hkk (add_left_cancel h)
      · have := congrArg π h
        rw [hπl _ _ hk, hπl _ _ hk'] at this
        exact hab p.1 he this
      · have := congrArg π h
        rw [hπl _ _ hk, hπl _ _ hk'] at this
        exact hab p.1 he this.symm
      · exact hkk (add_left_cancel h)
    · exact disjoint_left.1 (hM.2.1 p.1 he q.1 hf hef) (hπF p.1 he p.2 hk z hzp)
        (hπF q.1 hf q.2 hk' z hzq)
  · obtain ⟨he, hk⟩ := mem_product.1 hp
    obtain ⟨hf, hk'⟩ := mem_product.1 hq
    by_cases hef : p.1 = q.1
    · refine ⟨σ (a p.1) + p.2, mem_insert_self _ _, σ (b p.1) + q.2, ?_, ?_⟩
      · change σ (b p.1) + q.2 ∈ ({σ (a q.1) + q.2, σ (b q.1) + q.2} : Finset V)
        rw [← hef]
        exact mem_insert_of_mem (mem_singleton_self _)
      · refine capGraph_adj_of_map_zero π hS ?_
        rw [hπl _ _ hk, hπl _ _ hk']
        exact hadjM p.1 he
    · obtain ⟨v, hv, w, hw, hvw⟩ := hM.2.2 p.1 he q.1 hf hef
      refine ⟨σ v + p.2, hmemF p.1 he p.2 v hv, σ w + q.2, hmemF q.1 hf q.2 w hw, ?_⟩
      refine capGraph_adj_of_map_zero π hS ?_
      rwa [hπl _ _ hk, hπl _ _ hk']

omit [Module (ZMod 2) V] in
/-- Zero-fibre form of the bound: `|W| ≤ 8 cm (capGraph S₁)` gives `|V| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_zero_fibre [Fintype V] [Fintype W] (π : V →+ W)
    (hπ : Function.Surjective π) {S : Finset V} {S1 : Finset W}
    (hS : ∀ s ∈ S, π s = 0 ∨ π s ∈ S1)
    (h1 : Fintype.card W ≤ 8 * connectedMatchingNumber (capGraph S1)) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  have hc := card_eq_card_ker_mul π hπ
  have hl := card_ker_mul_cm_le_of_zero_fibre π hπ hS
  rw [hc]
  calc ((univ : Finset V).filter fun x => π x = 0).card * Fintype.card W
      ≤ ((univ : Finset V).filter fun x => π x = 0).card *
          (8 * connectedMatchingNumber (capGraph S1)) := Nat.mul_le_mul_left _ h1
    _ = 8 * (((univ : Finset V).filter fun x => π x = 0).card *
          connectedMatchingNumber (capGraph S1)) := by ring
    _ ≤ 8 * connectedMatchingNumber (capGraph S) := Nat.mul_le_mul_left _ hl

omit [Module (ZMod 2) V] in
/-- Under `CapBound m`, a set mapped into a cap of a space of `2 ^ m` elements and the zero
fibre has `|V| ≤ 8 cm`. -/
theorem card_le_eight_mul_cm_of_zero_fibre_of_capBound [Fintype V] [Fintype W] {m : ℕ}
    (hm : CapBound m) (hW : Fintype.card W = 2 ^ m) (π : V →+ W)
    (hπ : Function.Surjective π) {S : Finset V} {S1 : Finset W}
    (hcap1 : ∀ x ∈ S1, ∀ y ∈ S1, x + y ∉ S1) (hS : ∀ s ∈ S, π s = 0 ∨ π s ∈ S1) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) :=
  card_le_eight_mul_cm_of_zero_fibre π hπ hS (by rw [hW]; exact hm W hW S1 hcap1)

/-- One quotient step at an isolated point: under `CapBound n`, a cap in a space of
`2 ^ (n + 1)` elements with a point `f ∈ S` that is no sum `a + b + c` of points of `S`
other than `f` has `2 ^ (n + 1) ≤ 8 cm`. -/
theorem two_pow_le_eight_mul_cm_of_isolated [Fintype V] {n : ℕ} (hn : CapBound n)
    (hV : Fintype.card V = 2 ^ (n + 1)) {S : Finset V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    {f : V} (hfS : f ∈ S)
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ f → b ≠ f → c ≠ f → a + b + c ≠ f) :
    2 ^ (n + 1) ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  have hf : f ≠ 0 := by
    rintro rfl
    exact hcap 0 hfS 0 hfS (by rw [add_zero]; exact hfS)
  set p := Submodule.span (ZMod 2) ({f} : Set V) with hp
  have hpf : ∀ x : V, x ∈ p ↔ x = 0 ∨ x = f := fun x => by
    rw [hp]
    exact mem_span_singleton_two x
  have : Finite (V ⧸ p) := Finite.of_surjective _ (Submodule.mkQ_surjective p)
  let _ : Fintype (V ⧸ p) := Fintype.ofFinite _
  set π : V →+ V ⧸ p := p.mkQ.toAddMonoidHom with hπ
  have hker : ∀ x : V, π x = 0 ↔ x = 0 ∨ x = f := fun x => by
    rw [hπ, LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hpf x
  have hW : Fintype.card (V ⧸ p) = 2 ^ n := card_quotient_of_mem_iff hf hpf hV
  have h3' : ∀ a ∈ S.erase f, ∀ b ∈ S.erase f, ∀ c ∈ S.erase f, π (a + b + c) ≠ 0 := by
    intro a ha b hb c hc h
    rw [mem_erase] at ha hb hc
    rcases (hker _).1 h with h | h
    · exact add_add_ne_zero_of_cap hcap a ha.2 b hb.2 c hc.2 h
    · exact h3 a ha.2 b hb.2 c hc.2 ha.1 hb.1 hc.1 h
  have hcap1 := image_cap_of_add_add_ne π h3'
  have hsurj : Function.Surjective π := Submodule.mkQ_surjective p
  have hS1 : ∀ s ∈ S, π s = 0 ∨ π s ∈ (S.erase f).image π := by
    intro s hs
    by_cases hsf : s = f
    · exact Or.inl ((hker s).2 (Or.inr hsf))
    · exact Or.inr (mem_image_of_mem π (mem_erase.2 ⟨hsf, hs⟩))
  have key := card_le_eight_mul_cm_of_zero_fibre π hsurj hS1
    (by rw [hW]; exact hn _ hW _ hcap1)
  rwa [hV] at key

end ZeroFibre

section ShiftUnion

variable {W U : Type} [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup U] [Module (ZMod 2) U]

/-- A union of shifted graphs `S = {(x, F x + c) | x ∈ X, c ∈ C}` with `0 ∉ X` that is a complete
cap has `X` sum-free and `C` everything. -/
theorem forall_mem_of_shift_union {S : Finset (W × U)} {X : Finset W} {C : Finset U}
    {F : W → U} (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ X ∧ p.2 + F p.1 ∈ C) (h0 : (0 : W) ∉ X)
    (hX : X.Nonempty) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hcomp : ∀ x : W × U, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x) :
    (∀ x ∈ X, ∀ y ∈ X, x + y ∉ X) ∧ ∀ v : U, v ∈ C := by
  have hsum : ∀ v : U, v ≠ 0 → ∃ c ∈ C, ∃ c' ∈ C, c + c' = v := by
    intro v hv
    have hne : ((0 : W), v) ≠ 0 := fun h => hv (congrArg Prod.snd h)
    rcases hcomp _ hne with h | ⟨a, ha, b, hb, hab⟩
    · exact absurd ((hS _).1 h).1 h0
    · have h1 : a.1 = b.1 := eq_of_add_eq_zero_of_two (congrArg Prod.fst hab)
      have h2 : a.2 + b.2 = v := congrArg Prod.snd hab
      refine ⟨a.2 + F a.1, ((hS a).1 ha).2, b.2 + F b.1, ((hS b).1 hb).2, ?_⟩
      rw [← h1, ← h2]
      calc a.2 + F a.1 + (b.2 + F a.1) = a.2 + b.2 + (F a.1 + F a.1) := by abel
        _ = a.2 + b.2 := by rw [add_self_zmod_two, add_zero]
  obtain ⟨x0, hx0⟩ := hX
  have hx00 : x0 ≠ 0 := fun h => h0 (h ▸ hx0)
  obtain ⟨c0, hc0⟩ : C.Nonempty := by
    have hne : (x0, (0 : U)) ≠ 0 := fun h => hx00 (congrArg Prod.fst h)
    rcases hcomp _ hne with h | ⟨a, ha, -, -, -⟩
    · exact ⟨_, ((hS _).1 h).2⟩
    · exact ⟨_, ((hS a).1 ha).2⟩
  have hfree : ∀ x ∈ X, ∀ y ∈ X, x + y ∉ X := by
    intro x hx y hy hxy
    obtain ⟨c, hc, c', hc', hcc⟩ : ∃ c ∈ C, ∃ c' ∈ C,
        c + c' = F x + F y + F (x + y) + c0 := by
      by_cases ht : F x + F y + F (x + y) + c0 = 0
      · exact ⟨c0, hc0, c0, hc0, by rw [ht, add_self_zmod_two]⟩
      · exact hsum _ ht
    have hP : (x, F x + c) ∈ S := (hS _).2 ⟨hx, by
      rw [add_comm (F x) c, add_assoc, add_self_zmod_two, add_zero]; exact hc⟩
    have hQ : (y, F y + c') ∈ S := (hS _).2 ⟨hy, by
      rw [add_comm (F y) c', add_assoc, add_self_zmod_two, add_zero]; exact hc'⟩
    refine hcap _ hP _ hQ ((hS _).2 ⟨hxy, ?_⟩)
    have e : F x + c + (F y + c') + F (x + y) = c0 := by
      calc F x + c + (F y + c') + F (x + y)
          = (c + c') + (F x + F y + F (x + y)) := by abel
        _ = c0 + ((F x + F y + F (x + y)) + (F x + F y + F (x + y))) := by rw [hcc]; abel
        _ = c0 := by rw [add_self_zmod_two, add_zero]
    simp only [Prod.fst_add, Prod.snd_add]
    rw [e]
    exact hc0
  refine ⟨hfree, fun v => ?_⟩
  have hne : (x0, v + F x0) ≠ 0 := fun h => hx00 (congrArg Prod.fst h)
  rcases hcomp _ hne with h | ⟨a, ha, b, hb, hab⟩
  · have := ((hS _).1 h).2
    rwa [add_assoc, add_self_zmod_two, add_zero] at this
  · exfalso
    have h1 : a.1 + b.1 = x0 := congrArg Prod.fst hab
    exact hfree a.1 ((hS a).1 ha).1 b.1 ((hS b).1 hb).1 (h1 ▸ hx0)

/-- Such a union with `0 ∉ X` and a nonzero `e ∈ U` has the nonzero period `(0, e)`. -/
theorem not_aperiodic_of_shift_union {S : Finset (W × U)} {X : Finset W} {C : Finset U}
    {F : W → U} (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ X ∧ p.2 + F p.1 ∈ C) (h0 : (0 : W) ∉ X)
    (hX : X.Nonempty) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hcomp : ∀ x : W × U, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x) {e : U} (he : e ≠ 0) :
    ¬ ∀ f : W × U, (∀ s ∈ S, s + f ∈ S) → f = 0 := by
  intro hap
  have hC := (forall_mem_of_shift_union hS h0 hX hcap hcomp).2
  have h := hap ((0 : W), e) fun s hs => (hS _).2 ⟨by
    rw [Prod.fst_add, add_zero]; exact ((hS s).1 hs).1, hC _⟩
  exact he (congrArg Prod.snd h)

/-- In a union of shifted graphs that is a complete cap with every nonzero vector in `3S`, the
map `F` is affine on every triple `x, y, x + y` of `X`. -/
theorem add_add_add_eq_zero_of_shift_union {S : Finset (W × U)} {X : Finset W} {C : Finset U}
    {F : W → U} (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ X ∧ p.2 + F p.1 ∈ C)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hcomp : ∀ x : W × U, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x)
    (hap : ∀ f : W × U, f ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b + c = f)
    {x y : W} (hx : x ∈ X) (hy : y ∈ X) (hxy : x + y ∈ X) :
    F x + F y + F (x + y) + F 0 = 0 := by
  by_contra hD
  set D := F x + F y + F (x + y) + F 0 with hDdef
  have hf0 : ((0 : W), D) ≠ 0 := fun h => hD (congrArg Prod.snd h)
  have hnper : ¬ ∀ s ∈ S, s + ((0 : W), D) ∈ S := by
    intro hper
    obtain ⟨a, ha, b, hb, c, hc, habc⟩ := hap _ hf0
    exact add_add_ne_of_add_mem hcap hper a ha b hb c hc habc
  push Not at hnper
  obtain ⟨s, hs, hsD⟩ := hnper
  obtain ⟨hsX, hsC⟩ := (hS s).1 hs
  set c := s.2 + F s.1 with hcdef
  have hcD : c + D ∉ C := by
    intro h
    refine hsD ((hS _).2 ⟨by rw [Prod.fst_add, add_zero]; exact hsX, ?_⟩)
    simp only [Prod.snd_add, Prod.fst_add, add_zero]
    rwa [add_right_comm, ← hcdef]
  obtain ⟨c1, hc1, c2, hc2, hc12⟩ : ∃ c1 ∈ C, ∃ c2 ∈ C, c1 + c2 = c + D + F 0 := by
    by_cases hw : c + D + F 0 = 0
    · exact ⟨c, hsC, c, hsC, by rw [hw, add_self_zmod_two]⟩
    · have hne : ((0 : W), c + D + F 0) ≠ 0 := fun h => hw (congrArg Prod.snd h)
      rcases hcomp _ hne with h | ⟨a, ha, b, hb, hab⟩
      · exfalso
        refine hcD ?_
        have := ((hS _).1 h).2
        rwa [add_assoc, add_self_zmod_two, add_zero] at this
      · have h1 : a.1 = b.1 := eq_of_add_eq_zero_of_two (congrArg Prod.fst hab)
        have h2 : a.2 + b.2 = c + D + F 0 := congrArg Prod.snd hab
        refine ⟨a.2 + F a.1, ((hS a).1 ha).2, b.2 + F b.1, ((hS b).1 hb).2, ?_⟩
        rw [← h1, ← h2]
        calc a.2 + F a.1 + (b.2 + F a.1) = a.2 + b.2 + (F a.1 + F a.1) := by abel
          _ = a.2 + b.2 := by rw [add_self_zmod_two, add_zero]
  have hP : (x, F x + c1) ∈ S := (hS _).2 ⟨hx, by
    rw [add_comm (F x) c1, add_assoc, add_self_zmod_two, add_zero]; exact hc1⟩
  have hQ : (y, F y + c2) ∈ S := (hS _).2 ⟨hy, by
    rw [add_comm (F y) c2, add_assoc, add_self_zmod_two, add_zero]; exact hc2⟩
  refine hcap _ hP _ hQ ((hS _).2 ⟨hxy, ?_⟩)
  have e : F x + c1 + (F y + c2) + F (x + y) = c := by
    calc F x + c1 + (F y + c2) + F (x + y)
        = (c1 + c2) + (F x + F y + F (x + y)) := by abel
      _ = c + (D + (F x + F y + F (x + y) + F 0)) := by rw [hc12]; abel
      _ = c := by rw [← hDdef, add_self_zmod_two, add_zero]
  simp only [Prod.fst_add, Prod.snd_add]
  rw [e]
  exact hsC

/-- For a map `F` with `F x + F y + F (x + y) + F 0 ≠ 0` at distinct nonzero `x, y`, the base
`X \ {0}` of a complete cap of shifted graphs with every nonzero vector in `3S` is a cap. -/
theorem cap_erase_of_shift_union [DecidableEq W] {S : Finset (W × U)} {X : Finset W}
    {C : Finset U} {F : W → U} (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ X ∧ p.2 + F p.1 ∈ C)
    (hF : ∀ x y : W, x ≠ 0 → y ≠ 0 → x ≠ y → F x + F y + F (x + y) + F 0 ≠ 0)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hcomp : ∀ x : W × U, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x)
    (hap : ∀ f : W × U, f ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b + c = f) :
    ∀ x ∈ X.erase 0, ∀ y ∈ X.erase 0, x + y ∉ X.erase 0 := by
  intro x hx y hy hxy
  rw [mem_erase] at hx hy hxy
  have hxy' : x ≠ y := by
    rintro rfl
    exact hxy.1 (add_self_zmod_two x)
  exact hF x y hx.1 hy.1 hxy'
    (add_add_add_eq_zero_of_shift_union hS hcap hcomp hap hx.2 hy.2 hxy.2)

/-- Under `CapBound m` for the base `W` with `2 ^ m` elements, a complete cap of shifted
graphs of such a map with every nonzero vector in `3S` has `|W × U| ≤ 8 cm`. -/
theorem card_le_eight_mul_cm_of_shift_union_of_capBound [Fintype W] [Fintype U]
    {m : ℕ} (hm : CapBound m) (hW : Fintype.card W = 2 ^ m)
    {S : Finset (W × U)} {X : Finset W} {C : Finset U} {F : W → U}
    (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ X ∧ p.2 + F p.1 ∈ C)
    (hF : ∀ x y : W, x ≠ 0 → y ≠ 0 → x ≠ y → F x + F y + F (x + y) + F 0 ≠ 0)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hcomp : ∀ x : W × U, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x)
    (hap : ∀ f : W × U, f ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b + c = f) :
    Fintype.card (W × U) ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  refine card_le_eight_mul_cm_of_zero_fibre_of_capBound hm hW (AddMonoidHom.fst W U)
    (fun w => ⟨(w, 0), rfl⟩) (cap_erase_of_shift_union hS hF hcap hcomp hap) ?_
  intro s hs
  by_cases h : s.1 = 0
  · exact Or.inl h
  · exact Or.inr (mem_erase.2 ⟨h, ((hS s).1 hs).1⟩)

/-- The same with a base of dimension at most `17`, where every cap satisfies the bound. -/
theorem card_le_eight_mul_cm_of_shift_union_of_le_seventeen [Fintype W] [Fintype U]
    {m : ℕ} (hW : Fintype.card W = 2 ^ m) (hm3 : 3 ≤ m) (hm : m ≤ 17)
    {S : Finset (W × U)} {X : Finset W} {C : Finset U} {F : W → U}
    (hS : ∀ p : W × U, p ∈ S ↔ p.1 ∈ X ∧ p.2 + F p.1 ∈ C)
    (hF : ∀ x y : W, x ≠ 0 → y ≠ 0 → x ≠ y → F x + F y + F (x + y) + F 0 ≠ 0)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hcomp : ∀ x : W × U, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x)
    (hap : ∀ f : W × U, f ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b + c = f) :
    Fintype.card (W × U) ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  refine card_le_eight_mul_cm_of_zero_fibre (AddMonoidHom.fst W U)
    (fun w => ⟨(w, 0), rfl⟩) (S1 := X.erase 0) ?_ ?_
  · intro s hs
    by_cases h : s.1 = 0
    · exact Or.inl h
    · exact Or.inr (mem_erase.2 ⟨h, ((hS s).1 hs).1⟩)
  · rw [hW]
    exact two_pow_le_eight_mul_cm_of_le_seventeen hW hm3 hm
      (cap_erase_of_shift_union hS hF hcap hcomp hap)

/-- A cap inside the graph of a map `W → U` with `|W| = 2 ^ m`, `|U| = 2 ^ k`, `m + 3 ≤ 3 k` is
sparse: `2 ^ (m + k) ≤ 8 cm`. -/
theorem two_pow_le_eight_mul_cm_of_graph [Fintype W] [Fintype U] {m k : ℕ}
    (hW : Fintype.card W = 2 ^ m) (hU : Fintype.card U = 2 ^ k) (hmk : m + 3 ≤ 3 * k)
    (hn3 : 3 ≤ m + k) {S : Finset (W × U)} (F : W → U) (hS : ∀ p ∈ S, p.2 = F p.1)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) :
    2 ^ (m + k) ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  have hV : Fintype.card (W × U) = 2 ^ (m + k) := by rw [Fintype.card_prod, hW, hU, pow_add]
  have hinj : Set.InjOn Prod.fst (S : Set (W × U)) := by
    intro p hp q hq h
    exact Prod.ext h (by rw [hS p hp, hS q hq, h])
  have hcard : S.card ≤ 2 ^ m := by
    rw [← card_image_of_injOn hinj, ← hW]
    exact card_le_univ _
  refine two_pow_le_eight_mul_cm_of_sparse hV hn3 hcap ?_
  calc 8 * S.card ^ 4 ≤ 8 * (2 ^ m) ^ 4 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hcard 4)
    _ = 2 ^ (4 * m + 3) := by ring
    _ ≤ 2 ^ (3 * (m + k)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = (2 ^ (m + k)) ^ 3 := by ring

end ShiftUnion

end HadwigerAndPlane
