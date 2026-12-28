import HadwigerAndPlane.CapLiftDirectionCount

set_option autoImplicit false

/-!
# The quotient by heavy directions: the extension law on a larger forbidden set

For a finite `ZMod 2`-module `W`, `S ⊆ R` and `0 ∉ R`, the graph `capGraph R` is a subgraph of
`capGraph S`, so every touching matching of `capGraph R` is one of `capGraph S` and
`N_k(capGraph R) ≤ N_k(capGraph S)`. An edge `{c, d}` of `capGraph R` has `c + d ∉ R`, so the
disjoint edges that do not touch it lie in `c + (R ∩ (R + c + d))`: only the directions outside
`R` count. With `R = S ∪ (Z \ {0})` for a subgroup `Z` of heavy directions this is the
extension law on the quotient by `Z`.

* `isTouchingMatching_mono`, `touching_count_le_of_le`: touching matchings are monotone in the
  graph.
* `card_untouched_capGraph_le_of_outer`: with `|R ∩ (R + δ)| ≤ τ` for every `δ ≠ 0`, `δ ∉ R`,
  an edge of `capGraph R` has at most `C(τ, 2)` disjoint edges that do not touch it.
* `descFactorial_le_touching_count_mul_of_superset`, `not_subset_count_of_superset`: the extension
  law on `capGraph R` bounds `N_k(capGraph S)` from below, and the count condition of
  `not_hadwigerFromSeven_of_cap_subset_count` fails on `S`.
* `card_filter_add_mem_erase_prod_le`, `not_subset_count_of_prod`: for `S = S₀ × Z` in `V × Z`
  and `R = ((S₀ ∪ {0}) × Z) \ {0}` the direction bound of `R` is the bound `τ₀` of `S₀ ∪ {0}`
  in `V` times `|Z|`.
* `cube_pair`, `card_filter_add_mem_cubic_le_two`: over a field of characteristic `2` the curve
  `{(x, x ^ 3)}` meets each of its translates off the curve in at most two points.
* `not_subset_count_cubic`: for `S = {(x, x ^ 3) : x ≠ 0} × Z` with `16k ≤ q ^ 2 |Z|` and
  `2|Z| ≤ 6(q ^ 2 - q)`, `q` the order of the field, the count condition fails.

No enumeration and no sample: one inclusion of graphs, one inclusion of edges into a translate,
one fibre count over the product, the factorization `(x + y)(x + z)(y + z)` of a cube identity,
and the induction of `CapTouchingExtension`.
-/

namespace HadwigerAndPlane

open Finset

section Mono

variable {V : Type} [Fintype V]

omit [Fintype V] in
/-- A touching matching of `G` is a touching matching of every `H ≥ G`. -/
theorem isTouchingMatching_mono {G H : SimpleGraph V} (hGH : G ≤ H) {M : Finset (Finset V)}
    (hM : IsTouchingMatching G M) : IsTouchingMatching H M := by
  refine ⟨fun e he => ⟨(hM.1 e he).1, SimpleGraph.IsClique.mono hGH (hM.1 e he).2⟩, hM.2.1, ?_⟩
  intro e he f hf hef
  obtain ⟨v, hv, w, hw, hvw⟩ := hM.2.2 e he f hf hef
  exact ⟨v, hv, w, hw, hGH hvw⟩

open scoped Classical in
/-- The number of touching matchings of size `k` is monotone in the graph. -/
theorem touching_count_le_of_le {G H : SimpleGraph V} (hGH : G ≤ H) (k : ℕ) :
    (((univ : Finset (Finset V)).powersetCard k).filter fun M => IsTouchingMatching G M).card ≤
      (((univ : Finset (Finset V)).powersetCard k).filter
        fun M => IsTouchingMatching H M).card := by
  refine card_le_card fun M hM => ?_
  obtain ⟨hMk, hTM⟩ := mem_filter.1 hM
  exact mem_filter.2 ⟨hMk, isTouchingMatching_mono hGH hTM⟩

end Mono

section Superset

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]

open scoped Classical in
/-- With `|R ∩ (R + δ)| ≤ τ` for every `δ ≠ 0` outside `R`, an edge `e = {c, d}` of `capGraph R`
has at most `C(τ, 2)` disjoint edges that touch no point of `e`: `c + d ∉ R`, and their points `a`
have `c + a` and `d + a` in `R`. -/
theorem card_untouched_capGraph_le_of_outer {R : Finset W} {τ : ℕ}
    (hτ : ∀ δ : W, δ ≠ 0 → δ ∉ R → (R.filter fun s => s + δ ∈ R).card ≤ τ) {e : Finset W}
    (he : e ∈ ((univ : Finset W).powersetCard 2).filter
      fun f : Finset W => (capGraph R).IsClique ↑f) :
    (((univ : Finset W).powersetCard 2).filter fun f : Finset W =>
      (capGraph R).IsClique ↑f ∧ Disjoint e f ∧
        ¬ ∃ v ∈ e, ∃ w ∈ f, (capGraph R).Adj v w).card ≤ τ.choose 2 := by
  obtain ⟨he2, hcl⟩ := mem_filter.1 he
  obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 he2).2
  have hδ : c + d ≠ 0 := fun h => hcd (by
    have h' := add_add_self_left c d
    rw [h, add_zero] at h'
    exact h')
  have hδR : c + d ∉ R := by
    rw [coe_pair, SimpleGraph.isClique_pair] at hcl
    exact (capGraph_adj.1 (hcl hcd)).2
  have hc : c ∈ ({c, d} : Finset W) := mem_insert_self c {d}
  have hd : d ∈ ({c, d} : Finset W) := mem_insert_of_mem (mem_singleton_self d)
  calc _ ≤ (((R.filter fun s => s + (c + d) ∈ R).image fun s => c + s).powersetCard 2).card := by
        refine card_le_card fun f hf => ?_
        obtain ⟨hf2, -, hdis, hnt⟩ := mem_filter.1 hf
        refine mem_powersetCard.2 ⟨fun a ha => ?_, (mem_powersetCard.1 hf2).2⟩
        have hca : c ≠ a := fun h => disjoint_left.1 hdis hc (by rw [h]; exact ha)
        have hda : d ≠ a := fun h => disjoint_left.1 hdis hd (by rw [h]; exact ha)
        have hcS : c + a ∈ R := by
          by_contra hcS
          exact hnt ⟨c, hc, a, ha, capGraph_adj.2 ⟨hca, hcS⟩⟩
        have hdS : d + a ∈ R := by
          by_contra hdS
          exact hnt ⟨d, hd, a, ha, capGraph_adj.2 ⟨hda, hdS⟩⟩
        have hsum : c + a + (c + d) = d + a := by
          calc c + a + (c + d) = (c + c) + (d + a) := by abel
            _ = d + a := by rw [add_self_zmod_two, zero_add]
        exact mem_image.2 ⟨c + a, mem_filter.2 ⟨hcS, by rw [hsum]; exact hdS⟩,
          add_add_self_left c a⟩
    _ = ((R.filter fun s => s + (c + d) ∈ R).image fun s => c + s).card.choose 2 :=
        card_powersetCard _ _
    _ ≤ (R.filter fun s => s + (c + d) ∈ R).card.choose 2 :=
        Nat.choose_le_choose 2 card_image_le
    _ ≤ τ.choose 2 := Nat.choose_le_choose 2 (hτ _ hδ hδR)

open scoped Classical in
/-- The extension law on a larger forbidden set: for `S ⊆ R`, `0 ∉ R`, `|R ∩ (R + δ)| ≤ τ` for
every `δ ≠ 0` outside `R`, `8k ≤ m + 3`, `|W| ≤ 4Δ` and `4k(k - 1)(2Δ + C(τ, 2)) ≤ (2k - 1)|W|Δ`
with `Δ = |W| - 1 - |R|`: `(|W|)_(2k) ≤ N_k(capGraph S) (m)_(2k)`. -/
theorem descFactorial_le_touching_count_mul_of_superset {S R : Finset W} (hSR : S ⊆ R)
    (h0 : (0 : W) ∉ R) {τ : ℕ}
    (hτ : ∀ δ : W, δ ≠ 0 → δ ∉ R → (R.filter fun s => s + δ ∈ R).card ≤ τ) {k m : ℕ}
    (h8 : 8 * k ≤ m + 3) (hΔ : Fintype.card W ≤ 4 * (Fintype.card W - 1 - R.card))
    (hsp : 4 * k * (k - 1) * (2 * (Fintype.card W - 1 - R.card) + τ.choose 2) ≤
      (2 * k - 1) * Fintype.card W * (Fintype.card W - 1 - R.card)) :
    (Fintype.card W).descFactorial (2 * k) ≤
      (((univ : Finset (Finset W)).powersetCard k).filter
        fun M => IsTouchingMatching (capGraph S) M).card * m.descFactorial (2 * k) := by
  have hE := two_mul_card_edges_capGraph h0
  have key : ∀ j, j ≤ k → (Fintype.card W).descFactorial (2 * j) ≤
      (((univ : Finset (Finset W)).powersetCard j).filter
        fun M => IsTouchingMatching (capGraph R) M).card * m.descFactorial (2 * j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.mul_zero, Nat.descFactorial_zero, Nat.mul_one]
      exact one_le_touching_count_zero (capGraph R)
    | succ j ih =>
      intro hj
      have hD := ih (by omega)
      have hext := touching_count_mul_card_edges_le (capGraph R)
        (fun u => (card_filter_mem_edges_capGraph h0 u).le)
        (fun e he => card_untouched_capGraph_le_of_outer hτ he) j
      rw [show 2 * j * (Fintype.card W - 1 - R.card) + j * τ.choose 2 =
        j * (2 * (Fintype.card W - 1 - R.card) + τ.choose 2) by ring] at hext
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
      simp only [Nat.descFactorial_succ]
      exact descFactorial_step_le_of_sparse hj h8 hΔ hE hsp hext hD
  exact le_trans (key k le_rfl)
    (Nat.mul_le_mul_right _ (touching_count_le_of_le (capGraph_le_of_subset hSR) k))

open scoped Classical in
/-- On a larger forbidden set with sparse outer directions the count condition of
`not_hadwigerFromSeven_of_cap_subset_count` fails on `S`. -/
theorem not_subset_count_of_superset {S R : Finset W} (hSR : S ⊆ R) (h0 : (0 : W) ∉ R)
    {τ : ℕ} (hτ : ∀ δ : W, δ ≠ 0 → δ ∉ R → (R.filter fun s => s + δ ∈ R).card ≤ τ)
    {k m : ℕ} (h8 : 8 * k ≤ m + 3) (hΔ : Fintype.card W ≤ 4 * (Fintype.card W - 1 - R.card))
    (hsp : 4 * k * (k - 1) * (2 * (Fintype.card W - 1 - R.card) + τ.choose 2) ≤
      (2 * k - 1) * Fintype.card W * (Fintype.card W - 1 - R.card)) :
    ¬ ((((univ : Finset (Finset W)).powersetCard k).filter
        fun M => IsTouchingMatching (capGraph S) M).card *
        (Fintype.card W - 2 * k).choose (m - 2 * k) < (Fintype.card W).choose m) := by
  intro hcount
  have hd := descFactorial_le_touching_count_mul_of_superset hSR h0 hτ (m := m) h8 hΔ hsp
  exact absurd hcount (not_lt.2 (choose_le_mul_choose_of_descFactorial_le (by omega) hd))

end Superset

section Product

variable {V Z : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup Z] [Module (ZMod 2) Z] [Fintype Z] [DecidableEq Z]

omit [Module (ZMod 2) V] [Fintype V] [Module (ZMod 2) Z] in
/-- For `K ⊆ V` with `|K ∩ (K + δ)| ≤ τ` for every `δ ∉ K`, the set `R = (K × Z) \ {0}` of
`V × Z` has `|R ∩ (R + δ)| ≤ τ |Z|` for every `δ ≠ 0` outside `R`: the first coordinates of
`R ∩ (R + δ)` lie in `K ∩ (K + δ.1)` and `δ.1 ∉ K`. -/
theorem card_filter_add_mem_erase_prod_le {K : Finset V} {τ : ℕ}
    (hτ : ∀ δ : V, δ ∉ K → (K.filter fun s => s + δ ∈ K).card ≤ τ) (δ : V × Z) (hδ0 : δ ≠ 0)
    (hδ : δ ∉ (K ×ˢ (univ : Finset Z)).erase 0) :
    (((K ×ˢ (univ : Finset Z)).erase 0).filter
      fun s => s + δ ∈ (K ×ˢ (univ : Finset Z)).erase 0).card ≤ τ * Fintype.card Z := by
  have hδ1 : δ.1 ∉ K := fun h => hδ (mem_erase.2 ⟨hδ0, mem_product.2 ⟨h, mem_univ _⟩⟩)
  calc _ ≤ ((K.filter fun s => s + δ.1 ∈ K) ×ˢ (univ : Finset Z)).card := by
        refine card_le_card fun s hs => ?_
        obtain ⟨hs, hsd⟩ := mem_filter.1 hs
        have h1 : s.1 ∈ K := (mem_product.1 (mem_erase.1 hs).2).1
        have h2 : (s + δ).1 ∈ K := (mem_product.1 (mem_erase.1 hsd).2).1
        exact mem_product.2 ⟨mem_filter.2 ⟨h1, by simpa using h2⟩, mem_univ _⟩
    _ = (K.filter fun s => s + δ.1 ∈ K).card * Fintype.card Z := by
        rw [card_product, card_univ]
    _ ≤ τ * Fintype.card Z := Nat.mul_le_mul_right _ (hτ _ hδ1)

omit [DecidableEq Z] in
open scoped Classical in
/-- The quotient form: for `S₀ ⊆ V` with `0 ∉ S₀` and `|K₀ ∩ (K₀ + δ)| ≤ τ` for every `δ ∉ K₀`,
`K₀ = S₀ ∪ {0}`, the set `S = S₀ × Z` of `V × Z` fails the count condition whenever
`8k ≤ m + 3`, `|V||Z| ≤ 4Δ` and `4k(k - 1)(2Δ + C(τ|Z|, 2)) ≤ (2k - 1)|V||Z|Δ` with
`Δ = |V||Z| - (|S₀| + 1)|Z|`; every `z ∈ Z` is a direction with `S ∩ (S + z) = S`. -/
theorem not_subset_count_of_prod {S₀ : Finset V} (h0 : (0 : V) ∉ S₀) {τ : ℕ}
    (hτ : ∀ δ : V, δ ∉ insert 0 S₀ →
      ((insert 0 S₀).filter fun s => s + δ ∈ insert 0 S₀).card ≤ τ)
    {k m : ℕ} (h8 : 8 * k ≤ m + 3)
    (hΔ : Fintype.card V * Fintype.card Z ≤
      4 * (Fintype.card V * Fintype.card Z - (S₀.card + 1) * Fintype.card Z))
    (hsp : 4 * k * (k - 1) * (2 * (Fintype.card V * Fintype.card Z -
        (S₀.card + 1) * Fintype.card Z) + (τ * Fintype.card Z).choose 2) ≤
      (2 * k - 1) * (Fintype.card V * Fintype.card Z) *
        (Fintype.card V * Fintype.card Z - (S₀.card + 1) * Fintype.card Z)) :
    ¬ ((((univ : Finset (Finset (V × Z))).powersetCard k).filter
        fun M => IsTouchingMatching (capGraph (S₀ ×ˢ (univ : Finset Z))) M).card *
        (Fintype.card (V × Z) - 2 * k).choose (m - 2 * k) <
          (Fintype.card (V × Z)).choose m) := by
  have hSR : S₀ ×ˢ (univ : Finset Z) ⊆ ((insert 0 S₀) ×ˢ (univ : Finset Z)).erase 0 := by
    intro s hs
    have h1 : s.1 ∈ S₀ := (mem_product.1 hs).1
    refine mem_erase.2 ⟨fun h => h0 ?_, mem_product.2 ⟨mem_insert_of_mem h1, mem_univ _⟩⟩
    rw [h] at h1
    simpa using h1
  have hR0 : (0 : V × Z) ∉ ((insert 0 S₀) ×ˢ (univ : Finset Z)).erase 0 := notMem_erase 0 _
  have hRc : (((insert 0 S₀) ×ˢ (univ : Finset Z)).erase 0).card + 1 =
      (S₀.card + 1) * Fintype.card Z := by
    rw [card_erase_add_one (mem_product.2 ⟨mem_insert_self 0 S₀, mem_univ _⟩), card_product,
      card_insert_of_notMem h0, card_univ]
  have hW : Fintype.card (V × Z) = Fintype.card V * Fintype.card Z := Fintype.card_prod V Z
  have hΔR : Fintype.card (V × Z) - 1 - (((insert 0 S₀) ×ˢ (univ : Finset Z)).erase 0).card =
      Fintype.card V * Fintype.card Z - (S₀.card + 1) * Fintype.card Z := by
    omega
  refine not_subset_count_of_superset hSR hR0 (τ := τ * Fintype.card Z)
    (fun δ hδ0 hδ => by convert card_filter_add_mem_erase_prod_le hτ δ hδ0 hδ) h8 ?_ ?_
  · rw [hΔR, hW]
    exact hΔ
  · rw [hΔR, hW]
    exact hsp

end Product

section Cubic

variable {F : Type} [Field F] [Fintype F] [CharP F 2]

omit [Fintype F] in
/-- Two points of `x ↦ (x, x ^ 3)` in characteristic `2` are determined by their sum. -/
theorem cube_pair {x y z t : F} (h1 : x + y = z + t) (h3 : x ^ 3 + y ^ 3 = z ^ 3 + t ^ 3)
    (hxy : x ≠ y) : (x = z ∧ y = t) ∨ (x = t ∧ y = z) := by
  have ht : t = x + y + z := by grind
  have hp : (x + y) * ((x + z) * (y + z)) = 0 := by grind
  rcases mul_eq_zero.1 hp with h | h
  · exact absurd (by grind) hxy
  · rcases mul_eq_zero.1 h with h | h
    · left; constructor <;> grind
    · right; constructor <;> grind

open scoped Classical in
/-- The points `(x, x ^ 3)` with `x ≠ 0`. -/
noncomputable def cubicPoints (F : Type) [Field F] [Fintype F] : Finset (F × F) :=
  ((univ : Finset F).image fun x => (x, x ^ 3)).erase 0

omit [CharP F 2] in
open scoped Classical in
theorem insert_zero_cubicPoints :
    insert 0 (cubicPoints F) = (univ : Finset F).image fun x => (x, x ^ 3) :=
  insert_erase (mem_image.2 ⟨0, mem_univ _, by simp⟩)

omit [CharP F 2] in
open scoped Classical in
theorem zero_notMem_cubicPoints : (0 : F × F) ∉ cubicPoints F := notMem_erase 0 _

omit [CharP F 2] in
open scoped Classical in
theorem card_cubicPoints_add_one : (cubicPoints F).card + 1 = Fintype.card F := by
  rw [cubicPoints, card_erase_add_one (mem_image.2 ⟨0, mem_univ _, by simp⟩),
    card_image_of_injective _ (fun x y h => (Prod.mk.injEq _ _ _ _ ▸ h).1), card_univ]

open scoped Classical in
/-- In characteristic `2` the curve `C = {(x, x ^ 3)}` has `|C ∩ (C + δ)| ≤ 2` for every `δ` off
`C`: two points `p, p'` of `C ∩ (C - δ)` give `(x, y), (x', y')` with equal sums and equal sums of
cubes, so `p' ∈ {p, p + δ}`. -/
theorem card_filter_add_mem_cubic_le_two {δ : F × F}
    (hδ : δ ∉ (univ : Finset F).image fun x => (x, x ^ 3)) :
    (((univ : Finset F).image fun x => (x, x ^ 3)).filter
      fun s => s + δ ∈ (univ : Finset F).image fun x => (x, x ^ 3)).card ≤ 2 := by
  rcases (((univ : Finset F).image fun x => (x, x ^ 3)).filter
      fun s => s + δ ∈ (univ : Finset F).image fun x => (x, x ^ 3)).eq_empty_or_nonempty
    with he | ⟨p, hp⟩
  · rw [he, card_empty]
    omega
  obtain ⟨a, c⟩ := δ
  obtain ⟨hpC, hpd⟩ := mem_filter.1 hp
  obtain ⟨x, -, rfl⟩ := mem_image.1 hpC
  obtain ⟨y, -, hy⟩ := mem_image.1 hpd
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at hy
  have hxy : x ≠ y := by
    intro h
    subst h
    apply hδ
    refine mem_image.2 ⟨0, mem_univ _, ?_⟩
    have ha : a = 0 := by grind
    have hc : c = 0 := by grind
    simp [ha, hc]
  calc _ ≤ ({(x, x ^ 3), (y, y ^ 3)} : Finset (F × F)).card := by
        refine card_le_card fun q hq => ?_
        obtain ⟨hqC, hqd⟩ := mem_filter.1 hq
        obtain ⟨x', -, rfl⟩ := mem_image.1 hqC
        obtain ⟨y', -, hy'⟩ := mem_image.1 hqd
        simp only [Prod.mk_add_mk, Prod.mk.injEq] at hy'
        have h1 : x + y = x' + y' := by grind
        have h3 : x ^ 3 + y ^ 3 = x' ^ 3 + y' ^ 3 := by grind
        rcases cube_pair h1 h3 hxy with ⟨hx, -⟩ | ⟨-, hyx⟩
        · rw [← hx]
          exact mem_insert_self _ _
        · rw [← hyx]
          exact mem_insert_of_mem (mem_singleton_self _)
    _ ≤ 2 := card_le_two

/-- The sparse inequality of the cubic product: for `2 ≤ q`, `16k ≤ q ^ 2 r` and
`2r ≤ 6(q ^ 2 - q)`, `4k(k - 1)(2(q²r - qr) + C(2r, 2)) ≤ (2k - 1) q²r (q²r - qr)`. -/
theorem cubic_sparse_le {q r k : ℕ} (h2 : 2 ≤ q) (hk : 16 * k ≤ q ^ 2 * r)
    (hr : 2 * r ≤ 6 * (q ^ 2 - q)) :
    4 * k * (k - 1) * (2 * (q * q * r - q * r) + (2 * r).choose 2) ≤
      (2 * k - 1) * (q * q * r) * (q * q * r - q * r) := by
  rw [sq] at hk hr
  have hqQ : q ≤ q * q := Nat.le_mul_of_pos_left q (by omega)
  have hsub : q * q * r - q * r = (q * q - q) * r := (Nat.sub_mul (q * q) q r).symm
  rw [hsub]
  set Q := q * q with hQ
  set D := Q - q with hD
  set s := 2 * k - 1 with hs
  set t := k - 1 with ht
  have hc : (2 * r).choose 2 ≤ 2 * r * r := by
    rw [Nat.choose_two_right]
    refine Nat.div_le_of_le_mul ?_
    calc 2 * r * (2 * r - 1) ≤ 2 * r * (2 * r) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = 2 * (2 * r * r) := by ring
  have h4 : 4 * k * t ≤ 2 * k * s := by
    calc 4 * k * t = 2 * k * (2 * t) := by ring
      _ ≤ 2 * k * s := Nat.mul_le_mul_left _ (by omega)
  have h8D : 2 * D + 2 * r ≤ 8 * D := by omega
  have hkey : 8 * (2 * k * (2 * D + 2 * r)) ≤ 8 * (Q * r * D) := by
    calc 8 * (2 * k * (2 * D + 2 * r)) = 16 * k * (2 * D + 2 * r) := by ring
      _ ≤ Q * r * (2 * D + 2 * r) := Nat.mul_le_mul_right _ hk
      _ ≤ Q * r * (8 * D) := Nat.mul_le_mul_left _ h8D
      _ = 8 * (Q * r * D) := by ring
  have hkey' : 2 * k * (2 * D + 2 * r) ≤ Q * r * D :=
    Nat.le_of_mul_le_mul_left hkey (by norm_num)
  calc 4 * k * t * (2 * (D * r) + (2 * r).choose 2)
      ≤ 2 * k * s * (2 * (D * r) + 2 * r * r) :=
        Nat.mul_le_mul h4 (Nat.add_le_add_left hc _)
    _ = s * r * (2 * k * (2 * D + 2 * r)) := by ring
    _ ≤ s * r * (Q * r * D) := Nat.mul_le_mul_left _ hkey'
    _ = s * (Q * r) * (D * r) := by ring

/-- `q²r ≤ 4(q²r - qr)` for `2 ≤ q`. -/
theorem cubic_degree_le {q r : ℕ} (h2 : 2 ≤ q) : q * q * r ≤ 4 * (q * q * r - q * r) := by
  have h43 : 4 * q ≤ 3 * (q * q) := by nlinarith
  have hsub : q * q * r - q * r = (q * q - q) * r := (Nat.sub_mul (q * q) q r).symm
  rw [hsub]
  have hQ : q * q ≤ 4 * (q * q - q) := by omega
  calc q * q * r ≤ 4 * (q * q - q) * r := Nat.mul_le_mul_right _ hQ
    _ = 4 * ((q * q - q) * r) := by ring

open scoped Classical in
/-- The cubic product `S = {(x, x ^ 3) : x ≠ 0} × Z` over a field of characteristic `2` with `q`
elements fails the count condition of `not_hadwigerFromSeven_of_cap_subset_count` for every `k`
with `8k ≤ m + 3` and `16k ≤ q ^ 2 |Z|`, as soon as `2|Z| ≤ 6(q ^ 2 - q)`: every `z ∈ Z` is a
direction with `S ∩ (S + z) = S`, and the quotient curve has direction bound `2`. -/
theorem not_subset_count_cubic {Z : Type} [AddCommGroup Z] [Module (ZMod 2) Z] [Fintype Z]
    [Module (ZMod 2) F] {k m : ℕ} (h8 : 8 * k ≤ m + 3) (h2 : 2 ≤ Fintype.card F)
    (hk : 16 * k ≤ Fintype.card F ^ 2 * Fintype.card Z)
    (hZ : 2 * Fintype.card Z ≤ 6 * (Fintype.card F ^ 2 - Fintype.card F)) :
    ¬ ((((univ : Finset (Finset ((F × F) × Z))).powersetCard k).filter
        fun M => IsTouchingMatching (capGraph (cubicPoints F ×ˢ (univ : Finset Z))) M).card *
        (Fintype.card ((F × F) × Z) - 2 * k).choose (m - 2 * k) <
          (Fintype.card ((F × F) × Z)).choose m) := by
  have hV : Fintype.card (F × F) = Fintype.card F * Fintype.card F := Fintype.card_prod F F
  refine not_subset_count_of_prod (τ := 2) zero_notMem_cubicPoints (fun δ hδ => ?_) h8 ?_ ?_
  · rw [insert_zero_cubicPoints] at hδ ⊢
    exact card_filter_add_mem_cubic_le_two hδ
  · rw [hV, card_cubicPoints_add_one]
    exact cubic_degree_le h2
  · rw [hV, card_cubicPoints_add_one]
    exact cubic_sparse_le h2 hk hZ

end Cubic

end HadwigerAndPlane
