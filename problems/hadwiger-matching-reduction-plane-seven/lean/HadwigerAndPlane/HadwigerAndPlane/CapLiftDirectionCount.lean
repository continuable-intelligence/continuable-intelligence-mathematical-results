import HadwigerAndPlane.CapTouchingExtension

set_option autoImplicit false

/-!
# Sub-matchings of translates, the top row of the subset count, and the direction-sparse side

For a graph `G` on a finite additive group write `N_j(G)` for the number of touching matchings of
size `j` and `cm(G)` for the largest size of a touching matching.

* `card_mul_choose_le_two_mul_touching_count`: for a translation-invariant `G`, `1 ≤ j` and
  `c ≤ cm(G)`, `|V| C(c, j) ≤ 2c N_j(G)`: the `j`-subsets of the translates of one touching
  `c`-matching, each met at most `2c` times.
* `choose_le_mul_choose_of_descFactorial_le`: the falling-factorial form of the subset count gives
  its binomial form.
* `descFactorial_le_touching_count_mul_of_le_cm`, `connectedMatchingNumber_lt_of_subset_count`:
  on `capGraph S`, `2c (|W|)_(2j) ≤ |W| C(c, j) (m)_(2j)` turns `c ≤ cm` into
  `(|W|)_(2j) ≤ N_j (m)_(2j)`, and the count condition of
  `not_hadwigerFromSeven_of_cap_subset_count` at `(m, j)` into `cm < c`.
* `descFactorial_eight_mul_le_four_mul`, `subset_count_iff_cm_lt_of_card_eq_eight_mul`: at
  `|W| = 8k` and `8k ≤ m + 3`, `m ≤ |W|`, the count condition holds iff `cm(capGraph S) < k`.
* `card_untouched_capGraph_le_of_directions`, `descFactorial_le_touching_count_mul_of_directions`,
  `not_subset_count_of_directions`: with `|S ∩ (S + δ)| ≤ τ` for every `δ ≠ 0`, an edge has at
  most `C(τ, 2)` disjoint edges that do not touch it, and the extension law gives
  `(|W|)_(2k) ≤ N_k (m)_(2k)` whenever `4k(k - 1)(2Δ + C(τ, 2)) ≤ (2k - 1)|W|Δ`.

No enumeration and no sample: one fibre count, one identity of falling factorials, one inclusion
of edges into a translate of `S ∩ (S + δ)`, and the induction of `CapTouchingExtension`.
-/

namespace HadwigerAndPlane

open Finset

section Lift

variable {V : Type} [AddCommGroup V]

/-- Translating a finset by `t` and back by `-t` returns it. -/
theorem image_add_image_add_neg (e : Finset V) (t : V) [DecidableEq V] :
    (e.image (· + t)).image (· + -t) = e := by
  ext x
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    rwa [add_neg_cancel_right]
  · intro hx
    exact ⟨x + t, ⟨x, hx, rfl⟩, add_neg_cancel_right x t⟩

/-- Translating a family of finsets by `t` and back by `-t` returns it. -/
theorem image_image_add_image_add_neg (F : Finset (Finset V)) (t : V) [DecidableEq V] :
    (F.image fun e => e.image (· + t)).image (fun e => e.image (· + -t)) = F := by
  ext E
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨E', hE', rfl⟩, rfl⟩
    rwa [image_add_image_add_neg]
  · intro hE
    exact ⟨E.image (· + t), ⟨E, hE, rfl⟩, image_add_image_add_neg E t⟩

open scoped Classical in
/-- For a translation-invariant graph `G` on a finite additive group, `1 ≤ j` and `c ≤ cm G`,
`|V| C(c, j) ≤ 2c N_j(G)`: the pairs `(t, M')` with `M'` a `j`-subset of one touching
`c`-matching `M` go to the translates `M' + t`, and the fibre over a `j`-matching `b` injects,
through `t ↦ a - t` for a fixed point `a` of `b`, into the `2c` points of `M`. -/
theorem card_mul_choose_le_two_mul_touching_count [Fintype V] {G : SimpleGraph V}
    (hG : ∀ t x y, G.Adj x y → G.Adj (x + t) (y + t)) {c j : ℕ} (hj : 1 ≤ j)
    (hc : c ≤ connectedMatchingNumber G) :
    Fintype.card V * c.choose j ≤ 2 * c * (((univ : Finset (Finset V)).powersetCard j).filter
      fun M => IsTouchingMatching G M).card := by
  obtain ⟨M, hM, hMc⟩ := exists_isTouchingMatching_card_eq hc
  have hmaps : ∀ p ∈ (univ : Finset V) ×ˢ M.powersetCard j,
      (p.2.image fun e => e.image (· + p.1)) ∈
        ((univ : Finset (Finset V)).powersetCard j).filter fun M => IsTouchingMatching G M := by
    intro p hp
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 (mem_product.1 hp).2
    obtain ⟨hT, hc'⟩ := isTouchingMatching_image_add hG (hM.subset hsub) p.1
    exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hc'.trans hcard⟩, hT⟩
  have hfib : ∀ b ∈ ((univ : Finset (Finset V)).powersetCard j).filter
      (fun M => IsTouchingMatching G M),
      (((univ : Finset V) ×ˢ M.powersetCard j).filter
        fun p => (p.2.image fun e => e.image (· + p.1)) = b).card ≤ 2 * c := by
    intro b hb
    obtain ⟨hbj, hbT⟩ := mem_filter.1 hb
    have hbc : b.card = j := (mem_powersetCard.1 hbj).2
    obtain ⟨e₀, he₀⟩ : b.Nonempty := card_pos.1 (by omega)
    obtain ⟨a, ha⟩ : e₀.Nonempty := card_pos.1 (by rw [(hbT.1 e₀ he₀).1]; norm_num)
    have hto : ∀ p ∈ ((univ : Finset V) ×ˢ M.powersetCard j).filter
        (fun p => (p.2.image fun e => e.image (· + p.1)) = b), a - p.1 ∈ M.biUnion id := by
      intro p hp
      obtain ⟨hpD, hpb⟩ := mem_filter.1 hp
      have hsub := (mem_powersetCard.1 (mem_product.1 hpD).2).1
      have he₀' : e₀ ∈ p.2.image fun e => e.image (· + p.1) := by rw [hpb]; exact he₀
      obtain ⟨e, he, rfl⟩ := mem_image.1 he₀'
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      refine mem_biUnion.2 ⟨e, hsub he, ?_⟩
      rw [add_sub_cancel_right]
      exact hx
    have hinj : Set.InjOn (fun p : V × Finset (Finset V) => a - p.1)
        ↑(((univ : Finset V) ×ˢ M.powersetCard j).filter
          (fun p => (p.2.image fun e => e.image (· + p.1)) = b)) := by
      intro p hp q hq hpq
      have hpb := (mem_filter.1 (mem_coe.1 hp)).2
      have hqb := (mem_filter.1 (mem_coe.1 hq)).2
      have h1 : p.1 = q.1 := sub_right_inj.1 hpq
      have e1 : p.2 = b.image fun e => e.image (· + -p.1) := by
        rw [← hpb]
        exact (image_image_add_image_add_neg p.2 p.1).symm
      have e2 : q.2 = b.image fun e => e.image (· + -q.1) := by
        rw [← hqb]
        exact (image_image_add_image_add_neg q.2 q.1).symm
      exact Prod.ext h1 (by rw [e1, e2, h1])
    calc _ ≤ (M.biUnion id).card :=
          card_le_card_of_injOn _ (fun p hp => mem_coe.2 (hto p (mem_coe.1 hp))) hinj
      _ = 2 * c := by rw [card_biUnion_of_isTouchingMatching hM, hMc]
  have h := card_le_mul_card_image_of_maps_to hmaps (2 * c) hfib
  rwa [card_product, card_univ, card_powersetCard, hMc] at h

end Lift

/-- The falling-factorial form of the subset count gives its binomial form: for `2j ≤ m`,
`(N)_(2j) ≤ A (m)_(2j)` gives `C(N, m) ≤ A C(N - 2j, m - 2j)`. -/
theorem choose_le_mul_choose_of_descFactorial_le {N A j m : ℕ} (h2j : 2 * j ≤ m)
    (h : N.descFactorial (2 * j) ≤ A * m.descFactorial (2 * j)) :
    N.choose m ≤ A * (N - 2 * j).choose (m - 2 * j) := by
  have hid : N.choose m * m.descFactorial (2 * j) =
      (N - 2 * j).choose (m - 2 * j) * N.descFactorial (2 * j) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    have hc := Nat.choose_mul (n := N) (k := m) (s := 2 * j) h2j
    calc N.choose m * (Nat.factorial (2 * j) * m.choose (2 * j))
        = Nat.factorial (2 * j) * (N.choose m * m.choose (2 * j)) := by ring
      _ = Nat.factorial (2 * j) * (N.choose (2 * j) * (N - 2 * j).choose (m - 2 * j)) := by
        rw [hc]
      _ = _ := by ring
  have hpos : 0 < m.descFactorial (2 * j) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos h2j)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc N.choose m * m.descFactorial (2 * j)
      = (N - 2 * j).choose (m - 2 * j) * N.descFactorial (2 * j) := hid
    _ ≤ (N - 2 * j).choose (m - 2 * j) * (A * m.descFactorial (2 * j)) :=
        Nat.mul_le_mul_left _ h
    _ = A * (N - 2 * j).choose (m - 2 * j) * m.descFactorial (2 * j) := by ring

/-- `(8k)_(2k) ≤ 4 (m)_(2k)` for `1 ≤ k` and `8k ≤ m + 3`: with `k = t + 1`,
`(6t+4)(6t+5)(6t+6) (8k)_(2k) = (8t+8)(8t+7)(8t+6) (8k-3)_(2k)` and
`4(6t+4)(6t+5)(6t+6) - (8t+8)(8t+7)(8t+6) = 352t^3 + 816t^2 + 608t + 144`. -/
theorem descFactorial_eight_mul_le_four_mul {k m : ℕ} (hk : 1 ≤ k) (h8 : 8 * k ≤ m + 3) :
    (8 * k).descFactorial (2 * k) ≤ 4 * m.descFactorial (2 * k) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  rw [show 8 * (t + 1) = 8 * t + 8 by ring, show 2 * (t + 1) = 2 * t + 2 by ring]
  have hmono : (8 * t + 5).descFactorial (2 * t + 2) ≤ m.descFactorial (2 * t + 2) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
  have hA : (8 * t + 8).descFactorial (2 * t + 5) =
      (8 * t + 8) * (8 * t + 7) * (8 * t + 6) * (8 * t + 5).descFactorial (2 * t + 2) := by
    have h1 := Nat.succ_descFactorial_succ (8 * t + 7) (2 * t + 4)
    have h2 := Nat.succ_descFactorial_succ (8 * t + 6) (2 * t + 3)
    have h3 := Nat.succ_descFactorial_succ (8 * t + 5) (2 * t + 2)
    rw [show 8 * t + 8 = 8 * t + 7 + 1 from rfl, show 2 * t + 5 = 2 * t + 4 + 1 from rfl, h1,
      show 8 * t + 7 = 8 * t + 6 + 1 from rfl, show 2 * t + 4 = 2 * t + 3 + 1 from rfl, h2,
      show 8 * t + 6 = 8 * t + 5 + 1 from rfl, show 2 * t + 3 = 2 * t + 2 + 1 from rfl, h3]
    ring
  have hB : (8 * t + 8).descFactorial (2 * t + 5) =
      (6 * t + 4) * (6 * t + 5) * (6 * t + 6) * (8 * t + 8).descFactorial (2 * t + 2) := by
    have h1 := Nat.descFactorial_succ (8 * t + 8) (2 * t + 4)
    have h2 := Nat.descFactorial_succ (8 * t + 8) (2 * t + 3)
    have h3 := Nat.descFactorial_succ (8 * t + 8) (2 * t + 2)
    rw [show 8 * t + 8 - (2 * t + 4) = 6 * t + 4 by omega] at h1
    rw [show 8 * t + 8 - (2 * t + 3) = 6 * t + 5 by omega] at h2
    rw [show 8 * t + 8 - (2 * t + 2) = 6 * t + 6 by omega] at h3
    rw [show 2 * t + 5 = 2 * t + 4 + 1 from rfl, h1, show 2 * t + 4 = 2 * t + 3 + 1 from rfl, h2,
      show 2 * t + 3 = 2 * t + 2 + 1 from rfl, h3]
    ring
  have hpoly : (8 * t + 8) * (8 * t + 7) * (8 * t + 6) ≤
      4 * ((6 * t + 4) * (6 * t + 5) * (6 * t + 6)) := by
    have h : 4 * ((6 * t + 4) * (6 * t + 5) * (6 * t + 6)) =
        (8 * t + 8) * (8 * t + 7) * (8 * t + 6) + (352 * t ^ 3 + 816 * t ^ 2 + 608 * t + 144) := by
      ring
    rw [h]
    exact Nat.le_add_right _ _
  have hApos : 0 < (6 * t + 4) * (6 * t + 5) * (6 * t + 6) := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ hApos
  calc (6 * t + 4) * (6 * t + 5) * (6 * t + 6) * (8 * t + 8).descFactorial (2 * t + 2)
      = (8 * t + 8) * (8 * t + 7) * (8 * t + 6) * (8 * t + 5).descFactorial (2 * t + 2) :=
        hB.symm.trans hA
    _ ≤ 4 * ((6 * t + 4) * (6 * t + 5) * (6 * t + 6)) * (8 * t + 5).descFactorial (2 * t + 2) :=
        Nat.mul_le_mul_right _ hpoly
    _ ≤ 4 * ((6 * t + 4) * (6 * t + 5) * (6 * t + 6)) * m.descFactorial (2 * t + 2) :=
        Nat.mul_le_mul_left _ hmono
    _ = (6 * t + 4) * (6 * t + 5) * (6 * t + 6) * (4 * m.descFactorial (2 * t + 2)) := by ring

section Cap

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]

open scoped Classical in
/-- A touching `c`-matching of `capGraph S` and `2c (|W|)_(2j) ≤ |W| C(c, j) (m)_(2j)` with
`1 ≤ j ≤ c` give `(|W|)_(2j) ≤ N_j(capGraph S) (m)_(2j)`. -/
theorem descFactorial_le_touching_count_mul_of_le_cm {S : Finset W} {c j m : ℕ} (hj : 1 ≤ j)
    (hjc : j ≤ c) (hc : c ≤ connectedMatchingNumber (capGraph S))
    (harith : 2 * c * (Fintype.card W).descFactorial (2 * j) ≤
      Fintype.card W * c.choose j * m.descFactorial (2 * j)) :
    (Fintype.card W).descFactorial (2 * j) ≤
      (((univ : Finset (Finset W)).powersetCard j).filter
        fun M => IsTouchingMatching (capGraph S) M).card * m.descFactorial (2 * j) := by
  have hlift := card_mul_choose_le_two_mul_touching_count
    (fun t _ _ h => capGraph_adj_add_right t h) hj hc
  have hpos : 0 < 2 * c := by omega
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc 2 * c * (Fintype.card W).descFactorial (2 * j)
      ≤ Fintype.card W * c.choose j * m.descFactorial (2 * j) := harith
    _ ≤ 2 * c * (((univ : Finset (Finset W)).powersetCard j).filter
          fun M => IsTouchingMatching (capGraph S) M).card * m.descFactorial (2 * j) :=
        Nat.mul_le_mul_right _ hlift
    _ = _ := by ring

open scoped Classical in
/-- The count condition of `not_hadwigerFromSeven_of_cap_subset_count` at `(m, j)`, with
`1 ≤ j ≤ c`, `2j ≤ m` and `2c (|W|)_(2j) ≤ |W| C(c, j) (m)_(2j)`, gives `cm(capGraph S) < c`. -/
theorem connectedMatchingNumber_lt_of_subset_count {S : Finset W} {c j m : ℕ} (hj : 1 ≤ j)
    (hjc : j ≤ c) (h2j : 2 * j ≤ m)
    (harith : 2 * c * (Fintype.card W).descFactorial (2 * j) ≤
      Fintype.card W * c.choose j * m.descFactorial (2 * j))
    (hcount : (((univ : Finset (Finset W)).powersetCard j).filter
        fun M => IsTouchingMatching (capGraph S) M).card *
        (Fintype.card W - 2 * j).choose (m - 2 * j) < (Fintype.card W).choose m) :
    connectedMatchingNumber (capGraph S) < c := by
  by_contra hge
  have hd := descFactorial_le_touching_count_mul_of_le_cm hj hjc (not_lt.1 hge) harith
  exact absurd hcount (not_lt.2 (choose_le_mul_choose_of_descFactorial_le h2j hd))

open scoped Classical in
/-- At `|W| = 8k`, `1 ≤ k`, `8k ≤ m + 3` and `m ≤ |W|`, the count condition of
`not_hadwigerFromSeven_of_cap_subset_count` holds iff `cm(capGraph S) < k`, for every `S`. -/
theorem subset_count_iff_cm_lt_of_card_eq_eight_mul {S : Finset W} {k m : ℕ} (hk : 1 ≤ k)
    (hW : Fintype.card W = 8 * k) (h8 : 8 * k ≤ m + 3) (hmW : m ≤ Fintype.card W) :
    (((univ : Finset (Finset W)).powersetCard k).filter
        fun M => IsTouchingMatching (capGraph S) M).card *
        (Fintype.card W - 2 * k).choose (m - 2 * k) < (Fintype.card W).choose m ↔
      connectedMatchingNumber (capGraph S) < k := by
  constructor
  · intro hcount
    refine connectedMatchingNumber_lt_of_subset_count hk le_rfl (by omega) ?_ hcount
    rw [Nat.choose_self, mul_one, hW]
    calc 2 * k * (8 * k).descFactorial (2 * k) ≤ 2 * k * (4 * m.descFactorial (2 * k)) :=
          Nat.mul_le_mul_left _ (descFactorial_eight_mul_le_four_mul hk h8)
      _ = 8 * k * m.descFactorial (2 * k) := by ring
  · intro hlt
    rw [card_filter_touching_eq_zero_iff.2 hlt, zero_mul]
    exact Nat.choose_pos hmW

open scoped Classical in
/-- With `|S ∩ (S + δ)| ≤ τ` for every `δ ≠ 0`, an edge `e = {c, d}` of `capGraph S` has at most
`C(τ, 2)` disjoint edges that touch no point of `e`: their points `a` have `c + a` and `d + a` in
`S`, so they lie in `c + (S ∩ (S + c + d))`. -/
theorem card_untouched_capGraph_le_of_directions {S : Finset W} {τ : ℕ}
    (hτ : ∀ δ : W, δ ≠ 0 → (S.filter fun s => s + δ ∈ S).card ≤ τ) {e : Finset W}
    (he : e ∈ ((univ : Finset W).powersetCard 2).filter
      fun f : Finset W => (capGraph S).IsClique ↑f) :
    (((univ : Finset W).powersetCard 2).filter fun f : Finset W =>
      (capGraph S).IsClique ↑f ∧ Disjoint e f ∧
        ¬ ∃ v ∈ e, ∃ w ∈ f, (capGraph S).Adj v w).card ≤ τ.choose 2 := by
  obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 (mem_filter.1 he).1).2
  have hδ : c + d ≠ 0 := fun h => hcd (by
    have h' := add_add_self_left c d
    rw [h, add_zero] at h'
    exact h')
  have hc : c ∈ ({c, d} : Finset W) := mem_insert_self c {d}
  have hd : d ∈ ({c, d} : Finset W) := mem_insert_of_mem (mem_singleton_self d)
  calc _ ≤ (((S.filter fun s => s + (c + d) ∈ S).image fun s => c + s).powersetCard 2).card := by
        refine card_le_card fun f hf => ?_
        obtain ⟨hf2, -, hdis, hnt⟩ := mem_filter.1 hf
        refine mem_powersetCard.2 ⟨fun a ha => ?_, (mem_powersetCard.1 hf2).2⟩
        have hca : c ≠ a := fun h => disjoint_left.1 hdis hc (by rw [h]; exact ha)
        have hda : d ≠ a := fun h => disjoint_left.1 hdis hd (by rw [h]; exact ha)
        have hcS : c + a ∈ S := by
          by_contra hcS
          exact hnt ⟨c, hc, a, ha, capGraph_adj.2 ⟨hca, hcS⟩⟩
        have hdS : d + a ∈ S := by
          by_contra hdS
          exact hnt ⟨d, hd, a, ha, capGraph_adj.2 ⟨hda, hdS⟩⟩
        have hsum : c + a + (c + d) = d + a := by
          calc c + a + (c + d) = (c + c) + (d + a) := by abel
            _ = d + a := by rw [add_self_zmod_two, zero_add]
        exact mem_image.2 ⟨c + a, mem_filter.2 ⟨hcS, by rw [hsum]; exact hdS⟩,
          add_add_self_left c a⟩
    _ = ((S.filter fun s => s + (c + d) ∈ S).image fun s => c + s).card.choose 2 :=
        card_powersetCard _ _
    _ ≤ (S.filter fun s => s + (c + d) ∈ S).card.choose 2 :=
        Nat.choose_le_choose 2 card_image_le
    _ ≤ τ.choose 2 := Nat.choose_le_choose 2 (hτ _ hδ)

open scoped Classical in
/-- The extension law on the direction-sparse side: for a cap `S` with `|S ∩ (S + δ)| ≤ τ` for
every `δ ≠ 0`, `8k ≤ m + 3`, `m ≤ |W|` and `4k(k - 1)(2Δ + C(τ, 2)) ≤ (2k - 1)|W|Δ`,
`Δ = |W| - 1 - |S|`: `(|W|)_(2k) ≤ N_k(capGraph S) (m)_(2k)`. -/
theorem descFactorial_le_touching_count_mul_of_directions {S : Finset W}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {τ : ℕ}
    (hτ : ∀ δ : W, δ ≠ 0 → (S.filter fun s => s + δ ∈ S).card ≤ τ) {k m : ℕ}
    (h8 : 8 * k ≤ m + 3) (hmW : m ≤ Fintype.card W)
    (hsp : 4 * k * (k - 1) * (2 * (Fintype.card W - 1 - S.card) + τ.choose 2) ≤
      (2 * k - 1) * Fintype.card W * (Fintype.card W - 1 - S.card)) :
    (Fintype.card W).descFactorial (2 * k) ≤
      (((univ : Finset (Finset W)).powersetCard k).filter
        fun M => IsTouchingMatching (capGraph S) M).card * m.descFactorial (2 * k) := by
  have h0 : (0 : W) ∉ S := fun h => hS 0 h 0 h (by rw [add_zero]; exact h)
  have h2S := two_mul_card_le_of_cap hS
  have hE := two_mul_card_edges_capGraph h0
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.mul_zero, Nat.descFactorial_zero, Nat.mul_one]
    exact one_le_touching_count_zero (capGraph S)
  have hΔ : Fintype.card W ≤ 4 * (Fintype.card W - 1 - S.card) := by omega
  have key : ∀ j, j ≤ k → (Fintype.card W).descFactorial (2 * j) ≤
      (((univ : Finset (Finset W)).powersetCard j).filter
        fun M => IsTouchingMatching (capGraph S) M).card * m.descFactorial (2 * j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.mul_zero, Nat.descFactorial_zero, Nat.mul_one]
      exact one_le_touching_count_zero (capGraph S)
    | succ j ih =>
      intro hj
      have hD := ih (by omega)
      have hext := touching_count_mul_card_edges_le (capGraph S)
        (fun u => (card_filter_mem_edges_capGraph h0 u).le)
        (fun e he => card_untouched_capGraph_le_of_directions hτ he) j
      rw [show 2 * j * (Fintype.card W - 1 - S.card) + j * τ.choose 2 =
        j * (2 * (Fintype.card W - 1 - S.card) + τ.choose 2) by ring] at hext
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
      simp only [Nat.descFactorial_succ]
      exact descFactorial_step_le_of_sparse hj h8 hΔ hE hsp hext hD
  exact key k le_rfl

open scoped Classical in
/-- On the direction-sparse side the count condition of
`not_hadwigerFromSeven_of_cap_subset_count` fails. -/
theorem not_subset_count_of_directions {S : Finset W}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {τ : ℕ}
    (hτ : ∀ δ : W, δ ≠ 0 → (S.filter fun s => s + δ ∈ S).card ≤ τ) {k m : ℕ}
    (h8 : 8 * k ≤ m + 3)
    (hsp : 4 * k * (k - 1) * (2 * (Fintype.card W - 1 - S.card) + τ.choose 2) ≤
      (2 * k - 1) * Fintype.card W * (Fintype.card W - 1 - S.card)) :
    ¬ ((((univ : Finset (Finset W)).powersetCard k).filter
        fun M => IsTouchingMatching (capGraph S) M).card *
        (Fintype.card W - 2 * k).choose (m - 2 * k) < (Fintype.card W).choose m) := by
  intro hcount
  rcases lt_or_ge (Fintype.card W) m with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt hlt] at hcount
    exact Nat.not_lt_zero _ hcount
  have hd := descFactorial_le_touching_count_mul_of_directions hS hτ h8 hle hsp
  exact absurd hcount (not_lt.2 (choose_le_mul_choose_of_descFactorial_le (by omega) hd))

end Cap

end HadwigerAndPlane
