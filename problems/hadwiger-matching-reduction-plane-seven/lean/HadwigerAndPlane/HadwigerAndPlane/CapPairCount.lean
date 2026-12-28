import HadwigerAndPlane.CapTranslateCount

set_option autoImplicit false

/-!
# The pair count of touching matchings over a family and the share of small members

For a finite family `F` of graphs `G i` on a finite vertex type `V` and `k : ℕ`, write `N_k(G i)`
for the number of touching matchings of size `k` of `G i`. The family count of `CapFamilyCount`
is `∑_{i ∈ F} N_k(G i)` (`sum_card_filter_touching_eq`). The pair count, the sum over ordered
pairs `(M, M')` of `k`-sets of finsets of the number of members on which both `M` and `M'` are
touching matchings, is `∑_{i ∈ F} N_k(G i) ^ 2`.

* `card_le_cm_of_isTouchingMatching`, `card_filter_touching_eq_zero_iff`: `N_k(G) = 0` iff
  `cm G < k`.
* `sum_card_filter_touching_eq_zero_iff`: the count is `0` iff every member has `cm < k`.
* `exists_family_count_lt_iff`: a family of members of a class with count below its size exists
  iff some member of the class has `cm < k`.
* `exists_two_member_family_count_lt`: a graph `G₁` with `cm G₁ < k` and any graph `G₀` carry a
  family meeting both, with count below its size.
* `sum_card_filter_touching_pair_eq`: the pair count is `∑_{i ∈ F} N_k(G i) ^ 2`.
* `sq_sum_le_card_filter_pos_mul_sum_sq`: `(∑ n) ^ 2 ≤ #{i | 0 < n i} · ∑ n ^ 2`.
* `card_le_sum_of_card_mul_sum_sq_le`: values in `{0} ∪ [c, ∞)` with `0 < c`, a positive sum and
  `|F| ∑ n ^ 2 ≤ c (∑ n) ^ 2` give `|F| ≤ ∑ n`.
* `sq_count_le_card_filter_mul_pair_count`: `count ^ 2 ≤ #{i | k ≤ cm (G i)} · pair count`.
* `card_le_count_of_pair_count`: for sets `S i` of a `ZMod 2`-module with `|V| = 8 k`, a positive
  count with `|F| · pair count ≤ 4 count ^ 2` gives `|F| ≤ count`.
* `seven_mul_card_filter_lt_le_three_mul_card`: a positive count with
  `4 |F| · pair count ≤ 7 count ^ 2` gives `7 #{i | cm (G i) < k} ≤ 3 |F|`.
-/

namespace HadwigerAndPlane

open Finset

/-- A touching matching `M` of a graph on a finite vertex type has `|M| ≤ cm`. -/
theorem card_le_cm_of_isTouchingMatching {V : Type} [Finite V] {G : SimpleGraph V}
    {M : Finset (Finset V)} (hM : IsTouchingMatching G M) :
    M.card ≤ connectedMatchingNumber G := by
  have := Fintype.ofFinite V
  unfold connectedMatchingNumber
  exact le_csSup ⟨Fintype.card (Finset V), fun _ ⟨M', _, hn⟩ => hn ▸ card_le_univ M'⟩
    ⟨M, hM, rfl⟩

open scoped Classical in
/-- On a finite vertex type the number of touching matchings of size `k` is `0` iff `cm < k`. -/
theorem card_filter_touching_eq_zero_iff {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    (((univ : Finset (Finset V)).powersetCard k).filter
      fun M => IsTouchingMatching G M).card = 0 ↔ connectedMatchingNumber G < k := by
  rw [card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro h
    by_contra hk
    obtain ⟨M, hM, hMk⟩ := exists_isTouchingMatching_card_eq (not_lt.1 hk)
    exact h (mem_powersetCard.2 ⟨subset_univ _, hMk⟩) hM
  · intro h M hM hT
    have hle := card_le_cm_of_isTouchingMatching hT
    rw [(mem_powersetCard.1 hM).2] at hle
    omega

open scoped Classical in
/-- The family count is `0` iff every member has `cm < k`. -/
theorem sum_card_filter_touching_eq_zero_iff {V ι : Type} [Fintype V] (F : Finset ι)
    (G : ι → SimpleGraph V) (k : ℕ) :
    ∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
        (F.filter fun i => IsTouchingMatching (G i) M).card = 0 ↔
      ∀ i ∈ F, connectedMatchingNumber (G i) < k := by
  rw [sum_card_filter_touching_eq F G k, sum_eq_zero_iff]
  exact forall₂_congr fun _ _ => card_filter_touching_eq_zero_iff

open scoped Classical in
/-- A family of members of a class `C` with count below its size exists iff some member of the
class has `cm < k`. -/
theorem exists_family_count_lt_iff {V ι : Type} [Fintype V] (C : ι → Prop)
    (G : ι → SimpleGraph V) (k : ℕ) :
    (∃ F : Finset ι, (∀ i ∈ F, C i) ∧ ∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
        (F.filter fun i => IsTouchingMatching (G i) M).card < F.card) ↔
      ∃ i, C i ∧ connectedMatchingNumber (G i) < k := by
  constructor
  · rintro ⟨F, hC, hcount⟩
    obtain ⟨i, hi, hlt⟩ := exists_cm_lt_of_family_count F G k hcount
    exact ⟨i, hC i hi, hlt⟩
  · rintro ⟨i, hCi, hlt⟩
    refine ⟨{i}, fun j hj => by rw [mem_singleton.1 hj]; exact hCi, ?_⟩
    have h0 := (sum_card_filter_touching_eq_zero_iff {i} G k).2
      fun j hj => by rw [mem_singleton.1 hj]; exact hlt
    rw [h0, card_singleton]
    exact Nat.one_pos

open scoped Classical in
/-- A graph `G₁` with `cm G₁ < k` and any graph `G₀` carry a family on `range (N_k(G₀) + 2)`
whose member `0` is `G₀` and whose other members are `G₁`, with count `N_k(G₀)` below its
size. -/
theorem exists_two_member_family_count_lt {V : Type} [Fintype V] (G₀ G₁ : SimpleGraph V)
    {k : ℕ} (h₁ : connectedMatchingNumber G₁ < k) :
    ∃ (F : Finset ℕ) (G : ℕ → SimpleGraph V), 0 ∈ F ∧ 1 ∈ F ∧ G 0 = G₀ ∧ G 1 = G₁ ∧
      (∀ i ∈ F, G i = G₀ ∨ G i = G₁) ∧
      ∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
        (F.filter fun i => IsTouchingMatching (G i) M).card < F.card := by
  obtain ⟨n, hn⟩ : ∃ n, (((univ : Finset (Finset V)).powersetCard k).filter
      fun M => IsTouchingMatching G₀ M).card = n := ⟨_, rfl⟩
  have h0 := (card_filter_touching_eq_zero_iff (G := G₁) (k := k)).2 h₁
  refine ⟨range (n + 2), fun i => if i = 0 then G₀ else G₁, by simp, by simp, by simp,
    by simp, fun i _ => ?_, ?_⟩
  · by_cases hi : i = 0
    · exact Or.inl (if_pos hi)
    · exact Or.inr (if_neg hi)
  · rw [sum_card_filter_touching_eq (range (n + 2)) (fun i => if i = 0 then G₀ else G₁) k,
      card_range, sum_range_succ']
    simp only [Nat.add_one_ne_zero, if_false, if_true, h0, sum_const_zero, zero_add, hn]
    omega

open scoped Classical in
/-- The pair count over a family: the sum over ordered pairs `(M, M')` of `k`-sets of finsets of
the number of members on which both are touching matchings is `∑_{i ∈ F} N_k(G i) ^ 2`. -/
theorem sum_card_filter_touching_pair_eq {V ι : Type} [Fintype V] (F : Finset ι)
    (G : ι → SimpleGraph V) (k : ℕ) :
    ∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
      ∑ M' ∈ (univ : Finset (Finset V)).powersetCard k,
        (F.filter fun i => IsTouchingMatching (G i) M ∧ IsTouchingMatching (G i) M').card =
      ∑ i ∈ F, (((univ : Finset (Finset V)).powersetCard k).filter
        fun M => IsTouchingMatching (G i) M).card ^ 2 := by
  simp only [card_filter, sq, sum_mul_sum, ite_zero_mul_ite_zero, mul_one]
  conv_lhs => enter [2, M]; rw [sum_comm]
  exact sum_comm

/-- Cauchy-Schwarz on the support:
`(∑_{i ∈ F} n i) ^ 2 ≤ #{i ∈ F | 0 < n i} · ∑_{i ∈ F} n i ^ 2`. -/
theorem sq_sum_le_card_filter_pos_mul_sum_sq {ι : Type} (F : Finset ι) (n : ι → ℕ) :
    (∑ i ∈ F, n i) ^ 2 ≤ (F.filter fun i => 0 < n i).card * ∑ i ∈ F, n i ^ 2 := by
  have hsum : ∑ i ∈ F, n i = ∑ i ∈ F.filter (fun i => 0 < n i), n i := by
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by split_ifs with h <;> omega
  have hsq : ∑ i ∈ F.filter (fun i => 0 < n i), n i ^ 2 ≤ ∑ i ∈ F, n i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
  calc (∑ i ∈ F, n i) ^ 2 = (∑ i ∈ F.filter (fun i => 0 < n i), n i) ^ 2 := by rw [hsum]
    _ ≤ (F.filter fun i => 0 < n i).card * ∑ i ∈ F.filter (fun i => 0 < n i), n i ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ (F.filter fun i => 0 < n i).card * ∑ i ∈ F, n i ^ 2 := Nat.mul_le_mul_left _ hsq

/-- Values in `{0} ∪ [c, ∞)` with `0 < c`, a positive sum and `|F| ∑ n ^ 2 ≤ c (∑ n) ^ 2` give
`|F| ≤ ∑ n`. -/
theorem card_le_sum_of_card_mul_sum_sq_le {ι : Type} (F : Finset ι) (n : ι → ℕ) {c : ℕ}
    (hc : 0 < c) (hgap : ∀ i ∈ F, n i = 0 ∨ c ≤ n i) (hpos : 0 < ∑ i ∈ F, n i)
    (h : F.card * ∑ i ∈ F, n i ^ 2 ≤ c * (∑ i ∈ F, n i) ^ 2) :
    F.card ≤ ∑ i ∈ F, n i := by
  have hle : c * ∑ i ∈ F, n i ≤ ∑ i ∈ F, n i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rcases hgap i hi with h0 | hci
    · rw [h0]
      simp
    · rw [sq]
      exact Nat.mul_le_mul_right _ hci
  have h2 : F.card * (c * ∑ i ∈ F, n i) ≤ (∑ i ∈ F, n i) * (c * ∑ i ∈ F, n i) := by
    calc F.card * (c * ∑ i ∈ F, n i) ≤ F.card * ∑ i ∈ F, n i ^ 2 := Nat.mul_le_mul_left _ hle
      _ ≤ c * (∑ i ∈ F, n i) ^ 2 := h
      _ = (∑ i ∈ F, n i) * (c * ∑ i ∈ F, n i) := by ring
  exact le_of_mul_le_mul_right h2 (Nat.mul_pos hc hpos)

open scoped Classical in
/-- The second moment over a family: `count ^ 2 ≤ #{i ∈ F | k ≤ cm (G i)} · pair count`. -/
theorem sq_count_le_card_filter_mul_pair_count {V ι : Type} [Fintype V] (F : Finset ι)
    (G : ι → SimpleGraph V) (k : ℕ) :
    (∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
        (F.filter fun i => IsTouchingMatching (G i) M).card) ^ 2 ≤
      (F.filter fun i => k ≤ connectedMatchingNumber (G i)).card *
        ∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
          ∑ M' ∈ (univ : Finset (Finset V)).powersetCard k,
            (F.filter fun i => IsTouchingMatching (G i) M ∧
              IsTouchingMatching (G i) M').card := by
  rw [sum_card_filter_touching_eq F G k, sum_card_filter_touching_pair_eq F G k]
  refine (sq_sum_le_card_filter_pos_mul_sum_sq F _).trans (Nat.mul_le_mul_right _ ?_)
  refine card_le_card fun i hi => ?_
  obtain ⟨hiF, hpos⟩ := mem_filter.1 hi
  refine mem_filter.2 ⟨hiF, ?_⟩
  by_contra hlt
  exact (Nat.pos_iff_ne_zero.1 hpos) (card_filter_touching_eq_zero_iff.2 (not_le.1 hlt))

open scoped Classical in
/-- For sets `S i` of a `ZMod 2`-module with `|V| = 8 k`, a positive count with
`|F| · pair count ≤ 4 count ^ 2` gives `|F| ≤ count`. -/
theorem card_le_count_of_pair_count {V ι : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (F : Finset ι) (S : ι → Finset V) {k : ℕ} (hV : Fintype.card V = 8 * k)
    (hpos : 0 < ∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
      (F.filter fun i => IsTouchingMatching (capGraph (S i)) M).card)
    (h : F.card * ∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
          ∑ M' ∈ (univ : Finset (Finset V)).powersetCard k,
            (F.filter fun i => IsTouchingMatching (capGraph (S i)) M ∧
              IsTouchingMatching (capGraph (S i)) M').card ≤
      4 * (∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
        (F.filter fun i => IsTouchingMatching (capGraph (S i)) M).card) ^ 2) :
    F.card ≤ ∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
      (F.filter fun i => IsTouchingMatching (capGraph (S i)) M).card := by
  have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨0⟩
  have hk : 1 ≤ k := by omega
  rw [sum_card_filter_touching_eq F (fun i => capGraph (S i)) k] at hpos ⊢
  rw [sum_card_filter_touching_eq F (fun i => capGraph (S i)) k,
    sum_card_filter_touching_pair_eq F (fun i => capGraph (S i)) k] at h
  refine card_le_sum_of_card_mul_sum_sq_le F _ (by norm_num : 0 < 4) (fun i _ => ?_) hpos h
  by_cases hik : k ≤ connectedMatchingNumber (capGraph (S i))
  · right
    have h2 := card_le_two_mul_card_touching (fun t _ _ h => capGraph_adj_add_right t h) hk hik
    rw [hV] at h2
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2 * k by omega)
    calc 2 * k * 4 = 8 * k := by ring
      _ ≤ _ := h2
  · left
    exact card_filter_touching_eq_zero_iff.2 (not_le.1 hik)

open scoped Classical in
/-- A positive count with `4 |F| · pair count ≤ 7 count ^ 2` gives
`7 #{i ∈ F | cm (G i) < k} ≤ 3 |F|`. -/
theorem seven_mul_card_filter_lt_le_three_mul_card {V ι : Type} [Fintype V] (F : Finset ι)
    (G : ι → SimpleGraph V) {k : ℕ}
    (hpos : 0 < ∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
      (F.filter fun i => IsTouchingMatching (G i) M).card)
    (h : 4 * F.card * ∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
          ∑ M' ∈ (univ : Finset (Finset V)).powersetCard k,
            (F.filter fun i => IsTouchingMatching (G i) M ∧ IsTouchingMatching (G i) M').card ≤
      7 * (∑ M ∈ (univ : Finset (Finset V)).powersetCard k,
        (F.filter fun i => IsTouchingMatching (G i) M).card) ^ 2) :
    7 * (F.filter fun i => connectedMatchingNumber (G i) < k).card ≤ 3 * F.card := by
  have key : ∀ {a b c f p : ℕ}, c ^ 2 ≤ a * p → 0 < c → 4 * f * p ≤ 7 * c ^ 2 → a + b = f →
      7 * b ≤ 3 * f := by
    intro a b c f p hcs hc h hab
    have hc2 : 0 < c ^ 2 := pow_pos hc 2
    have hp : 0 < p := by
      rcases Nat.eq_zero_or_pos p with hp | hp
      · rw [hp, mul_zero] at hcs
        omega
      · exact hp
    have h4 : 4 * f * p ≤ 7 * a * p := by
      calc 4 * f * p ≤ 7 * c ^ 2 := h
        _ ≤ 7 * (a * p) := Nat.mul_le_mul_left _ hcs
        _ = 7 * a * p := by ring
    have h5 : 4 * f ≤ 7 * a := le_of_mul_le_mul_right h4 hp
    omega
  have hsplit := card_filter_add_card_filter_not (s := F)
    (fun i => k ≤ connectedMatchingNumber (G i))
  have hneg : (F.filter fun i => ¬ k ≤ connectedMatchingNumber (G i)) =
      F.filter fun i => connectedMatchingNumber (G i) < k :=
    filter_congr fun _ _ => not_le
  rw [hneg] at hsplit
  exact key (sq_count_le_card_filter_mul_pair_count F G k) hpos h hsplit

end HadwigerAndPlane
