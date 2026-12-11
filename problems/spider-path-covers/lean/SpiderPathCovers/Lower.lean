import SpiderPathCovers.Encode

/-!
# A quadratic lower bound on paths

The sum of the positions changes by one in a slide. On the path with `2 * m * k` vertices the sets
`{multiples of k} ∪ {1, …, m k}` and `{multiples of k} ∪ {m k + 1, …, 2 m k}` are joined by slides,
and their sums differ by `k * (k - 1) * m ^ 2`.
-/

set_option autoImplicit false

namespace SpiderPathCovers

open Finset SimpleGraph

variable {n k : ℕ}

/-- The token set on the path with positions `A`. -/
def pset (n : ℕ) (A : Finset ℕ) : Finset (Fin n) := univ.filter fun i => i.val + 1 ∈ A

theorem mem_pset {A : Finset ℕ} {i : Fin n} : i ∈ pset n A ↔ i.val + 1 ∈ A := by simp [pset]

/-- A vertex of the path as a vertex of a leg. -/
def asTip (i : Fin n) : Vertex (fun _ : Unit => n) := tip (L := fun _ : Unit => n) () i.val i.isLt

theorem asTip_injective : Function.Injective (asTip (n := n)) := fun _ _ h =>
  Fin.ext (congrArg depth h)

theorem pset_pvc {A : Finset ℕ} (hA : Valid n k A) :
    IsPVC (pathGraph n) k (pset n A) := by
  intro u v p hp hlen
  have hpath : IsPath (p.support.map asTip) := by
    refine ⟨hp.support_nodup.map asTip_injective, ?_⟩
    rw [List.isChain_map]
    refine p.isChain_adj_support.imp fun i j hij => ?_
    exact ⟨rfl, pathGraph_adj.mp hij⟩
  obtain ⟨a, s, hs, hmem⟩ := arm_path_interval hpath (by simp) (by
    intro hr
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hr
    cases hi)
  rw [List.length_map, Walk.length_support, hlen] at hs hmem
  obtain ⟨z, hz, h1, h2⟩ := cnt_lt_iff.mp (hA.2 s hs)
  have hzn := (mem_Icc.mp (hA.1 hz)).2
  obtain ⟨i, hi, he⟩ := List.mem_map.mp (hmem (z - 1) (by omega) (by omega) (by omega))
  have hi' : i.val = z - 1 := congrArg depth he
  refine ⟨i, hi, mem_pset.mpr ?_⟩
  rwa [hi', show z - 1 + 1 = z by omega]

theorem pset_route {m : ℕ} {A B : Finset ℕ} (h : Down n k m A B) :
    Route (pathGraph n) k m (pset n A) (pset n B) := by
  induction h with
  | nil hA => exact Route.nil (pset_pvc hA)
  | @cons m x A B hA hx hx1 hd ih =>
    have hxn := (mem_Icc.mp (hA.1 hx)).2
    refine Route.cons ⟨pset_pvc hA, pset_pvc hd.valid_left, ⟨x + 1, by omega⟩,
      ⟨x, by omega⟩, pathGraph_adj.mpr (Or.inr rfl), mem_pset.mpr hx,
      fun h => hx1 (mem_pset.mp h), ?_⟩ ih
    ext i
    rw [mem_pset, mem_insert, mem_erase, mem_insert, mem_erase, mem_pset]
    simp [Fin.ext_iff]

/-- Valid sets of the same size are joined by slides on the path. -/
theorem pset_reachable (hk : 2 ≤ k) {A B : Finset ℕ} (hA : Valid n k A) (hB : Valid n k B)
    (hc : A.card = B.card) : Reachable (pathGraph n) k (pset n A) (pset n B) := by
  obtain ⟨a, _, ha⟩ := down_packed hk hA
  obtain ⟨b, _, hb⟩ := down_packed hk hB
  rw [← hc] at hb
  exact ⟨_, (pset_route ha).append (pset_route hb).reverse⟩

/-- The sum of the positions. -/
def total (S : Finset (Fin n)) : ℕ := ∑ i ∈ S, (i.val + 1)

theorem slide_total {S T : Finset (Fin n)} (h : Slide (pathGraph n) k S T) :
    total T ≤ total S + 1 := by
  obtain ⟨_, _, u, v, huv, hu, hv, rfl⟩ := h
  have h1 := pathGraph_adj.mp huv
  unfold total
  rw [sum_insert (fun h => hv (mem_of_mem_erase h)), ← add_sum_erase S _ hu]
  omega

theorem route_total {l : ℕ} {S T : Finset (Fin n)} (h : Route (pathGraph n) k l S T) :
    total T ≤ total S + l := by
  induction h with
  | nil _ => simp
  | cons hs _ ih =>
    have := slide_total hs
    omega

theorem total_pset {A : Finset ℕ} (hA : A ⊆ Icc 1 n) : total (pset n A) = ∑ x ∈ A, x := by
  unfold total
  refine sum_nbij (fun i => i.val + 1) (fun i hi => mem_pset.mp hi) ?_ ?_ fun _ _ => rfl
  · intro i _ j _ hij
    exact Fin.ext (by simpa using hij)
  · intro x hx
    have := mem_Icc.mp (hA hx)
    refine ⟨⟨x - 1, by omega⟩, ?_, ?_⟩
    · rw [mem_coe, mem_pset]
      change x - 1 + 1 ∈ A
      rwa [show x - 1 + 1 = x by omega]
    · change x - 1 + 1 = x
      omega

/-! ### The family -/

/-- The multiples of `k`. -/
def mults (n k : ℕ) : Finset ℕ := (Icc 1 n).filter fun x => k ∣ x

/-- The positions `1, …, m k` that are not multiples of `k`. -/
def rest (k m : ℕ) : Finset ℕ := (Icc 1 (m * k)).filter fun x => ¬ k ∣ x

/-- The same positions moved by `m k`. -/
def restUp (k m : ℕ) : Finset ℕ := (rest k m).map (addRightEmbedding (m * k))

theorem mem_restUp {m x : ℕ} : x ∈ restUp k m ↔ ∃ y ∈ rest k m, y + m * k = x := by
  simp [restUp]

theorem disjoint_rest (n m : ℕ) : Disjoint (mults n k) (rest k m) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  exact (mem_filter.mp h2).2 (mem_filter.mp h1).2

theorem disjoint_restUp (n m : ℕ) : Disjoint (mults n k) (restUp k m) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  obtain ⟨y, hy, rfl⟩ := mem_restUp.mp h2
  refine (mem_filter.mp hy).2 ?_
  exact (Nat.dvd_add_left (Dvd.intro_left m rfl)).mp (mem_filter.mp h1).2

theorem valid_of_mults (hk : 1 ≤ k) {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hm : mults n k ⊆ A) :
    Valid n k A := by
  refine ⟨hA, fun s hs => cnt_lt_iff.mpr ⟨(s / k + 1) * k, hm ?_, ?_, ?_⟩⟩
  · have h1 := Nat.div_mul_le_self s k
    have h2 : (s / k + 1) * k = s / k * k + k := by ring
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, Dvd.intro_left _ rfl⟩
  · have h1 := Nat.div_add_mod' s k
    have h2 : (s / k + 1) * k = s / k * k + k := by ring
    have h3 := Nat.mod_lt s hk
    omega
  · have h1 := Nat.div_mul_le_self s k
    have h2 : (s / k + 1) * k = s / k * k + k := by ring
    omega

theorem card_rest (hk : 1 ≤ k) (m : ℕ) : (rest k m).card + m = m * k := by
  have h1 := card_filter_add_card_filter_not (s := Icc 1 (m * k)) (fun x => k ∣ x)
  have h2 := Nat.Ioc_filter_dvd_card_eq_div (m * k) k
  rw [Nat.mul_div_cancel _ hk] at h2
  have h3 : Icc 1 (m * k) = Ioc 0 (m * k) := by
    ext x
    simp [Nat.succ_le_iff]
  rw [← h3] at h2
  rw [h2, Nat.card_Icc] at h1
  unfold rest
  omega

/-- On the path with `2 m k` vertices some reachable pair needs `k (k - 1) m ^ 2` slides. -/
theorem mainLower : StatementLower := by
  intro k m hk hm
  have hk1 : 1 ≤ k := by omega
  have hn : 2 * m * k = m * k + m * k := by ring
  have hsub : mults (2 * m * k) k ∪ rest k m ⊆ Icc 1 (2 * m * k) := by
    refine union_subset (filter_subset _ _) fun x hx => ?_
    have := mem_Icc.mp (mem_filter.mp hx).1
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hsub' : mults (2 * m * k) k ∪ restUp k m ⊆ Icc 1 (2 * m * k) := by
    refine union_subset (filter_subset _ _) fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := mem_restUp.mp hx
    have := mem_Icc.mp (mem_filter.mp hy).1
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  refine ⟨pset _ (mults (2 * m * k) k ∪ rest k m), pset _ (mults (2 * m * k) k ∪ restUp k m),
    pset_reachable hk (valid_of_mults hk1 hsub subset_union_left)
      (valid_of_mults hk1 hsub' subset_union_left) ?_, fun l hl => ?_⟩
  · rw [card_union_of_disjoint (disjoint_rest _ _), card_union_of_disjoint (disjoint_restUp _ _),
      restUp, card_map]
  · have h := route_total hl
    rw [total_pset hsub, total_pset hsub', sum_union (disjoint_rest _ _),
      sum_union (disjoint_restUp _ _), restUp, sum_map] at h
    simp only [addRightEmbedding_apply, sum_add_distrib, sum_const, smul_eq_mul] at h
    have hc := card_rest hk1 m
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hr : (rest (j + 1) m).card = m * j := by
      have : m * (j + 1) = m * j + m := by ring
      omega
    rw [hr] at h
    have : (j + 1) * (j + 1 - 1) * m ^ 2 = m * j * (m * (j + 1)) := by
      rw [Nat.add_sub_cancel]
      ring
    omega

end SpiderPathCovers
