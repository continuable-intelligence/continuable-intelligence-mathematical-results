import TreePathCovers.Line
import TreePathCovers.Main

/-!
# A quadratic lower bound on paths, and the exponent

The sum of the positions changes by one in a slide. On the path with `2 * m * k` vertices the sets
`{multiples of k} ∪ {1, …, m k}` and `{multiples of k} ∪ {m k + 1, …, 2 m k}` are joined by slides,
and their sums differ by `k * (k - 1) * m ^ 2`. So no bound on trees has an exponent below two.
-/

set_option autoImplicit false

namespace TreePathCovers

open Finset SimpleGraph Line

/-! ### Routes -/

section Routes

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

theorem Slide.reverse {S T : Finset V} (h : Slide G k S T) : Slide G k T S := by
  obtain ⟨hS, hT, u, v, huv, hu, hv, rfl⟩ := h
  have hne : u ≠ v := by
    intro he
    exact hv (he ▸ hu)
  refine ⟨hT, hS, v, u, huv.symm, mem_insert_self _ _, ?_, ?_⟩
  · simp [hne]
  · rw [erase_insert (fun h => hv (mem_of_mem_erase h)), insert_erase hu]

theorem Route.append {n m : ℕ} {S T U : Finset V} (h : Route G k n S T) (h' : Route G k m T U) :
    Route G k (n + m) S U := by
  induction h with
  | nil _ => simpa using h'
  | @cons n S T X hs _ ih => simpa [Nat.add_right_comm] using Route.cons hs (ih h')

theorem Route.reverse {n : ℕ} {S T : Finset V} (h : Route G k n S T) : Route G k n T S := by
  induction h with
  | nil hS => exact Route.nil hS
  | cons hs _ ih => exact ih.append (Route.cons hs.reverse (Route.nil hs.1))

end Routes

/-! ### Paths -/

variable {n k : ℕ}

/-- The token set on the path with positions `A`. -/
def pset (n : ℕ) (A : Finset ℕ) : Finset (Fin n) := univ.filter fun i => i.val + 1 ∈ A

theorem mem_pset {A : Finset ℕ} {i : Fin n} : i ∈ pset n A ↔ i.val + 1 ∈ A := by simp [pset]

/-- A walk of the path graph meets every position between two positions of its support. -/
theorem walk_between {u v : Fin n} (p : (pathGraph n).Walk u v) {a b x : Fin n}
    (ha : a ∈ p.support) (hb : b ∈ p.support) (hax : a ≤ x) (hxb : x ≤ b) : x ∈ p.support := by
  induction p generalizing a b with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at ha hb ⊢
    subst ha hb
    exact le_antisymm hxb hax
  | @cons u w v h p ih =>
    have h1 := pathGraph_adj.mp h
    have hw : w ∈ p.support := p.start_mem_support
    simp only [Walk.support_cons, List.mem_cons] at ha hb ⊢
    by_cases hx : x = u
    · exact Or.inl hx
    have hx' : x.val ≠ u.val := fun e => hx (Fin.ext e)
    rw [Fin.le_def] at hax hxb
    refine Or.inr ?_
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · omega
    · exact ih hw hb (Fin.le_def.mpr (by omega)) (Fin.le_def.mpr hxb)
    · exact ih ha hw (Fin.le_def.mpr hax) (Fin.le_def.mpr (by omega))
    · exact ih ha hb (Fin.le_def.mpr hax) (Fin.le_def.mpr hxb)

theorem pset_pvc {A : Finset ℕ} (hA : Valid n k A) : IsPVC (pathGraph n) k (pset n A) := by
  intro u v p hp hlen
  have hne : p.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr p.start_mem_support⟩
  set a := p.support.toFinset.min' hne with ha
  set b := p.support.toFinset.max' hne with hb
  have ham : a ∈ p.support := List.mem_toFinset.mp (min'_mem _ hne)
  have hbm : b ∈ p.support := List.mem_toFinset.mp (max'_mem _ hne)
  have hcard : p.support.toFinset.card = k := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen]
  have hsub : p.support.toFinset ⊆ Icc a b := fun x hx =>
    mem_Icc.mpr ⟨min'_le _ _ hx, le_max' _ _ hx⟩
  have h1 := card_le_card hsub
  rw [hcard, Fin.card_Icc] at h1
  have hbn := b.isLt
  have hab : a.val ≤ b.val := Fin.le_def.mp (min'_le _ _ (List.mem_toFinset.mpr hbm))
  obtain ⟨z, hz, hz1, hz2⟩ := cnt_lt_iff.mp (hA.2 a.val (by omega))
  refine ⟨⟨z - 1, by omega⟩, walk_between p ham hbm (Fin.le_def.mpr ?_) (Fin.le_def.mpr ?_),
    mem_pset.mpr ?_⟩
  · simp only
    omega
  · simp only
    omega
  · simpa [show z - 1 + 1 = z by omega] using hz

theorem Line.Down.valid_left {L m : ℕ} {B C : Finset ℕ} (h : Down L k m B C) : Valid L k B := by
  cases h with
  | nil h => exact h
  | cons h _ _ _ => exact h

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
theorem path_lower (k m : ℕ) (hk : 2 ≤ k) : ∃ X Y : Finset (Fin (2 * m * k)),
    Reachable (pathGraph (2 * m * k)) k X Y ∧
      ∀ l, Route (pathGraph (2 * m * k)) k l X Y → k * (k - 1) * m ^ 2 ≤ l := by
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

theorem pathGraph_isTree (n : ℕ) : (pathGraph (n + 1)).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨pathGraph_connected n, ?_⟩
  have h1 := (pathGraph_connected n).card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card (pathGraph (n + 1)).edgeSet ≤ n := by
    have hsub : (pathGraph (n + 1)).edgeSet ⊆
        Set.range fun i : Fin n => s(i.castSucc, i.succ) := by
      intro e
      induction e with
      | h u v =>
        intro h
        rw [mem_edgeSet, pathGraph_adj] at h
        rcases h with h | h
        · exact ⟨⟨u.val, by omega⟩, by simp [Fin.ext_iff]; omega⟩
        · exact ⟨⟨v.val, by omega⟩, by simp [Fin.ext_iff]; omega⟩
    calc Nat.card (pathGraph (n + 1)).edgeSet
        ≤ Nat.card (Set.range fun i : Fin n => s(i.castSucc, i.succ)) :=
          Nat.card_mono (Set.finite_range _) hsub
      _ ≤ Nat.card (Fin n) :=
          Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
      _ = n := by simp
  simp only [Nat.card_eq_fintype_card (α := Fin (n + 1)), Fintype.card_fin] at h1 ⊢
  omega

/-- The path with `n = 2 * m * k` vertices is a tree in which every sequence of slides between
some two reachable `k`-PVCs has length at least `n ^ 2 / 8`. -/
theorem path_lower_order (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    (pathGraph (2 * m * k)).IsTree ∧ ∃ X Y : Finset (Fin (2 * m * k)),
      Reachable (pathGraph (2 * m * k)) k X Y ∧
        ∀ l, Route (pathGraph (2 * m * k)) k l X Y → (2 * m * k) ^ 2 ≤ 8 * l := by
  obtain ⟨j, hj⟩ : ∃ j, 2 * m * k = j + 1 :=
    ⟨2 * m * k - 1, by have : 0 < 2 * m * k := by positivity
                       omega⟩
  refine ⟨by rw [hj]; exact pathGraph_isTree j, ?_⟩
  obtain ⟨X, Y, hr, hl⟩ := path_lower k m hk
  refine ⟨X, Y, hr, fun l h => ?_⟩
  have h1 := hl l h
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
  rw [show i + 2 - 1 = i + 1 by omega] at h1
  nlinarith [Nat.zero_le (i * (i + 2) * m ^ 2)]

/-- For a fixed `k ≥ 2` no bound `C * n ^ e` with `e < 2` holds on the paths with `n = 2 * m * k`
vertices. -/
theorem exponent (k : ℕ) (hk : 2 ≤ k) (C e : ℝ) (he : e < 2) :
    ¬ ∀ m : ℕ, 1 ≤ m → ∀ X Y : Finset (Fin (2 * m * k)),
      Reachable (pathGraph (2 * m * k)) k X Y → ∃ l : ℕ, (l : ℝ) ≤ C * ((2 * m * k : ℕ) : ℝ) ^ e ∧
        Route (pathGraph (2 * m * k)) k l X Y := by
  intro H
  have hlim : Filter.Tendsto (fun x : ℝ => x ^ (2 - e)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by linarith)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (hlim.eventually_gt_atTop (8 * C))
  obtain ⟨m, hm⟩ := exists_nat_ge (max B 1)
  have hm1 : (1 : ℝ) ≤ m := le_trans (le_max_right _ _) hm
  have hm1' : 1 ≤ m := by exact_mod_cast hm1
  obtain ⟨_, X, Y, hr, hl⟩ := path_lower_order k m hk hm1'
  obtain ⟨l, hle, hR⟩ := H m hm1' X Y hr
  have h8 : (((2 * m * k : ℕ) : ℝ)) ^ 2 ≤ 8 * l := by exact_mod_cast hl l hR
  set n : ℝ := ((2 * m * k : ℕ) : ℝ) with hn
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hnm : (m : ℝ) ≤ n := by
    rw [hn]; push_cast; nlinarith
  have hnpos : 0 < n := by linarith
  have hb := hB n (le_trans (le_trans (le_max_left _ _) hm) hnm)
  have hsplit : n ^ (2:ℕ) = n ^ (2 - e) * n ^ e := by
    rw [← Real.rpow_add hnpos]; norm_num
  have hpe : 0 < n ^ e := Real.rpow_pos_of_pos hnpos e
  nlinarith [mul_lt_mul_of_pos_right hb hpe]

end TreePathCovers
