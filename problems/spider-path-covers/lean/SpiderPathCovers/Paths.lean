import SpiderPathCovers.Lower

/-!
# Paths are spiders

A path has no vertex of degree three, so it is a spider, and the lower bound on paths is a lower
bound on spiders: for every `k ≥ 2` some spiders on `n = 2 * m * k` vertices need at least
`n ^ 2 / 8` slides.
-/

set_option autoImplicit false

namespace SpiderPathCovers

open Finset SimpleGraph

instance pathGraphDecidableAdj (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun _ _ => decidable_of_iff _ pathGraph_adj.symm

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

/-- A path with at least one vertex is a spider. -/
theorem path_spider (n : ℕ) : IsSpider (pathGraph (n + 1)) := by
  refine ⟨pathGraph_isTree n, fun u v hu _ => ?_⟩
  exfalso
  have : (pathGraph (n + 1)).neighborFinset u ⊆
      (univ.filter fun w : Fin (n + 1) => w.val = u.val + 1) ∪
      (univ.filter fun w : Fin (n + 1) => w.val + 1 = u.val) := by
    intro w hw
    rw [mem_neighborFinset, pathGraph_adj] at hw
    simp only [mem_union, mem_filter, mem_univ, true_and]
    omega
  have h := (card_le_card this).trans (card_union_le _ _)
  have a : (univ.filter fun w : Fin (n + 1) => w.val = u.val + 1).card ≤ 1 :=
    card_le_one.mpr fun x hx y hy => Fin.ext (by simp at hx hy; omega)
  have b : (univ.filter fun w : Fin (n + 1) => w.val + 1 = u.val).card ≤ 1 :=
    card_le_one.mpr fun x hx y hy => Fin.ext (by simp at hx hy; omega)
  rw [card_neighborFinset_eq_degree] at h
  omega

/-- The path with `n = 2 * m * k` vertices is a spider in which every sequence of slides between
some two reachable `k`-PVCs has length at least `n ^ 2 / 8`. -/
theorem spider_lower (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    IsSpider (pathGraph (2 * m * k)) ∧ ∃ X Y : Finset (Fin (2 * m * k)),
      Reachable (pathGraph (2 * m * k)) k X Y ∧
        ∀ l, Route (pathGraph (2 * m * k)) k l X Y → (2 * m * k) ^ 2 ≤ 8 * l := by
  obtain ⟨j, hj⟩ : ∃ j, 2 * m * k = j + 1 :=
    ⟨2 * m * k - 1, by have : 0 < 2 * m * k := by positivity
                       omega⟩
  refine ⟨by rw [hj]; exact path_spider j, ?_⟩
  obtain ⟨X, Y, hr, hl⟩ := mainLower k m hk hm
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
  obtain ⟨_, X, Y, hr, hl⟩ := spider_lower k m hk hm1'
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

end SpiderPathCovers
