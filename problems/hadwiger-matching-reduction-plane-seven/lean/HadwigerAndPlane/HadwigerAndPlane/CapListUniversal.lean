import HadwigerAndPlane.CapGraph
import HadwigerAndPlane.TouchingDomination

set_option autoImplicit false

/-!
# Every graph with independence number two is the list graph of a cap

For a `ZMod 2`-module `W`, a cap `S ⊆ W` and a list `o : Fin m → W`, the position graph
`(capGraph S).comap o` joins positions `p, q` iff `o p ≠ o q` and `o p + o q ∉ S`.

* `indicatorVec A`: the indicator vector of a finset `A` of coordinates of `(ZMod 2)ⁿ`;
  `indicatorVec_injective`, and `mem_iff_of_indicatorVec_add` (if `1_A + 1_B = 1_C`, then
  `i ∈ C` iff exactly one of `i ∈ A`, `i ∈ B` holds).
* `nonEdgeCap G`: the vectors `e_a + e_b` over the pairs `{a, b}` of distinct non-adjacent
  vertices of `G`. `cap_nonEdgeCap`: if `α(G) ≤ 2` it is a cap, since `1_A + 1_B = 1_C` for
  three such pairs forces `A = {u, v}`, `B = {u, w}`, `C = {v, w}`, an independent triple.
* `comap_capGraph_nonEdgeCap`: the position graph of the basis list `p ↦ e_p` is `G`.
* `indepNum_comap_capGraph_le_two`: the position graph of an injective list in a cap has
  independence number at most two.
* `exists_graph_iff_exists_cap_list`: a graph on `Fin m` with `α ≤ 2` and `8 cm + 4 < m`
  exists iff a cap of `(ZMod 2)^m` and an injective list of `m` points have a position graph
  with `8 cm + 4 < m`; `not_hadwigerFromSeven_of_cap_list` refutes `HadwigerFromSeven` from
  the list form. The full cap graph `capGraph S` is the case of a bijective list.
-/

namespace HadwigerAndPlane

open Finset

section Indicator

variable {n : ℕ}

/-- The indicator vector of a finset of coordinates. -/
def indicatorVec (A : Finset (Fin n)) : Fin n → ZMod 2 := fun i => if i ∈ A then 1 else 0

/-- Distinct finsets have distinct indicator vectors. -/
theorem indicatorVec_injective : Function.Injective (indicatorVec (n := n)) := by
  intro A B h
  ext i
  have hi := congrFun h i
  simp only [indicatorVec] at hi
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp_all

/-- If `1_A + 1_B = 1_C`, then `i ∈ C` iff exactly one of `i ∈ A`, `i ∈ B` holds. -/
theorem mem_iff_of_indicatorVec_add {A B C : Finset (Fin n)}
    (h : indicatorVec A + indicatorVec B = indicatorVec C) (i : Fin n) :
    i ∈ C ↔ (i ∈ A ↔ i ∉ B) := by
  have hi := congrFun h i
  have c2 : (1 : ZMod 2) + 1 = 0 := rfl
  simp only [Pi.add_apply, indicatorVec] at hi
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> by_cases hC : i ∈ C <;> simp_all

/-- `e_p + e_q = 1_{p, q}` for `p ≠ q`. -/
theorem indicatorVec_singleton_add {p q : Fin n} (hpq : p ≠ q) :
    indicatorVec {p} + indicatorVec {q} = indicatorVec ({p, q} : Finset (Fin n)) := by
  funext i
  simp only [Pi.add_apply, indicatorVec, mem_singleton, mem_insert]
  by_cases hp : i = p <;> by_cases hq : i = q <;> simp_all

/-- The basis list `p ↦ e_p` is injective. -/
theorem indicatorVec_singleton_injective :
    Function.Injective fun p : Fin n => indicatorVec ({p} : Finset (Fin n)) :=
  fun _ _ h => singleton_injective (indicatorVec_injective h)

end Indicator

section NonEdge

variable {n : ℕ} (G : SimpleGraph (Fin n))

open scoped Classical in
/-- The vectors `e_a + e_b` over the pairs of distinct non-adjacent vertices of `G`. -/
noncomputable def nonEdgeCap : Finset (Fin n → ZMod 2) :=
  univ.filter fun x => ∃ A : Finset (Fin n), A.card = 2 ∧
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ G.Adj a b) ∧ indicatorVec A = x

theorem mem_nonEdgeCap {x : Fin n → ZMod 2} : x ∈ nonEdgeCap G ↔ ∃ A : Finset (Fin n),
    A.card = 2 ∧ (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ G.Adj a b) ∧ indicatorVec A = x := by
  unfold nonEdgeCap
  simp only [mem_filter, mem_univ, true_and]

variable {G}

/-- If `α(G) ≤ 2`, the vectors `e_a + e_b` over the non-adjacent pairs form a cap. -/
theorem cap_nonEdgeCap (hα : G.indepNum ≤ 2) :
    ∀ x ∈ nonEdgeCap G, ∀ y ∈ nonEdgeCap G, x + y ∉ nonEdgeCap G := by
  intro x hx y hy hxy
  obtain ⟨A, hA2, hAn, rfl⟩ := (mem_nonEdgeCap G).1 hx
  obtain ⟨B, hB2, hBn, rfl⟩ := (mem_nonEdgeCap G).1 hy
  obtain ⟨C, hC2, hCn, hC⟩ := (mem_nonEdgeCap G).1 hxy
  have hmem := mem_iff_of_indicatorVec_add hC.symm
  have hu : ∃ u ∈ A, u ∈ B := by
    by_contra h
    push Not at h
    have hsub : A ∪ B ⊆ C := by
      intro i hi
      rcases mem_union.1 hi with hiA | hiB
      · exact (hmem i).2 ⟨fun _ => h i hiA, fun _ => hiA⟩
      · exact (hmem i).2 ⟨fun hiA => h i hiA, fun hnB => absurd hiB hnB⟩
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint (disjoint_left.2 fun u hu => h u hu), hA2, hB2, hC2] at hcard
    omega
  have hCne : C.Nonempty := card_pos.1 (by rw [hC2]; norm_num)
  have hv : ∃ v ∈ A, v ∉ B := by
    by_contra h
    push Not at h
    have hAB : A = B := eq_of_subset_of_card_le (fun i hi => h i hi) (by rw [hA2, hB2])
    obtain ⟨c, hc⟩ := hCne
    have hc' := (hmem c).1 hc
    rw [hAB] at hc'
    by_cases hcB : c ∈ B
    · exact hc'.1 hcB hcB
    · exact hcB (hc'.2 hcB)
  have hw : ∃ w ∈ B, w ∉ A := by
    by_contra h
    push Not at h
    have hBA : B = A := eq_of_subset_of_card_le (fun i hi => h i hi) (by rw [hA2, hB2])
    obtain ⟨c, hc⟩ := hCne
    have hc' := (hmem c).1 hc
    rw [hBA] at hc'
    by_cases hcA : c ∈ A
    · exact hc'.1 hcA hcA
    · exact hcA (hc'.2 hcA)
  obtain ⟨u, huA, huB⟩ := hu
  obtain ⟨v, hvA, hvB⟩ := hv
  obtain ⟨w, hwB, hwA⟩ := hw
  have hvC : v ∈ C := (hmem v).2 ⟨fun _ => hvB, fun _ => hvA⟩
  have hwC : w ∈ C := (hmem w).2 ⟨fun h => absurd h hwA, fun h => absurd hwB h⟩
  have huv : u ≠ v := fun h => hvB (h ▸ huB)
  have huw : u ≠ w := fun h => hwA (h ▸ huA)
  have hvw : v ≠ w := fun h => hwA (h ▸ hvA)
  refine (indepNum_le_two_iff_cliqueFree_compl G).1 hα {u, v, w} ?_
  rw [SimpleGraph.is3Clique_triple_iff]
  simp only [SimpleGraph.compl_adj]
  exact ⟨⟨huv, hAn u huA v hvA huv⟩, ⟨huw, hBn u huB w hwB huw⟩, ⟨hvw, hCn v hvC w hwC hvw⟩⟩

/-- The basis vectors `e_p`, `e_q` are adjacent in `capGraph (nonEdgeCap G)` iff `p`, `q` are
adjacent in `G`. -/
theorem capGraph_nonEdgeCap_adj_iff (p q : Fin n) :
    (capGraph (nonEdgeCap G)).Adj (indicatorVec {p}) (indicatorVec {q}) ↔ G.Adj p q := by
  rw [capGraph_adj]
  constructor
  · rintro ⟨hne, hnot⟩
    have hpq : p ≠ q := fun h => hne (by rw [h])
    by_contra hadj
    refine hnot ?_
    rw [indicatorVec_singleton_add hpq, mem_nonEdgeCap]
    refine ⟨{p, q}, card_pair hpq, ?_, rfl⟩
    intro a ha b hb hab
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hadj
    · exact fun h => hadj h.symm
    · exact absurd rfl hab
  · intro hadj
    have hpq : p ≠ q := G.ne_of_adj hadj
    refine ⟨fun h => hpq (singleton_injective (indicatorVec_injective h)), ?_⟩
    rw [indicatorVec_singleton_add hpq, mem_nonEdgeCap]
    rintro ⟨A, -, hAn, hA⟩
    have hA' := indicatorVec_injective hA
    subst hA'
    exact hAn p (by simp) q (by simp) hpq hadj

/-- The position graph of the basis list `p ↦ e_p` in `nonEdgeCap G` is `G`. -/
theorem comap_capGraph_nonEdgeCap :
    (capGraph (nonEdgeCap G)).comap (fun p => indicatorVec ({p} : Finset (Fin n))) = G := by
  ext p q
  rw [SimpleGraph.comap_adj]
  exact capGraph_nonEdgeCap_adj_iff p q

end NonEdge

section List

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

/-- The position graph of an injective list in a cap has independence number at most two. -/
theorem indepNum_comap_capGraph_le_two {m : ℕ} {S : Finset W}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {o : Fin m → W} (ho : Function.Injective o) :
    ((capGraph S).comap o).indepNum ≤ 2 := by
  rw [indepNum_le_two_iff_cliqueFree_compl]
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.1 hs
  have key : ∀ {x y : Fin m}, ((capGraph S).comap o)ᶜ.Adj x y → o x + o y ∈ S := by
    intro x y h
    rw [SimpleGraph.compl_adj, SimpleGraph.comap_adj, capGraph_adj] at h
    by_contra hxy
    exact h.2 ⟨fun he => h.1 (ho he), hxy⟩
  have hsum : (o a + o b) + (o b + o c) = o a + o c := by
    calc (o a + o b) + (o b + o c) = o a + (o b + o b) + o c := by abel
      _ = o a + o c := by rw [add_self_zmod_two, add_zero]
  exact hS _ (key hab) _ (key hbc) (by rw [hsum]; exact key hac)

/-- A graph on `m` vertices with `α ≤ 2` and `8 cm + 4 < m` exists iff a cap of `(ZMod 2)^m`
and an injective list of `m` points have a position graph with `8 cm + 4 < m`. -/
theorem exists_graph_iff_exists_cap_list (m : ℕ) :
    (∃ G : SimpleGraph (Fin m), G.indepNum ≤ 2 ∧ 8 * connectedMatchingNumber G + 4 < m) ↔
      ∃ S : Finset (Fin m → ZMod 2), (∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) ∧
        ∃ o : Fin m → (Fin m → ZMod 2), Function.Injective o ∧
          8 * connectedMatchingNumber ((capGraph S).comap o) + 4 < m := by
  constructor
  · rintro ⟨G, hα, hcm⟩
    refine ⟨nonEdgeCap G, cap_nonEdgeCap hα, fun p => indicatorVec {p},
      indicatorVec_singleton_injective, ?_⟩
    rw [comap_capGraph_nonEdgeCap]
    exact hcm
  · rintro ⟨S, hS, o, ho, hcm⟩
    exact ⟨_, indepNum_comap_capGraph_le_two hS ho, hcm⟩

/-- A cap, an injective list of `m` of its points and `8 cm + 4 < m` for the position graph
refute `HadwigerFromSeven`. -/
theorem not_hadwigerFromSeven_of_cap_list {m : ℕ} {S : Finset W}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {o : Fin m → W} (ho : Function.Injective o)
    (hcm : 8 * connectedMatchingNumber ((capGraph S).comap o) + 4 < m) :
    ¬ HadwigerFromSeven :=
  not_hadwigerFromSeven_of_cm _ (indepNum_comap_capGraph_le_two hS ho) hcm

end List

end HadwigerAndPlane
