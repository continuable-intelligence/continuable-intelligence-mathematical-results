import LaplacianSignedForts.ZeroForcing

set_option autoImplicit false

/-!
# The layer graphs

In the layer graph with `k + 1 ≥ 2` layers one layer controls the weighted Laplacian for all
positive weights and two leaders never do; the zero forcing number is `k + 3`.
-/

namespace LaplacianSignedForts

variable {k : ℕ}

theorem layerGraph_adj {p q : Fin (k + 1) × Fin 3} :
    (layerGraph k).Adj p q ↔ p.2 ≠ q.2 ∧ (p.1 : ℕ) ≤ q.1 + 1 ∧ (q.1 : ℕ) ≤ p.1 + 1 := Iff.rfl

/-- The two further residues. -/
theorem fin_three (c : Fin 3) : c ≠ c + 1 ∧ c ≠ c + 2 ∧ c + 1 ≠ c + 2 := by
  revert c
  decide

/-- Every residue other than `c` has a third one beside it. -/
theorem fin_three_third (c : Fin 3) (hc : c ≠ 0) :
    ∃ d : Fin 3, d ≠ 0 ∧ d ≠ c ∧ ∀ e, e ≠ d → e = 0 ∨ e = c := by
  revert c
  decide

/-- A sign vector on a triangle in which the two vertices beside each vertex are both zero or have
opposite signs is zero. -/
theorem sign_triangle (f : Fin 3 → SignType)
    (hf : ∀ c, (∀ d, c ≠ d → f d = 0) ∨ ((∃ d, c ≠ d ∧ f d = 1) ∧ ∃ d, c ≠ d ∧ f d = -1)) :
    ∀ c, f c = 0 := by
  revert f
  decide

/-- A layer next to a given one. -/
theorem exists_next_layer (hk : 1 ≤ k) (i : Fin (k + 1)) :
    ∃ j : Fin (k + 1), j ≠ i ∧ (i : ℕ) ≤ j + 1 ∧ (j : ℕ) ≤ i + 1 := by
  by_cases hi : (i : ℕ) = 0
  · refine ⟨⟨1, by omega⟩, fun h => ?_, by simp [hi], by simp⟩
    have := congrArg Fin.val h
    simp only at this
    omega
  · refine ⟨⟨i - 1, by omega⟩, fun h => ?_, ?_, ?_⟩
    · have := congrArg Fin.val h
      simp only at this
      omega
    · simp only
      omega
    · simp only
      omega

theorem layerGraph_connected : (layerGraph k).Connected := by
  have hlayer : ∀ (i : Fin (k + 1)) (c d : Fin 3), (layerGraph k).Reachable (i, c) (i, d) := by
    intro i c d
    by_cases h : c = d
    · rw [h]
    · exact SimpleGraph.Adj.reachable (layerGraph_adj.2 ⟨h, by simp, by simp⟩)
  have hzero : ∀ (n : ℕ) (hn : n < k + 1) (c : Fin 3),
      (layerGraph k).Reachable (⟨n, hn⟩, c) (0, 0) := by
    intro n
    induction n with
    | zero => exact fun _ c => hlayer 0 c 0
    | succ n ih =>
      intro hn c
      refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) (ih (by omega) (c + 1))
      exact layerGraph_adj.2 ⟨(fin_three c).1, by simp, by simp; omega⟩
  have : Nonempty (Fin (k + 1) × Fin 3) := ⟨(0, 0)⟩
  exact ⟨fun p q => (hzero p.1 p.1.2 p.2).trans (hzero q.1 q.1.2 q.2).symm⟩

/-- The first layer meets every signed fort of the layer graph. -/
theorem layer_meets_signedFort {σ : Fin (k + 1) × Fin 3 → SignType}
    (hσ : IsSignedFort (layerGraph k) σ) : ∃ c, σ (0, c) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have key : ∀ n : ℕ, ∀ p : Fin (k + 1) × Fin 3, (p.1 : ℕ) ≤ n → σ p = 0 := by
    intro n
    induction n with
    | zero =>
      intro p hp
      have h0 : p.1 = 0 := Fin.ext (by simpa using hp)
      have := hcon p.2
      rwa [← h0] at this
    | succ n ih =>
      intro p hp
      by_cases hlt : (p.1 : ℕ) ≤ n
      · exact ih p hlt
      have hpn : (p.1 : ℕ) = n + 1 := by omega
      have hn : n < k + 1 := by omega
      refine sign_triangle (fun c => σ (p.1, c)) (fun c => ?_) p.2
      -- a neighbour of `(n, c)` of nonzero sign lies in the layer of `p`
      have hnext : ∀ q, (layerGraph k).Adj (⟨n, hn⟩, c) q → σ q ≠ 0 → c ≠ q.2 ∧ q = (p.1, q.2) := by
        intro q hq hne
        obtain ⟨h1, -, h3⟩ := layerGraph_adj.1 hq
        have h4 : ¬ (q.1 : ℕ) ≤ n := fun h => hne (ih q h)
        refine ⟨h1, Prod.ext (Fin.ext ?_) rfl⟩
        simp only at h3
        change (q.1 : ℕ) = p.1
        omega
      rcases hσ.2 (⟨n, hn⟩, c) (ih _ le_rfl) with h | ⟨⟨a, ha, ha1⟩, b, hb, hb1⟩
      · refine Or.inl fun d hd => h _ (layerGraph_adj.2 ⟨hd, ?_, ?_⟩)
        · simp only
          omega
        · simp only
          omega
      · obtain ⟨h1, h2⟩ := hnext a ha (by simp [ha1])
        obtain ⟨h3, h4⟩ := hnext b hb (by simp [hb1])
        exact Or.inr ⟨⟨a.2, h1, h2 ▸ ha1⟩, b.2, h3, h4 ▸ hb1⟩
  exact hσ.1 (funext fun p => key p.1 p le_rfl)

/-- The first layer controls the weighted Laplacian of the layer graph for all positive weights. -/
theorem layer_controlsAllWeights :
    ControlsAllWeights (layerGraph k) ({0} ×ˢ Finset.univ) := by
  refine (main _ _ _).2 fun σ hσ => ?_
  obtain ⟨c, hc⟩ := layer_meets_signedFort hσ
  exact ⟨(0, c), by simp, hc⟩

theorem layerGraph_two_neighbours (hk : 1 ≤ k) (s t : Fin (k + 1) × Fin 3) :
    ∃ a a', a ≠ a' ∧ a ≠ t ∧ a' ≠ t ∧ (layerGraph k).Adj s a ∧ (layerGraph k).Adj s a' := by
  obtain ⟨j, hj, h1, h2⟩ := exists_next_layer hk s.1
  obtain ⟨c1, c2, c3⟩ := fin_three s.2
  have e1 : (layerGraph k).Adj s (s.1, s.2 + 1) := layerGraph_adj.2 ⟨c1, by simp, by simp⟩
  have e2 : (layerGraph k).Adj s (s.1, s.2 + 2) := layerGraph_adj.2 ⟨c2, by simp, by simp⟩
  have e3 : (layerGraph k).Adj s (j, s.2 + 1) := layerGraph_adj.2 ⟨c1, h1, h2⟩
  have n12 : (s.1, s.2 + 1) ≠ (s.1, s.2 + 2) := fun h => c3 (congrArg Prod.snd h)
  have n13 : (s.1, s.2 + 1) ≠ (j, s.2 + 1) := fun h => hj (congrArg Prod.fst h).symm
  have n23 : (s.1, s.2 + 2) ≠ (j, s.2 + 1) := fun h => hj (congrArg Prod.fst h).symm
  by_cases ht1 : (s.1, s.2 + 1) = t
  · exact ⟨_, _, n23, ht1 ▸ n12.symm, ht1 ▸ n13.symm, e2, e3⟩
  by_cases ht2 : (s.1, s.2 + 2) = t
  · exact ⟨_, _, n13, ht1, ht2 ▸ n23.symm, e1, e3⟩
  exact ⟨_, _, n12, ht1, ht2, e1, e2⟩

/-- A zero forcing set has a vertex in every layer. -/
theorem IsZeroForcing.exists_mem_layer {Z : Finset (Fin (k + 1) × Fin 3)}
    (hZ : IsZeroForcing (layerGraph k) Z) (i : Fin (k + 1)) : ∃ z ∈ Z, z.1 = i := by
  refine hZ.exists_mem (F := {p | p.1 = i}) ⟨(i, 0), rfl⟩ fun v hv u hu hadj => ?_
  obtain ⟨h1, h2, h3⟩ := layerGraph_adj.1 hadj
  have hthird : ∀ a b : Fin 3, a ≠ b → ∃ d, d ≠ b ∧ a ≠ d := by decide
  obtain ⟨d, hd, hd'⟩ := hthird _ _ h1
  have hui : u.1 = i := hu
  exact ⟨(u.1, d), hui, fun h => hd (congrArg Prod.snd h), layerGraph_adj.2 ⟨hd', h2, h3⟩⟩

/-- Every zero forcing set of the layer graph has at least `k + 3` vertices. -/
theorem IsZeroForcing.le_card (hk : 1 ≤ k) {Z : Finset (Fin (k + 1) × Fin 3)}
    (hZ : IsZeroForcing (layerGraph k) Z) : k + 3 ≤ Z.card := by
  classical
  by_cases hall : ∀ x, x ∈ Z
  · rw [Finset.eq_univ_of_forall hall, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    omega
  push Not at hall
  obtain ⟨x, hx⟩ := hall
  obtain ⟨v, hv, u, hu, hadj, hrest⟩ := hZ.exists_first_force hx
  have hsum : Z.card = ∑ i, (Z.filter fun p => p.1 = i).card :=
    Finset.card_eq_sum_card_fiberwise fun p _ => Finset.mem_coe.2 (Finset.mem_univ p.1)
  have hone : ∀ i, 1 ≤ (Z.filter fun p => p.1 = i).card := fun i => by
    obtain ⟨z, hz, hzi⟩ := hZ.exists_mem_layer i
    exact Finset.card_pos.2 ⟨z, Finset.mem_filter.2 ⟨hz, hzi⟩⟩
  have hmany : ∀ (i : Fin (k + 1)) (T : Finset (Fin 3)), (∀ c ∈ T, (i, c) ∈ Z) →
      T.card ≤ (Z.filter fun p => p.1 = i).card := fun i T hT => by
    have hcard : ({i} ×ˢ T : Finset (Fin (k + 1) × Fin 3)).card = T.card := by simp
    rw [← hcard]
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    have h3 : p.1 = i := Finset.mem_singleton.1 h1
    refine Finset.mem_filter.2 ⟨?_, h3⟩
    have := hT p.2 h2
    rwa [← h3] at this
  obtain ⟨hvu, -, -⟩ := layerGraph_adj.1 hadj
  -- the neighbours of `v` in a layer near `v`, except `u`, belong to `Z`
  have hnear : ∀ (j : Fin (k + 1)) (c : Fin 3), (v.1 : ℕ) ≤ j + 1 → (j : ℕ) ≤ v.1 + 1 →
      v.2 ≠ c → (j, c) ≠ u → (j, c) ∈ Z := fun j c h1 h2 h3 h4 =>
    hrest _ (layerGraph_adj.2 ⟨h3, h1, h2⟩) h4
  rw [hsum]
  by_cases huv : u.1 = v.1
  · obtain ⟨j, hj, h1, h2⟩ := exists_next_layer hk v.1
    have hv2 : 2 ≤ (Z.filter fun p => p.1 = v.1).card := by
      refine le_trans ?_ (hmany v.1 (Finset.univ.erase u.2) fun c hc => ?_)
      · simp
      · by_cases hcv : v.2 = c
        · rw [← hcv]
          exact hv
        · exact hnear v.1 c (by omega) (by omega) hcv
            fun h => (Finset.ne_of_mem_erase hc) (congrArg Prod.snd h)
    have hj2 : 2 ≤ (Z.filter fun p => p.1 = j).card := by
      refine le_trans ?_ (hmany j (Finset.univ.erase v.2) fun c hc => ?_)
      · simp
      · exact hnear j c h1 h2 (Finset.ne_of_mem_erase hc).symm
          fun h => hj ((congrArg Prod.fst h).trans huv)
    have hle : ∑ i, (1 + (if i = v.1 then 1 else 0) + (if i = j then 1 else 0)) ≤
        ∑ i, (Z.filter fun p => p.1 = i).card := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h3 : i = v.1
      · have h4 : i ≠ j := fun h => hj (h.symm.trans h3)
        rw [if_pos h3, if_neg h4, h3]
        exact hv2
      · by_cases h4 : i = j
        · rw [if_neg h3, if_pos h4, h4]
          exact hj2
        · rw [if_neg h3, if_neg h4]
          exact hone i
    refine le_trans (le_of_eq ?_) hle
    simp [Finset.sum_add_distrib]
  · have hv3 : 3 ≤ (Z.filter fun p => p.1 = v.1).card := by
      refine le_trans ?_ (hmany v.1 Finset.univ fun c _ => ?_)
      · simp
      · by_cases hcv : v.2 = c
        · rw [← hcv]
          exact hv
        · exact hnear v.1 c (by omega) (by omega) hcv
            fun h => huv (congrArg Prod.fst h).symm
    have hle : ∑ i, (1 + (if i = v.1 then 2 else 0)) ≤
        ∑ i, (Z.filter fun p => p.1 = i).card := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h3 : i = v.1
      · rw [if_pos h3, h3]
        exact hv3
      · rw [if_neg h3]
        exact hone i
    refine le_trans (le_of_eq ?_) hle
    simp [Finset.sum_add_distrib]

/-- The first layer together with one vertex of each further layer is zero forcing. -/
theorem isZeroForcing_layer :
    IsZeroForcing (layerGraph k) (({0} ×ˢ Finset.univ) ∪ (Finset.univ.erase 0 ×ˢ {0})) := by
  have hmem : ∀ p : Fin (k + 1) × Fin 3, p.1 = 0 ∨ p.2 = 0 →
      p ∈ (({0} ×ˢ Finset.univ) ∪ (Finset.univ.erase 0 ×ˢ {0}) :
        Finset (Fin (k + 1) × Fin 3)) := fun p hp => by
    rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
    by_cases h0 : p.1 = 0
    · exact Or.inl ⟨Finset.mem_singleton.2 h0, Finset.mem_univ _⟩
    · exact Or.inr ⟨Finset.mem_erase.2 ⟨h0, Finset.mem_univ _⟩,
        Finset.mem_singleton.2 (hp.resolve_left h0)⟩
  have key : ∀ n : ℕ, ∀ p : Fin (k + 1) × Fin 3, (p.1 : ℕ) ≤ n →
      Forced (layerGraph k) (({0} ×ˢ Finset.univ) ∪ (Finset.univ.erase 0 ×ˢ {0})) p := by
    intro n
    induction n with
    | zero => exact fun p hp => Forced.start (hmem p (Or.inl (Fin.ext (by simpa using hp))))
    | succ n ih =>
      intro p hp
      by_cases hlt : (p.1 : ℕ) ≤ n
      · exact ih p hlt
      by_cases hc : p.2 = 0
      · exact Forced.start (hmem p (Or.inr hc))
      obtain ⟨d, -, hdc, hd⟩ := fin_three_third p.2 hc
      have hn : n < k + 1 := by omega
      refine Forced.force (ih (⟨n, hn⟩, d) le_rfl) (layerGraph_adj.2 ⟨hdc, ?_, ?_⟩) ?_
      · simp only
        omega
      · simp only
        omega
      · intro q hq hne
        obtain ⟨h1, -, h3⟩ := layerGraph_adj.1 hq
        simp only at h3
        by_cases hq1 : (q.1 : ℕ) ≤ n
        · exact ih q hq1
        rcases hd q.2 (Ne.symm h1) with h | h
        · exact Forced.start (hmem q (Or.inr h))
        · exact absurd (Prod.ext (Fin.ext (by omega)) h) hne
  exact fun p => key p.1 p le_rfl

/-- **The gap.** In the layer graph with `k + 1 ≥ 2` layers three leaders control the weighted
Laplacian for all positive weights and two never do, while the zero forcing number is `k + 3`. -/
theorem gap_main : GapStatement := by
  intro k hk
  refine ⟨layerGraph_connected, ⟨⟨_, ?_, layer_controlsAllWeights⟩, ?_⟩,
    ⟨⟨_, ?_, isZeroForcing_layer⟩, ?_⟩⟩
  · simp
  · rintro m ⟨S, rfl, hS⟩
    exact two_lt_card_of_controlsAllWeights (layerGraph_two_neighbours hk) hS
  · rw [Finset.card_union_of_disjoint]
    · simp [add_comm]
    · rw [Finset.disjoint_left]
      intro p hp hp'
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at hp hp'
      exact hp'.1.1 hp.1
  · rintro m ⟨Z, rfl, hZ⟩
    exact hZ.le_card hk

end LaplacianSignedForts
