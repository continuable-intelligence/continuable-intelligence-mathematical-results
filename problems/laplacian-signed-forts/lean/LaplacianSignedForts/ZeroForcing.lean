import LaplacianSignedForts.Necessity

set_option autoImplicit false

/-!
# Zero forcing sets and small leader sets

A zero forcing set meets every fort, hence every signed fort, so it controls the Laplacians of all
positive weights. In a graph where every vertex has two neighbours different from any given vertex,
two leaders are never enough.
-/

namespace LaplacianSignedForts

variable {V : Type*}

/-- A zero forcing set meets every nonempty set `F` such that no vertex outside `F` has exactly one
neighbour in `F`. -/
theorem IsZeroForcing.exists_mem {G : SimpleGraph V} {Z : Finset V} (hZ : IsZeroForcing G Z)
    {F : Set V} (hne : F.Nonempty)
    (hF : ∀ v ∉ F, ∀ u ∈ F, G.Adj v u → ∃ u' ∈ F, u' ≠ u ∧ G.Adj v u') : ∃ z ∈ Z, z ∈ F := by
  by_contra hcon
  push Not at hcon
  have key : ∀ v, Forced G Z v → v ∉ F := fun v hv => by
    induction hv with
    | start h => exact hcon _ h
    | force _ hadj _ ihv ihu =>
      intro hu
      obtain ⟨u', hu'F, hne', hadj'⟩ := hF _ ihv _ hu hadj
      exact ihu u' hadj' hne' hu'F
  obtain ⟨x, hx⟩ := hne
  exact key x (hZ x) hx

/-- A zero forcing set meets every signed fort. -/
theorem IsZeroForcing.exists_ne_zero {G : SimpleGraph V} {Z : Finset V} (hZ : IsZeroForcing G Z)
    {σ : V → SignType} (hσ : IsSignedFort G σ) : ∃ s ∈ Z, σ s ≠ 0 := by
  refine hZ.exists_mem (F := {v | σ v ≠ 0}) ?_ fun v hv u hu hadj => ?_
  · by_contra hempty
    exact hσ.1 (funext fun v => by
      by_contra hv
      exact hempty ⟨v, hv⟩)
  · have hv0 : σ v = 0 := by simpa using hv
    rcases hσ.2 v hv0 with h | ⟨⟨a, ha, ha1⟩, b, hb, hb1⟩
    · exact absurd (h u hadj) hu
    · rcases sign_cases hu with h1 | h1
      · refine ⟨b, by simp [hb1], fun hbu => ?_, hb⟩
        rw [← hbu, hb1] at h1
        exact absurd h1 (by decide)
      · refine ⟨a, by simp [ha1], fun hau => ?_, ha⟩
        rw [← hau, ha1] at h1
        exact absurd h1 (by decide)

/-- A zero forcing set controls the weighted Laplacian for all positive weights. -/
theorem IsZeroForcing.controlsAllWeights [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {Z : Finset V} (hZ : IsZeroForcing G Z) : ControlsAllWeights G Z :=
  (main V G Z).2 fun _ hσ => hZ.exists_ne_zero hσ

/-- A zero forcing set that is not everything performs a first force. -/
theorem IsZeroForcing.exists_first_force {G : SimpleGraph V} {Z : Finset V}
    (hZ : IsZeroForcing G Z) {x : V} (hx : x ∉ Z) :
    ∃ v ∈ Z, ∃ u ∉ Z, G.Adj v u ∧ ∀ u', G.Adj v u' → u' ≠ u → u' ∈ Z := by
  by_contra hcon
  push Not at hcon
  have key : ∀ v, Forced G Z v → v ∈ Z := fun v hv => by
    induction hv with
    | start h => exact h
    | force _ hadj _ ihv ihu =>
      by_contra hu
      obtain ⟨u', h1, h2, h3⟩ := hcon _ ihv _ hu hadj
      exact h3 (ihu u' h1 h2)
  exact hx (key x (hZ x))

/-- Two leaders never suffice in a graph where every vertex has three neighbours. -/
theorem two_lt_card_of_controlsAllWeights [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V}
    (hG : ∀ s t, ∃ a a', a ≠ a' ∧ a ≠ t ∧ a' ≠ t ∧ G.Adj s a ∧ G.Adj s a')
    {S : Finset V} (hS : ControlsAllWeights G S) : 2 < S.card := by
  by_contra hcard
  have hcover : ∃ s t, S ⊆ {s, t} := by
    have hle : S.card ≤ 2 := not_lt.1 hcard
    interval_cases h : S.card
    · obtain ⟨v⟩ := (inferInstance : Nonempty V)
      exact ⟨v, v, by rw [Finset.card_eq_zero.1 h]; exact Finset.empty_subset _⟩
    · obtain ⟨s, rfl⟩ := Finset.card_eq_one.1 h
      exact ⟨s, s, by simp⟩
    · obtain ⟨s, t, -, rfl⟩ := Finset.card_eq_two.1 h
      exact ⟨s, t, subset_rfl⟩
  obtain ⟨s, t, hst⟩ := hcover
  have hchoice : ∃ a a' b b', a' ≠ a ∧ a' ≠ b ∧ b' ≠ a ∧ b' ≠ b ∧ a ≠ t ∧ a' ≠ t ∧ b ≠ s ∧
      b' ≠ s ∧ G.Adj s a ∧ G.Adj s a' ∧ G.Adj t b ∧ G.Adj t b' := by
    obtain ⟨a, a', haa, hat, hat', hsa, hsa'⟩ := hG s t
    obtain ⟨b, b', hbb, hbs, hbs', htb, htb'⟩ := hG t s
    by_cases h : a' = b ∨ b' = a
    · refine ⟨a, a', b', b, haa.symm, ?_, ?_, hbb, hat, hat', hbs', hbs, hsa, hsa', htb', htb⟩
      · rcases h with h | h
        · rw [h]
          exact hbb
        · rw [h]
          exact haa.symm
      · rcases h with h | h
        · rw [← h]
          exact haa.symm
        · rw [← h]
          exact hbb
    · push Not at h
      exact ⟨a, a', b, b', haa.symm, h.1, h.2, hbb.symm, hat, hat', hbs, hbs', hsa, hsa', htb,
        htb'⟩
  obtain ⟨a, a', b, b', h1, h2, h3, h4, hat, hat', hbs, hbs', hsa, hsa', htb, htb'⟩ := hchoice
  let σ : V → SignType := fun v =>
    if v = s ∨ v = t then 0 else if v = a ∨ v = b then 1 else -1
  have ha : σ a = 1 := by simp [σ, hsa.ne', hat]
  have hb : σ b = 1 := by simp [σ, htb.ne', hbs]
  have ha' : σ a' = -1 := by simp [σ, hsa'.ne', hat', h1, h2]
  have hb' : σ b' = -1 := by simp [σ, htb'.ne', hbs', h3, h4]
  have hσ : IsSignedFort G σ := by
    refine ⟨fun h => ?_, fun v hv => Or.inr ?_⟩
    · have := congrFun h a
      rw [ha, Pi.zero_apply] at this
      exact absurd this (by decide)
    · have hvst : v = s ∨ v = t := by
        by_contra hcon
        simp only [σ, if_neg hcon] at hv
        split_ifs at hv
      rcases hvst with rfl | rfl
      · exact ⟨⟨a, hsa, ha⟩, a', hsa', ha'⟩
      · exact ⟨⟨b, htb, hb⟩, b', htb', hb'⟩
  obtain ⟨x, hx, hne⟩ := (main V G S).1 hS σ hσ
  have hxst : x = s ∨ x = t := by simpa using hst hx
  exact hne (by simp [σ, hxst])

end LaplacianSignedForts
