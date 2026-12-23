import ColumnTwoPencil.Far

set_option autoImplicit false

/-!
# Gathering persisted zeros into a count

Persistence (`persist`) gives one zero near each nondegenerate limit zero. To count, the limit
zeros of a finite set are put in pairwise disjoint neighbourhoods (`Set.Finite.t2_separation`),
and the zeros found there are distinct (`eventually_exists_subset`). A persistence statement is
refined by any condition that holds eventually on a fixed neighbourhood (`persist_inter`), and
three sets of zeros in three bands of the modulus are disjoint (`ncard_bands`).
-/

open Filter Topology

namespace ColumnTwoPencil

/-- Persistence at the points of a finite set `S` gives, eventually, `S.ncard` distinct points
of `G σ`. -/
theorem eventually_exists_subset {L : Filter ℝ} {S : Set (ℝ × ℝ)} (hS : S.Finite)
    {G : ℝ → Set (ℝ × ℝ)} (h : ∀ p₀ ∈ S, ∀ U ∈ 𝓝 p₀, ∀ᶠ σ in L, ∃ p ∈ U, p ∈ G σ) :
    ∀ᶠ σ in L, ∃ F : Set (ℝ × ℝ), F.Finite ∧ F.ncard = S.ncard ∧ F ⊆ G σ := by
  obtain ⟨U, hU, hdisj⟩ := hS.t2_separation
  have hev : ∀ᶠ σ in L, ∀ p₀ ∈ S, ∃ p ∈ U p₀, p ∈ G σ :=
    hS.eventually_all.mpr fun p₀ hp₀ => h p₀ hp₀ (U p₀) ((hU p₀).2.mem_nhds (hU p₀).1)
  filter_upwards [hev] with σ hσ
  classical
  let f : ℝ × ℝ → ℝ × ℝ := fun p₀ => if hp : p₀ ∈ S then Classical.choose (hσ p₀ hp) else p₀
  have hf : ∀ p₀ ∈ S, f p₀ ∈ U p₀ ∧ f p₀ ∈ G σ := by
    intro p₀ hp
    simp only [f, dif_pos hp]
    exact Classical.choose_spec (hσ p₀ hp)
  have hinj : Set.InjOn f S := by
    intro a ha b hb hab
    by_contra hne
    have hd : Disjoint (U a) (U b) := hdisj ha hb hne
    exact Set.disjoint_left.mp hd (hf a ha).1 (hab ▸ (hf b hb).1)
  refine ⟨f '' S, hS.image f, hinj.ncard_image, ?_⟩
  rintro _ ⟨p₀, hp, rfl⟩
  exact (hf p₀ hp).2

/-- Refinement of a persistence statement by a condition holding eventually on a fixed
neighbourhood. -/
theorem persist_inter {L : Filter ℝ} {p₀ : ℝ × ℝ} {G H : ℝ → Set (ℝ × ℝ)}
    (h : ∀ U ∈ 𝓝 p₀, ∀ᶠ σ in L, ∃ p ∈ U, p ∈ G σ) {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝 p₀)
    (hVH : ∀ᶠ σ in L, V ⊆ H σ) : ∀ U ∈ 𝓝 p₀, ∀ᶠ σ in L, ∃ p ∈ U, p ∈ G σ ∩ H σ := by
  intro U hU
  filter_upwards [h (U ∩ V) (inter_mem hU hV), hVH] with σ ⟨p, hp, hG⟩ hsub
  exact ⟨p, hp.1, hG, hsub hp.2⟩

/-- Three sets of points of a finite set `Z` in three bands of the modulus (`‖z‖ < R`,
`R < ‖z‖ < M`, and `R < ‖z‖`, `M < ‖z‖`) are disjoint, so their sizes add up below `Z.ncard`. -/
theorem ncard_bands {Z A B C : Set ℂ} (hZ : Z.Finite) (hA : A ⊆ Z) (hB : B ⊆ Z) (hC : C ⊆ Z)
    {R M : ℝ} (hA' : ∀ z ∈ A, ‖z‖ < R) (hC' : ∀ z ∈ C, R < ‖z‖ ∧ ‖z‖ < M)
    (hB' : ∀ z ∈ B, R < ‖z‖ ∧ M < ‖z‖) : A.ncard + C.ncard + B.ncard ≤ Z.ncard := by
  have hAf : A.Finite := hZ.subset hA
  have hBf : B.Finite := hZ.subset hB
  have hCf : C.Finite := hZ.subset hC
  have hAC : Disjoint A C := Set.disjoint_left.mpr fun z hzA hzC =>
    absurd (hA' z hzA) (not_lt.mpr (hC' z hzC).1.le)
  have hACB : Disjoint (A ∪ C) B := by
    refine Set.disjoint_left.mpr fun z hz hzB => ?_
    rcases hz with hzA | hzC
    · exact absurd (hA' z hzA) (not_lt.mpr (hB' z hzB).1.le)
    · exact absurd (hC' z hzC).2 (not_lt.mpr (hB' z hzB).2.le)
  rw [← Set.ncard_union_eq hAC hAf hCf, ← Set.ncard_union_eq hACB (hAf.union hCf) hBf]
  exact Set.ncard_le_ncard (Set.union_subset (Set.union_subset hA hC) hB) hZ

/-- `σ ↦ σ^k` (`k ≥ 1`) maps `𝓝[>] 0` into `𝓝[>] 0`. -/
theorem tendsto_pow_nhdsGT {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun σ : ℝ => σ ^ k) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun σ : ℝ => σ ^ k) (𝓝 0) (𝓝 (0 ^ k)) := (continuous_pow k).tendsto 0
    rw [zero_pow hk] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact pow_pos (Set.mem_Ioi.mp hσ) k

/-- A property of `σ^N` for small `σ > 0` is a property of small `ε > 0`. -/
theorem eventually_of_pow {N : ℕ} (hN : N ≠ 0) {P : ℝ → Prop}
    (h : ∀ᶠ σ in 𝓝[>] (0 : ℝ), P (σ ^ N)) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε := by
  have hq : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hN)
  have hg : Tendsto (fun ε : ℝ => ε ^ ((N : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 := (Real.continuousAt_rpow_const 0 ((N : ℝ)⁻¹) (Or.inr hq.le)).tendsto
      rw [Real.zero_rpow hq.ne'] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Real.rpow_pos_of_pos hε _
  filter_upwards [hg.eventually h, self_mem_nhdsWithin] with ε hε hpos
  rwa [Real.rpow_inv_natCast_pow (le_of_lt hpos) hN] at hε

/-- An eventual property of small `ε > 0` holds on an interval `(0, ε₀)`. -/
theorem exists_Ioo_of_eventually {P : ℝ → Prop} (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → P ε := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact ⟨u, hu, fun ε h0 h1 => hsub ⟨h0, h1⟩⟩

end ColumnTwoPencil
