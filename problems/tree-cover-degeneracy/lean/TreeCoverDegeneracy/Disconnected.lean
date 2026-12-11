import TreeCoverDegeneracy.Main

/-!
# The theorem without connectedness

With `κ` the number of connected components, `2 T(G) ≤ n + κ` and `M₊(G[c]) + κ ≤ M₊(G) + 1` for
every component `c`.
-/

set_option autoImplicit false

namespace TreeCoverDegeneracy

open GraphNullity Finset Matrix

variable {V : Type*} [Fintype V]

/-- `2 T(G) ≤ n + κ(G)`, where `κ(G)` is the number of connected components. -/
theorem two_mul_treeCoverNumber_le (G : SimpleGraph V) :
    2 * treeCoverNumber G ≤ Fintype.card V + Nat.card G.ConnectedComponent := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let s : G.ConnectedComponent → Finset V := fun c =>
    univ.filter fun v => G.connectedComponentMk v = c
  have hs : ∀ c v, v ∈ s c ↔ G.connectedComponentMk v = c := fun c v => by simp [s]
  have hconn : ∀ c, (G.induce (s c : Set V)).Connected := fun c => by
    have h : (s c : Set V) = c.supp := by
      ext v
      rw [Finset.mem_coe, hs, SimpleGraph.ConnectedComponent.mem_supp_iff]
    rw [h]
    exact c.connected_toSimpleGraph
  choose C h1 h2 h3 h4 h5 using fun c => exists_cover _ (s c) rfl (hconn c)
  have hcover : IsTreeCover G (univ.biUnion C) := by
    refine ⟨fun P hP => ?_, fun P hP Q hQ hPQ => ?_, fun v => ?_⟩
    · obtain ⟨c, -, hc⟩ := mem_biUnion.1 hP
      exact h1 c P hc
    · obtain ⟨c, -, hc⟩ := mem_biUnion.1 (Finset.mem_coe.1 hP)
      obtain ⟨c', -, hc'⟩ := mem_biUnion.1 (Finset.mem_coe.1 hQ)
      by_cases hcc : c = c'
      · subst hcc
        exact h2 c hc hc' hPQ
      · refine Finset.disjoint_left.2 fun v hv hv' => hcc ?_
        rw [← (hs c v).1 (h3 c P hc hv), (hs c' v).1 (h3 c' Q hc' hv')]
    · obtain ⟨P, hP, hv⟩ := h4 _ v ((hs _ v).2 rfl)
      exact ⟨P, mem_biUnion.2 ⟨_, mem_univ _, hP⟩, hv⟩
  have hle : treeCoverNumber G ≤ (univ.biUnion C).card := Nat.sInf_le ⟨_, hcover, rfl⟩
  have hcard : Fintype.card V = ∑ c, (s c).card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise fun v _ => mem_univ _
  calc 2 * treeCoverNumber G ≤ 2 * ∑ c, (C c).card :=
        Nat.mul_le_mul_left _ (hle.trans card_biUnion_le)
    _ ≤ ∑ c, ((s c).card + 1) := by
        rw [mul_sum]
        exact sum_le_sum fun c _ => h5 c
    _ = Fintype.card V + Nat.card G.ConnectedComponent := by
        rw [sum_add_distrib, ← hcard, sum_const, card_univ, smul_eq_mul, mul_one,
          Nat.card_eq_fintype_card]

/-- Every component other than `c` adds one to `M₊`: `M₊(G[c]) + κ(G) ≤ M₊(G) + 1`. -/
theorem maxPsdNullity_component_le (G : SimpleGraph V) (c : G.ConnectedComponent)
    [Fintype c.supp] :
    maxPsdNullity (G.induce c.supp) + Nat.card G.ConnectedComponent ≤ maxPsdNullity G + 1 := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨A, hA, ⟨hAs, hAG⟩, hAn⟩ := (maxPsdNullity_isGreatest (G.induce c.supp)).1
  have hclosed : ∀ {u v}, G.Adj u v → (u ∈ c.supp ↔ v ∈ c.supp) := fun h =>
    c.mem_supp_congr_adj h
  -- the graph outside `c`
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph V, ∀ u v,
      H.Adj u v ↔ G.Adj u v ∧ u ∉ c.supp ∧ v ∉ c.supp :=
    ⟨{ Adj := fun u v => G.Adj u v ∧ u ∉ c.supp ∧ v ∉ c.supp
       symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
       loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }, fun _ _ => Iff.rfl⟩
  let E : Matrix c.supp V ℝ := Matrix.of fun i v => if (i : V) = v then 1 else 0
  have hE : ∀ z : V → ℝ, E *ᵥ z = fun i : c.supp => z i := fun z => by
    funext i
    simp [E, mulVec, dotProduct]
  let M : Matrix V V ℝ := Eᴴ * A * E + H.lapMatrix ℝ
  have hM : M.PosSemidef :=
    (hA.conjTranspose_mul_mul_same E).add (H.posSemidef_lapMatrix ℝ)
  have hEAE : ∀ u v, (Eᴴ * A * E) u v =
      if h : u ∈ c.supp ∧ v ∈ c.supp then A ⟨u, h.1⟩ ⟨v, h.2⟩ else 0 := fun u v => by
    by_cases hu : u ∈ c.supp
    · have hu' : ∀ i : c.supp, ((i : V) = u) = (i = ⟨u, hu⟩) := by simp [Subtype.ext_iff]
      by_cases hv : v ∈ c.supp
      · have hv' : ∀ i : c.supp, ((i : V) = v) = (i = ⟨v, hv⟩) := by simp [Subtype.ext_iff]
        rw [dif_pos ⟨hu, hv⟩]
        simp [E, mul_apply, hu', hv']
      · have hv' : ∀ i : c.supp, (i : V) ≠ v := fun i h => hv (h ▸ i.2)
        rw [dif_neg fun h => hv h.2]
        simp [E, mul_apply, hv']
    · have hu' : ∀ i : c.supp, (i : V) ≠ u := fun i h => hu (h ▸ i.2)
      rw [dif_neg fun h => hu h.1]
      simp [E, mul_apply, hu']
  have hMG : Describes M G := by
    refine ⟨?_, fun u v huv => ?_⟩
    · have := hM.isHermitian
      simpa [IsSymm, IsHermitian, conjTranspose_eq_transpose_of_trivial] using this
    · have hL := (describes_lapMatrix H).2 u v huv
      rw [hH] at hL
      have hMuv : M u v = (Eᴴ * A * E) u v + H.lapMatrix ℝ u v := rfl
      rw [hMuv, hEAE]
      by_cases hu : u ∈ c.supp
      · have h0 : H.lapMatrix ℝ u v = 0 := by
          by_contra h
          exact (hL.1 h).2.1 hu
        rw [h0, add_zero]
        by_cases hv : v ∈ c.supp
        · rw [dif_pos ⟨hu, hv⟩]
          exact hAG _ _ fun h => huv (congrArg Subtype.val h)
        · rw [dif_neg fun h => hv h.2]
          exact ⟨fun h => absurd rfl h, fun h => absurd ((hclosed h).1 hu) hv⟩
      · rw [dif_neg fun h => hu h.1, zero_add, hL]
        exact ⟨fun h => h.1, fun h => ⟨h, hu, fun hv => hu ((hclosed h).2 hv)⟩⟩
  have hker : ∀ (x : LinearMap.ker A.mulVecLin) (y : {c' // c' ≠ c} → ℝ),
      (fun v => if h : G.connectedComponentMk v = c then x.1 ⟨v, h⟩ else y ⟨_, h⟩) ∈
        LinearMap.ker M.mulVecLin := fun x y => by
    have hx : A *ᵥ x.1 = 0 := x.2
    rw [LinearMap.mem_ker, mulVecLin_apply, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hE]
    have h1 : (fun i : c.supp => if h : G.connectedComponentMk (i : V) = c
        then x.1 ⟨i, h⟩ else y ⟨_, h⟩) = x.1 := funext fun i => dif_pos i.2
    rw [h1, hx, mulVec_zero, zero_add, SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_adj]
    intro u v huv
    have hu : G.connectedComponentMk u ≠ c := ((hH u v).1 huv).2.1
    have hv : G.connectedComponentMk v ≠ c := ((hH u v).1 huv).2.2
    rw [dif_neg hu, dif_neg hv]
    exact congrArg y (Subtype.ext (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      ((hH u v).1 huv).1))
  let f : (LinearMap.ker A.mulVecLin) × ({c' // c' ≠ c} → ℝ) →ₗ[ℝ] LinearMap.ker M.mulVecLin :=
    { toFun := fun p => ⟨fun v => if h : G.connectedComponentMk v = c then p.1.1 ⟨v, h⟩
        else p.2 ⟨_, h⟩, hker p.1 p.2⟩
      map_add' := fun p q => by
        refine Subtype.ext (funext fun v => ?_)
        by_cases h : G.connectedComponentMk v = c <;> simp [h]
      map_smul' := fun r p => by
        refine Subtype.ext (funext fun v => ?_)
        by_cases h : G.connectedComponentMk v = c <;> simp [h] }
  have hf : Function.Injective f := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have hv : ∀ v, (if h : G.connectedComponentMk v = c then x.1 ⟨v, h⟩ else y ⟨_, h⟩) =
        if h : G.connectedComponentMk v = c then x'.1 ⟨v, h⟩ else y' ⟨_, h⟩ :=
      fun v => congrFun (congrArg Subtype.val h) v
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (funext fun d => ?_)
    · have h1 := hv i
      have hi : G.connectedComponentMk (i : V) = c := i.2
      rwa [dif_pos hi, dif_pos hi] at h1
    · obtain ⟨d, hd⟩ := d
      induction d using SimpleGraph.ConnectedComponent.ind with
      | h v =>
        have h1 := hv v
        rwa [dif_neg hd, dif_neg hd] at h1
  have hfin := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at hfin
  have h1 : Fintype.card {c' // c' ≠ c} = Fintype.card G.ConnectedComponent - 1 := by
    simp
  have h2 : 0 < Fintype.card G.ConnectedComponent := Fintype.card_pos_iff.2 ⟨c⟩
  have h3 := le_maxPsdNullity hM hMG
  rw [nullity] at hAn h3
  rw [Nat.card_eq_fintype_card]
  omega

/-- If the degeneracy of `G` is at least `⌈n/2⌉`, then `T(G) ≤ M₊(G)`. -/
theorem main_all {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : DegeneracyAtLeast G ((Fintype.card V + 1) / 2)) :
    treeCoverNumber G ≤ maxPsdNullity G := by
  classical
  obtain ⟨S, ⟨v₀, hv₀⟩, hS⟩ := h
  let c := G.connectedComponentMk v₀
  have hdeg : DegeneracyAtLeast (G.induce c.supp) ((Fintype.card V + 1) / 2) := by
    refine ⟨univ.filter fun v => (v : V) ∈ S, ⟨⟨v₀, rfl⟩, by simpa using hv₀⟩, fun v hv => ?_⟩
    have hvS : (v : V) ∈ S := by simpa using hv
    refine (hS v hvS).trans ?_
    refine (Set.ncard_le_ncard (t := Subtype.val '' ((G.induce c.supp).neighborSet v ∩
      (univ.filter fun v : c.supp => (v : V) ∈ S : Finset c.supp))) ?_ (Set.toFinite _)).trans
      (Set.ncard_image_le (Set.toFinite _))
    rintro w ⟨hw, hwS⟩
    have hwc : w ∈ c.supp := (c.mem_supp_congr_adj hw).1 v.2
    exact ⟨⟨w, hwc⟩, ⟨hw, by simpa using hwS⟩, rfl⟩
  have h1 := two_mul_treeCoverNumber_le G
  have h2 := maxPsdNullity_component_le G c
  have h3 := le_maxPsdNullity_of_degeneracy hdeg
  have h4 : 0 < Nat.card G.ConnectedComponent := Nat.card_pos_iff.2 ⟨⟨c⟩, inferInstance⟩
  omega

/-- The hypothesis of `main_all` holds for a graph that is not connected: a triangle and an isolated
vertex. -/
theorem exists_disconnected : ∃ G : SimpleGraph (Fin 4), ¬ G.Connected ∧
    DegeneracyAtLeast G ((Fintype.card (Fin 4) + 1) / 2) := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun u v => u ≠ v ∧ u ≠ 3 ∧ v ≠ 3
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  refine ⟨G, fun h => ?_, univ.erase 3, ⟨0, by simp⟩, fun v hv => ?_⟩
  · obtain ⟨w, hw⟩ := h.preconnected.exists_adj_of_nontrivial 3
    exact hw.2.1 rfl
  · have hsub : (((univ.erase 3).erase v : Finset (Fin 4)) : Set (Fin 4)) ⊆
        G.neighborSet v ∩ (univ.erase 3 : Finset (Fin 4)) := fun w hw => by
      simp only [Finset.mem_coe, mem_erase, mem_univ, and_true] at hw hv ⊢
      exact ⟨⟨fun h => hw.1 h.symm, hv, hw.2⟩, by simpa using hw.2⟩
    refine le_trans ?_ (Set.ncard_le_ncard hsub (Set.toFinite _))
    rw [Set.ncard_coe_finset, card_erase_of_mem hv, card_erase_of_mem (mem_univ _)]
    simp

/-- Satisfiability of the hypothesis of `main_all`, in the form of its quantifiers. -/
theorem main_all_witness :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V)
      (_ : DegeneracyAtLeast G ((Fintype.card V + 1) / 2)), True :=
  have ⟨G, _, h⟩ := exists_disconnected
  ⟨Fin 4, inferInstance, G, h, trivial⟩

end TreeCoverDegeneracy
