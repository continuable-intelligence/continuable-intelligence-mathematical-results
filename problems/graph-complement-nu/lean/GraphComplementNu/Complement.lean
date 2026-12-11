import GraphComplementNu.Order

/-!
# The complement of a degenerate graph

If every nonempty set of vertices contains a vertex with at most `D` non-neighbours in the set, then
the graph has a faithful orthogonal representation in dimension `2 * D + 1` in which any `D + 1`
vectors are independent (L. Mitchell, *Graph degeneracy and orthogonal vector representations*,
Electron. J. Linear Algebra 39 (2023), Theorem 1).
-/

set_option autoImplicit false

namespace GraphNullity

open Finset Matrix

/-- A subspace that lies in none of finitely many subspaces has a vector outside all of them. -/
theorem exists_mem_avoiding {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Submodule ℝ E)
    (s : Finset (Submodule ℝ E)) (h : ∀ q ∈ s, ¬ P ≤ q) : ∃ z ∈ P, ∀ q ∈ s, z ∉ q := by
  classical
  have hne := Subspace.biUnion_ne_univ_of_top_notMem (k := ℝ) (E := P)
    (s := s.image fun q => q.comap P.subtype) (by
      rw [mem_image]
      rintro ⟨q, hq, hqt⟩
      refine h q hq fun x hx => ?_
      have : (⟨x, hx⟩ : P) ∈ q.comap P.subtype := by rw [hqt]; trivial
      exact this)
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).1 hne
  refine ⟨z, z.2, fun q hq hzq => hz ?_⟩
  exact Set.mem_biUnion (mem_image_of_mem _ hq) hzq

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem exists_general {D : ℕ} (hk : ∀ u, kap G u ≤ D) :
    ∃ φ : Fin n → EuclideanSpace ℝ (Fin (2 * D + 1)),
      (∀ i j, i < j → (inner ℝ (φ i) (φ j) = 0 ↔ ¬ G.Adj i j)) ∧
      ∀ X : Finset (Fin n), X.card ≤ D + 1 → LinearIndepOn ℝ φ X := by
  classical
  have main : ∀ p ≤ n, ∃ φ : Fin n → EuclideanSpace ℝ (Fin (2 * D + 1)),
      (∀ i j : Fin n, i < j → (j : ℕ) < p → (inner ℝ (φ i) (φ j) = 0 ↔ ¬ G.Adj i j)) ∧
      ∀ X : Finset (Fin n), (∀ x ∈ X, (x : ℕ) < p) → X.card ≤ D + 1 → LinearIndepOn ℝ φ X := by
    intro p
    induction p with
    | zero =>
      refine fun _ => ⟨fun _ => 0, fun i j _ h => absurd h (Nat.not_lt_zero _), fun X hX _ => ?_⟩
      have : X = ∅ := eq_empty_of_forall_notMem fun x hx => Nat.not_lt_zero _ (hX x hx)
      subst this
      simp
    | succ p ih =>
      intro hp
      obtain ⟨φ, h1, h2⟩ := ih (by omega)
      let u : Fin n := ⟨p, hp⟩
      have hWp : ∀ w ∈ W G u, (w : ℕ) < p := fun w hw => (mem_filter.1 hw).2.1
      let S : Finset (Fin n) → Submodule ℝ (EuclideanSpace ℝ (Fin (2 * D + 1))) := fun X =>
        Submodule.span ℝ (φ '' X)
      have hSfin : ∀ X, Module.finrank ℝ (S X) ≤ X.card := fun X => by
        have := finrank_span_finset_le_card (R := ℝ) (X.image φ)
        rw [coe_image] at this
        exact this.trans card_image_le
      let P := (S (W G u))ᗮ
      have hP : D + 1 ≤ Module.finrank ℝ P := by
        have h3 := Submodule.finrank_add_finrank_orthogonal (S (W G u))
        rw [finrank_euclideanSpace_fin] at h3
        have h4 := (hSfin (W G u)).trans (hk u)
        change D + 1 ≤ Module.finrank ℝ (S (W G u))ᗮ
        omega
      let low : Finset (Finset (Fin n)) :=
        univ.filter fun X => (∀ x ∈ X, (x : ℕ) < p) ∧ X.card ≤ D
      let nb : Finset (Fin n) := univ.filter fun i => i < u ∧ G.Adj i u
      obtain ⟨z, hzP, hz⟩ := exists_mem_avoiding P
        (low.image S ∪ nb.image fun i => (Submodule.span ℝ {φ i})ᗮ) (by
          intro q hq hle
          rcases mem_union.1 hq with hq | hq
          · obtain ⟨X, hX, rfl⟩ := mem_image.1 hq
            have h3 := Submodule.finrank_mono hle
            have h4 := (hSfin X).trans (mem_filter.1 hX).2.2
            omega
          · obtain ⟨i, hi, rfl⟩ := mem_image.1 hq
            obtain ⟨hiu, hadj⟩ := (mem_filter.1 hi).2
            have h3 := Submodule.orthogonal_le hle
            rw [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at h3
            have h4 : φ i ∈ S (W G u) := h3 (Submodule.mem_span_singleton_self _)
            have hiW : i ∉ W G u := fun h => (mem_filter.1 h).2.2 hadj
            have h5 := h2 (insert i (W G u)) (fun x hx => by
              rcases mem_insert.1 hx with rfl | hx
              · exact hiu
              · exact hWp x hx) (by
              rw [card_insert_of_notMem hiW]
              exact Nat.succ_le_succ (hk u))
            rw [coe_insert, linearIndepOn_insert (by simpa using hiW)] at h5
            exact h5.2 h4)
      have hold : ∀ i : Fin n, (i : ℕ) < p → Function.update φ u z i = φ i := fun i hi =>
        Function.update_of_ne (fun h => by rw [h] at hi; exact lt_irrefl _ hi) _ _
      refine ⟨Function.update φ u z, fun i j hij hj => ?_, fun X hX hc => ?_⟩
      · rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with hjp | hjp
        · have hju : j = u := Fin.ext hjp
          subst hju
          rw [Function.update_self, hold i hij]
          constructor
          · intro h0 hadj
            refine hz _ (mem_union_right _ (mem_image_of_mem _
              (mem_filter.2 ⟨mem_univ i, hij, hadj⟩))) ?_
            rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
            exact h0
          · intro hadj
            refine (Submodule.mem_orthogonal _ _).1 hzP _ (Submodule.subset_span ?_)
            exact ⟨i, by simpa [W] using ⟨hij, hadj⟩, rfl⟩
        · have hip : (i : ℕ) < p := lt_trans hij hjp
          rw [hold i hip, hold j hjp]
          exact h1 i j hij hjp
      · have hlow : ∀ Y : Finset (Fin n), (∀ x ∈ Y, (x : ℕ) < p) →
            Set.EqOn φ (Function.update φ u z) Y := fun Y hY y hy => (hold y (hY y hy)).symm
        by_cases huX : u ∈ X
        · have hY : ∀ x ∈ X.erase u, (x : ℕ) < p := fun x hx => by
            have h3 := hX x (mem_of_mem_erase hx)
            have h4 : (x : ℕ) ≠ p := fun h => ne_of_mem_erase hx (Fin.ext h)
            omega
          have hYc : (X.erase u).card ≤ D := by
            rw [card_erase_of_mem huX]
            omega
          rw [← insert_erase huX, coe_insert, linearIndepOn_insert (by simp)]
          refine ⟨(h2 _ hY (hYc.trans (Nat.le_succ _))).congr (hlow _ hY), ?_⟩
          rw [Function.update_self, ← (hlow _ hY).image_eq]
          exact hz _ (mem_union_left _ (mem_image_of_mem _
            (mem_filter.2 ⟨mem_univ _, hY, hYc⟩)))
        · have hY : ∀ x ∈ X, (x : ℕ) < p := fun x hx => by
            have h3 := hX x hx
            have h4 : (x : ℕ) ≠ p := fun h => huX (by rwa [show x = u from Fin.ext h] at hx)
            omega
          exact (h2 X hY hc).congr (hlow X hY)
  obtain ⟨φ, h1, h2⟩ := main n le_rfl
  exact ⟨φ, fun i j hij => h1 i j hij j.2, fun X hX => h2 X (fun x _ => x.2) hX⟩

/-- The Gram matrix of vectors that are orthogonal exactly on the non-edges and independent on each
list of earlier non-neighbours. -/
theorem exists_strongArnold_of_vectors {d : ℕ} (φ : Fin n → EuclideanSpace ℝ (Fin d))
    (h1 : ∀ i j, i < j → (inner ℝ (φ i) (φ j) = 0 ↔ ¬ G.Adj i j))
    (h2 : ∀ j, LinearIndepOn ℝ φ (W G j)) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.PosSemidef ∧ Describes A G ∧ StrongArnold A ∧
      n ≤ nullity A + d := by
  classical
  let R : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun u a => φ u a
  let A : Matrix (Fin n) (Fin n) ℝ := R * Rᵀ
  have hA : ∀ i j, A i j = inner ℝ (φ i) (φ j) := fun i j => by
    simp [A, R, mul_apply, PiLp.inner_apply, mul_comm]
  have hpsd : A.PosSemidef := by simpa using posSemidef_self_mul_conjTranspose R
  have hsymm : A.IsSymm := by
    have := hpsd.isHermitian
    simpa [IsSymm, IsHermitian, conjTranspose_eq_transpose_of_trivial] using this
  have hker : ∀ x : Fin n → ℝ, A *ᵥ x = 0 → ∑ i, x i • φ i = 0 := by
    intro x hx
    have h3 : Rᵀ *ᵥ x = 0 := by
      have := (self_mul_conjTranspose_mulVec_eq_zero R x).1 (by simpa [A] using hx)
      simpa using this
    ext a
    have := congrFun h3 a
    simpa [mulVec, dotProduct, R, mul_comm] using this
  have hdesc : Describes A G := by
    refine ⟨hsymm, fun i j hij => ?_⟩
    rcases lt_or_gt_of_ne hij with h | h
    · rw [hA, ne_eq, h1 i j h, not_not]
    · rw [← hsymm.apply, hA, ne_eq, h1 j i h, not_not, G.adj_comm]
  refine ⟨A, hpsd, hdesc, ?_, ?_⟩
  · refine strongArnold_of_rank (fun i => (i : ℕ)) fun j x hx h0 => ?_
    have hsub : ∀ i, i ∉ W G j → x i = 0 := by
      intro i hi
      by_contra hne
      obtain ⟨h3, h4, h5⟩ := hx i hne
      refine hi (mem_filter.2 ⟨mem_univ _, lt_of_le_of_ne h4 h3, fun hadj => ?_⟩)
      exact (hdesc.2 i j h3).2 hadj h5
    have h3 := hker x h0
    rw [← sum_subset (subset_univ (W G j)) fun i _ hi => by rw [hsub i hi, zero_smul]] at h3
    have h4 := linearIndepOn_finset_iff.1 (h2 j) x h3
    funext i
    by_cases hi : i ∈ W G j
    · exact h4 i hi
    · exact hsub i hi
  · have h3 := nullity_add_rank A
    have h4 : A.rank ≤ d := (rank_mul_le_left R Rᵀ).trans (rank_le_width R)
    rw [Fintype.card_fin] at h3
    omega

/-- An order in which every vertex has at most `D` earlier non-neighbours. -/
theorem exists_degenerate_order {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] {D n : ℕ} (hn : Fintype.card V = n)
    (h : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter fun w => w ≠ v ∧ ¬ G.Adj w v).card ≤ D) :
    ∃ e : Fin n ≃ V, ∀ u, kap (G.comap e) u ≤ D := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨(Fintype.equivFinOfCardEq hn).symm, fun i => ?_⟩
    exact hV.elim ((Fintype.equivFinOfCardEq hn).symm i)
  have main : ∀ p (S : Finset V), S.card = p → ∃ f : ℕ → V, Set.InjOn f (Set.Iio p) ∧
      (∀ i < p, f i ∈ S) ∧
      ∀ i < p, ((range i).filter fun h => ¬ G.Adj (f h) (f i)).card ≤ D := by
    intro p
    induction p with
    | zero =>
      exact fun _ _ => ⟨fun _ => Classical.arbitrary V, by simp,
        fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ p ih =>
      intro S hS
      obtain ⟨v, hv, hvD⟩ := h S (card_pos.1 (by omega))
      obtain ⟨f, hf, hfS, hfD⟩ := ih (S.erase v) (by rw [card_erase_of_mem hv]; omega)
      have hold : ∀ i < p, Function.update f p v i = f i := fun i hi =>
        Function.update_of_ne hi.ne _ _
      refine ⟨Function.update f p v, ?_, ?_, ?_⟩
      · intro a ha b hb hab
        have ha' : a ≤ p := Nat.lt_succ_iff.1 ha
        have hb' : b ≤ p := Nat.lt_succ_iff.1 hb
        rcases ha'.eq_or_lt with rfl | ha'' <;> rcases hb'.eq_or_lt with rfl | hb''
        · rfl
        · rw [Function.update_self, hold b hb''] at hab
          exact absurd hab.symm (ne_of_mem_erase (hfS b hb''))
        · rw [Function.update_self, hold a ha''] at hab
          exact absurd hab (ne_of_mem_erase (hfS a ha''))
        · rw [hold a ha'', hold b hb''] at hab
          exact hf ha'' hb'' hab
      · intro i hi
        rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hlt
        · rw [Function.update_self]
          exact hv
        · rw [hold i hlt]
          exact mem_of_mem_erase (hfS i hlt)
      · intro i hi
        have hip : i ≤ p := Nat.lt_succ_iff.1 hi
        have hcongr : ∀ x, ((range i).filter fun h => ¬ G.Adj (Function.update f p v h) x) =
            (range i).filter fun h => ¬ G.Adj (f h) x := fun x =>
          filter_congr fun h hh => by
            rw [hold h ((mem_range.1 hh).trans_le hip)]
        rw [hcongr]
        rcases hip.eq_or_lt with rfl | hlt
        · rw [Function.update_self]
          refine le_trans ?_ hvD
          refine card_le_card_of_injOn f (fun a ha => ?_) fun a ha b hb hab => ?_
          · obtain ⟨h3, h4⟩ := mem_filter.1 ha
            have h5 := hfS a (mem_range.1 h3)
            exact mem_filter.2 ⟨mem_of_mem_erase h5, ne_of_mem_erase h5, h4⟩
          · exact hf (mem_range.1 (mem_filter.1 ha).1) (mem_range.1 (mem_filter.1 hb).1) hab
        · rw [hold i hlt]
          exact hfD i hlt
  obtain ⟨f, hf, -, hfD⟩ := main n univ (by rw [card_univ, hn])
  have hinj : Function.Injective fun i : Fin n => f i := fun a b hab =>
    Fin.ext (hf a.2 b.2 hab)
  have hbij : Function.Bijective fun i : Fin n => f i :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp [hn]⟩
  refine ⟨Equiv.ofBijective _ hbij, fun u => le_trans ?_ (hfD u u.2)⟩
  refine card_le_card_of_injOn (fun x => (x : ℕ)) (fun a ha => ?_)
    fun a _ b _ hab => Fin.ext hab
  obtain ⟨h3, h4⟩ := (mem_filter.1 ha).2
  exact mem_filter.2 ⟨mem_range.2 h3, h4⟩

/-- If every nonempty set of vertices contains a vertex with at most `D` non-neighbours in it, then
`G` has nullity at least `n - 2 * D - 1` with the Strong Arnold Property. -/
theorem exists_strongArnold_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : ℕ}
    (h : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter fun w => w ≠ v ∧ ¬ G.Adj w v).card ≤ D) :
    ∃ A : Matrix V V ℝ, A.PosSemidef ∧ Describes A G ∧ StrongArnold A ∧
      Fintype.card V - (2 * D + 1) ≤ nullity A := by
  obtain ⟨e, he⟩ := exists_degenerate_order G rfl h
  refine transport e G ?_
  obtain ⟨φ, h1, h2⟩ := exists_general he
  obtain ⟨A, h3, h4, h5, h6⟩ := exists_strongArnold_of_vectors φ h1
    fun j => h2 _ ((he j).trans (Nat.le_succ D))
  exact ⟨A, h3, h4, h5, by omega⟩

end GraphNullity
