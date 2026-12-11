import GraphComplementNu.Statement

/-!
# The definitions on simple objects

`ν(G)` and `l(G)` are maxima. `l(G) ≥ k` exactly when some subgraph has minimum degree at least
`k`, and `l(G) ≤ D` exactly when the vertices can be ordered so that every vertex has at most `D`
later neighbours. All regular graphs satisfy the hypothesis of `StatementClass`.
-/

set_option autoImplicit false

namespace GraphComplementNu

open GraphNullity

section Nullity

variable {V : Type*} [Fintype V]

/-- The nullity is the number of vertices minus the rank. -/
theorem rank_add_nullity (A : Matrix V V ℝ) : A.rank + nullity A = Fintype.card V := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  exact h

theorem nullity_le (A : Matrix V V ℝ) : nullity A ≤ Fintype.card V := by
  have := rank_add_nullity A
  omega

open scoped Classical in
/-- The Laplacian matrix of `G` is positive semidefinite and described by `G`. -/
theorem describes_lapMatrix (G : SimpleGraph V) : Describes (G.lapMatrix ℝ) G := by
  refine ⟨SimpleGraph.isSymm_lapMatrix ℝ G, fun i j hij => ?_⟩
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hij]

open scoped Classical in
/-- A positive definite matrix described by `G`: the Laplacian matrix plus the identity. -/
theorem describes_lapMatrix_add_one (G : SimpleGraph V) : Describes (G.lapMatrix ℝ + 1) G := by
  refine ⟨(SimpleGraph.isSymm_lapMatrix ℝ G).add Matrix.isSymm_one, fun i j hij => ?_⟩
  rw [Matrix.add_apply, Matrix.one_apply_ne hij, add_zero]
  exact (describes_lapMatrix G).2 i j hij

/-- An invertible matrix has the Strong Arnold Property. -/
theorem strongArnold_of_isUnit [DecidableEq V] {A : Matrix V V ℝ} (hA : IsUnit A) :
    StrongArnold A :=
  fun _ _ _ _ h => (hA.mul_right_eq_zero).mp h

/-- `ν(G)` is a maximum: the set of nullities is nonempty and bounded. -/
theorem nu_isGreatest (G : SimpleGraph V) :
    IsGreatest {k | ∃ A : Matrix V V ℝ, A.PosSemidef ∧ Describes A G ∧ StrongArnold A ∧
      nullity A = k} (nu G) := by
  classical
  have hb : BddAbove {k | ∃ A : Matrix V V ℝ, A.PosSemidef ∧ Describes A G ∧ StrongArnold A ∧
      nullity A = k} :=
    ⟨Fintype.card V, by rintro _ ⟨A, _, _, _, rfl⟩; exact nullity_le A⟩
  have hp : (G.lapMatrix ℝ + 1).PosDef :=
    Matrix.PosDef.posSemidef_add (G.posSemidef_lapMatrix ℝ) Matrix.PosDef.one
  have hn : {k | ∃ A : Matrix V V ℝ, A.PosSemidef ∧ Describes A G ∧ StrongArnold A ∧
      nullity A = k}.Nonempty :=
    ⟨_, G.lapMatrix ℝ + 1, hp.posSemidef, describes_lapMatrix_add_one G,
      strongArnold_of_isUnit hp.isUnit, rfl⟩
  exact ⟨Nat.sSup_mem hn hb, fun _ hk => le_csSup hb hk⟩

theorem nu_le (G : SimpleGraph V) : nu G ≤ Fintype.card V := by
  obtain ⟨A, _, _, _, h⟩ := (nu_isGreatest G).1
  exact h ▸ nullity_le A

/-- Every admissible matrix bounds `ν(G)` from below. -/
theorem le_nu {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A.PosSemidef) (hG : Describes A G)
    (hS : StrongArnold A) : nullity A ≤ nu G :=
  (nu_isGreatest G).2 ⟨A, hA, hG, hS, rfl⟩

/-- The zero matrix on two vertices does not have the Strong Arnold Property, so the property is
not void. -/
theorem not_strongArnold_zero : ¬ StrongArnold (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have := h !![0, 1; 1, 0] (by ext i j; fin_cases i <;> fin_cases j <;> rfl) (by simp)
    (by intro i; fin_cases i <;> rfl) (by simp)
  have h01 := congrFun (congrFun this 0) 1
  simp at h01

end Nullity

/-- The inequalities of the three statements with subtraction and division in the reals: `n` is the
order, `s` the sum of the two nullities, `m` the smaller degeneracy. -/
theorem inequality_forms (n s m : ℕ) :
    (n ≤ s + 2 ↔ (n : ℝ) - 2 ≤ s) ∧ (2 * n ≤ 3 * s + 2 ↔ 2 / 3 * ((n : ℝ) - 1) ≤ s) ∧
      (n ≤ s + 1 + m ↔ (n : ℝ) - 1 - m ≤ s) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_le_iff_le_add]
    exact_mod_cast Iff.rfl
  · have : 2 / 3 * ((n : ℝ) - 1) ≤ s ↔ ((2 * n : ℕ) : ℝ) ≤ ((3 * s + 2 : ℕ) : ℝ) := by
      push_cast
      constructor <;> intro h <;> linarith
    rw [this, Nat.cast_le]
  · rw [sub_le_iff_le_add, sub_le_iff_le_add, add_right_comm]
    exact_mod_cast Iff.rfl

section Degeneracy

variable {V : Type*} [Finite V]

/-- `l(G)` is a maximum on a nonempty vertex set. -/
theorem degeneracy_isGreatest [Nonempty V] (G : SimpleGraph V) :
    IsGreatest {k | ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, k ≤ (G.neighborSet v ∩ S).ncard}
      (degeneracy G) := by
  have hb : BddAbove {k | ∃ S : Finset V, S.Nonempty ∧
      ∀ v ∈ S, k ≤ (G.neighborSet v ∩ S).ncard} := by
    refine ⟨Nat.card V, ?_⟩
    rintro k ⟨S, ⟨v, hv⟩, h⟩
    exact (h v hv).trans (Set.ncard_le_card _)
  exact ⟨Nat.sSup_mem ⟨0, {Classical.arbitrary V}, by simp⟩ hb, fun _ hk => le_csSup hb hk⟩

/-- `l(G) ≥ k` exactly when some nonempty set of vertices has all inner degrees at least `k`. -/
theorem le_degeneracy_iff [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    k ≤ degeneracy G ↔ ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, k ≤ (G.neighborSet v ∩ S).ncard := by
  constructor
  · intro h
    obtain ⟨S, hS, hd⟩ := (degeneracy_isGreatest G).1
    exact ⟨S, hS, fun v hv => h.trans (hd v hv)⟩
  · exact fun h => (degeneracy_isGreatest G).2 h

/-- The definition of the source: `l(G)` is the maximum of the minimum degree over the subgraphs
of `G`. -/
theorem le_degeneracy_iff_subgraph [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    k ≤ degeneracy G ↔ ∃ H : G.Subgraph, H.verts.Nonempty ∧
      ∀ v ∈ H.verts, k ≤ (H.neighborSet v).ncard := by
  rw [le_degeneracy_iff]
  constructor
  · rintro ⟨S, hS, h⟩
    refine ⟨(⊤ : G.Subgraph).induce S, by simpa using hS, fun v hv => ?_⟩
    have hv' : v ∈ S := by simpa using hv
    refine (h v hv').trans (Set.ncard_le_ncard (fun w hw => ?_) (Set.toFinite _))
    simpa [hv'] using And.symm hw
  · rintro ⟨H, hH, h⟩
    have hfin : H.verts.Finite := Set.toFinite _
    refine ⟨hfin.toFinset, by simpa using hH, fun v hv => ?_⟩
    refine (h v (by simpa using hv)).trans (Set.ncard_le_ncard (fun w hw => ?_) (Set.toFinite _))
    exact ⟨H.adj_sub hw, by simpa using H.edge_vert (H.adj_symm hw)⟩

/-- `l(G) ≤ D` exactly when the vertices can be ranked without ties so that every vertex has at
most `D` neighbours of larger rank. -/
theorem degeneracy_le_iff_order (G : SimpleGraph V) (D : ℕ) :
    degeneracy G ≤ D ↔ ∃ r : V → ℕ, Function.Injective r ∧
      ∀ v, {w | G.Adj v w ∧ r v < r w}.ncard ≤ D := by
  classical
  have := Fintype.ofFinite V
  cases isEmpty_or_nonempty V with
  | inl hV =>
    refine ⟨fun _ => ⟨fun v => hV.elim v, fun v => hV.elim v, fun v => hV.elim v⟩, fun _ => ?_⟩
    have : {k | ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, k ≤ (G.neighborSet v ∩ S).ncard} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨S, ⟨v, _⟩, _⟩
      exact hV.elim v
    rw [degeneracy, this]
    simp
  | inr hV =>
    constructor
    · intro h
      have hstep : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (G.neighborSet v ∩ S).ncard ≤ D := by
        intro S hS
        by_contra hc
        push Not at hc
        have := (le_degeneracy_iff G (D + 1)).mpr ⟨S, hS, fun v hv => hc v hv⟩
        omega
      have hind : ∀ S : Finset V, ∃ r : V → ℕ, Set.InjOn r S ∧
          ∀ v ∈ S, {w | w ∈ S ∧ G.Adj v w ∧ r v < r w}.ncard ≤ D := by
        intro S
        induction hn : S.card generalizing S with
        | zero =>
          rw [Finset.card_eq_zero] at hn
          subst hn
          exact ⟨fun _ => 0, by simp, by simp⟩
        | succ m ih =>
          obtain ⟨v, hv, hd⟩ := hstep S (Finset.card_pos.mp (by omega))
          obtain ⟨r, hr, hb⟩ := ih (S.erase v) (by rw [Finset.card_erase_of_mem hv]; omega)
          refine ⟨fun w => if w = v then 0 else r w + 1, ?_, ?_⟩
          · intro a ha b hb' hab
            by_cases hav : a = v <;> by_cases hbv : b = v
            · rw [hav, hbv]
            · simp [hav, hbv] at hab
            · simp [hav, hbv] at hab
            · simp only [hav, hbv, if_false, add_left_inj] at hab
              exact hr (by simpa [hav] using ha) (by simpa [hbv] using hb') hab
          · intro w hw
            by_cases hwv : w = v
            · subst hwv
              refine le_trans (Set.ncard_le_ncard (fun u hu => ?_) (Set.toFinite _)) hd
              exact ⟨hu.2.1, hu.1⟩
            · refine le_trans (Set.ncard_le_ncard (fun u hu => ?_) (Set.toFinite _))
                (hb w (Finset.mem_erase.mpr ⟨hwv, hw⟩))
              obtain ⟨hu1, hu2, hu3⟩ := hu
              by_cases huv : u = v
              · simp [huv] at hu3
              · simp only [hwv, huv, if_false, add_lt_add_iff_right] at hu3
                exact ⟨Finset.mem_erase.mpr ⟨huv, hu1⟩, hu2, hu3⟩
      obtain ⟨r, hr, hb⟩ := hind Finset.univ
      refine ⟨r, fun a b hab => hr (by simp) (by simp) hab, fun v => ?_⟩
      simpa using hb v (Finset.mem_univ v)
    · rintro ⟨r, hr, hb⟩
      obtain ⟨S, hS, hd⟩ := (degeneracy_isGreatest G).1
      obtain ⟨v, hv, hmin⟩ := S.exists_min_image r hS
      refine (hd v hv).trans (le_trans (Set.ncard_le_ncard (fun w hw => ?_) (Set.toFinite _))
        (hb v))
      refine ⟨hw.1, lt_of_le_of_ne (hmin w hw.2) fun h => ?_⟩
      exact G.ne_of_adj hw.1 (hr h)

/-- The minimum degree bounds the degeneracy from below. -/
theorem le_degeneracy_of_degree [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ}
    (h : ∀ v, k ≤ G.degree v) : k ≤ degeneracy G := by
  rw [le_degeneracy_iff]
  refine ⟨Finset.univ, Finset.univ_nonempty, fun v _ => ?_⟩
  rw [Finset.coe_univ, Set.inter_univ, Set.ncard_eq_toFinset_card',
    ← SimpleGraph.neighborFinset_def, SimpleGraph.card_neighborFinset_eq_degree]
  exact h v

/-- The hypothesis of `StatementClass` holds when the degrees differ by at most one, in particular
for every regular graph. -/
theorem class_of_degrees [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (h : ∀ v, d ≤ G.degree v ∧ G.degree v ≤ d + 1) :
    Fintype.card V ≤ degeneracy G + degeneracy Gᶜ + 2 := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hV => simp
  | inr hV =>
    have h1 := le_degeneracy_of_degree G fun v => (h v).1
    have h2 : Fintype.card V - 1 - (d + 1) ≤ degeneracy Gᶜ := le_degeneracy_of_degree Gᶜ fun v => by
      rw [SimpleGraph.degree_compl]
      have := (h v).2
      omega
    omega

/-- Satisfiability of the hypothesis of `StatementClass`, in the form of its quantifiers: a cycle.
-/
theorem class_witness : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V)
    (_ : Fintype.card V ≤ degeneracy G + degeneracy Gᶜ + 2), True :=
  ⟨Fin 7, inferInstance, SimpleGraph.cycleGraph 7, by
    refine class_of_degrees (d := 2) _ fun v => ?_
    rw [SimpleGraph.cycleGraph_degree_three_le]
    omega, trivial⟩

/-- On one vertex both degeneracies vanish. -/
theorem degeneracy_of_subsingleton [Subsingleton V] (G : SimpleGraph V) : degeneracy G = 0 := by
  refine Nat.le_zero.mp ((degeneracy_le_iff_order G 0).mpr
    ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b, ?_⟩)
  simp

end Degeneracy

end GraphComplementNu
