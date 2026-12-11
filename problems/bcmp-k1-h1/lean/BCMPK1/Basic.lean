import BCMPK1.Statement
import BCMPK1.Plays

/-!
# Basic facts on `H_1`: Borelness, ownership and the shape of its edges

The lemmas `isBorelBranchSet_cylinder`, `isBorelBranchSet_infOften`, `isBorelBranchSet_univ` and
`isBorelBranchSet_empty` are copied from the sanity file of the shared games module.
-/

set_option autoImplicit false

namespace BCMP

/-- A cylinder `{b | b n = d}` is Borel. -/
theorem isBorelBranchSet_cylinder {D : Type} (n : ℕ) (d : D) :
    IsBorelBranchSet {b : Branch D | b n = d} := by
  apply MeasurableSpace.measurableSet_generateFrom
  change @IsOpen (Branch D) (branchTopology D) ((fun b : Branch D => b n) ⁻¹' {d})
  have hd : @IsOpen D ⊥ {d} := @isOpen_discrete D ⊥ (@DiscreteTopology.mk D ⊥ rfl) {d}
  exact @IsOpen.preimage _ _ (branchTopology D) ⊥ (fun b => b n)
    (@continuous_apply ℕ (fun _ => D) (fun _ => ⊥) n) {d} hd

/-- The set of branches in which `d` occurs infinitely often is Borel (a `G_δ` set). -/
theorem isBorelBranchSet_infOften {D : Type} (d : D) :
    IsBorelBranchSet {b : Branch D | InfOften b d} := by
  have : {b : Branch D | InfOften b d} = ⋂ a : ℕ, ⋃ m : ℕ, ⋃ (_ : a ≤ m), {b | b m = d} := by
    ext b
    simp [InfOften, ← Nat.frequently_atTop_iff_infinite, Filter.frequently_atTop]
  rw [this]
  exact MeasurableSet.iInter fun a => MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun _ => isBorelBranchSet_cylinder m d

theorem isBorelBranchSet_univ (D : Type) : IsBorelBranchSet (Set.univ : Set (Branch D)) :=
  @MeasurableSet.univ _ (branchBorel D)

theorem isBorelBranchSet_empty (D : Type) : IsBorelBranchSet (∅ : Set (Branch D)) :=
  @MeasurableSet.empty _ (branchBorel D)

end BCMP

namespace BCMPK1

open BCMP

/-- The three winning sets of `H_1` are Borel. -/
theorem h1_isBorel : H1.IsBorel := by
  intro i
  fin_cases i
  · exact isBorelBranchSet_univ Bool
  · exact isBorelBranchSet_empty Bool
  · exact isBorelBranchSet_infOften true

theorem h1_init : H1.arena.init = ([], .q) := rfl

theorem h1_W0 : H1.W 0 = Set.univ := rfl

theorem h1_W1 : H1.W 1 = ∅ := rfl

theorem h1_W2 : H1.W 2 = {b | InfOften b true} := rfl

theorem h1_owner_eve_iff (v : Pos Bool H1State) : H1.arena.owner v = .eve ↔ v.2 = .p := by
  obtain ⟨w, _ | _⟩ := v <;> simp [H1, H1Owner]

theorem h1_owner_adam_iff (v : Pos Bool H1State) : H1.arena.owner v = .adam ↔ v.2 = .q := by
  obtain ⟨w, _ | _⟩ := v <;> simp [H1, H1Owner]

theorem h1_state_cases (s : H1State) : s = .p ∨ s = .q := by
  cases s <;> simp

/-- Adam's edges carry priority 1 (label `0`). -/
theorem h1_label_of_q {v : Pos Bool H1State} {l : Fin 3} {d : Bool} {t : H1State}
    (hv : v.2 = .q) (h : H1.arena.edge v l d t) : l = 0 := by
  obtain ⟨w, s⟩ := v
  simp only at hv
  subst hv
  obtain ⟨hl, -⟩ := h
  exact hl

/-- Eve's edges: priority 2 towards `c2`, or priority 3 towards `c1`, both into `q`. -/
theorem h1_edge_of_p {v : Pos Bool H1State} {l : Fin 3} {d : Bool} {t : H1State}
    (hv : v.2 = .p) (h : H1.arena.edge v l d t) :
    t = .q ∧ ((l = 1 ∧ d = true) ∨ (l = 2 ∧ d = false)) := by
  obtain ⟨w, s⟩ := v
  simp only at hv
  subst hv
  exact h

theorem h1_edge_fill (v : Pos Bool H1State) (hv : v.2 = .q) (d : Bool) :
    H1.arena.edge v 0 d .q := by
  obtain ⟨w, s⟩ := v
  simp only at hv
  subst hv
  exact ⟨rfl, Or.inl rfl⟩

theorem h1_edge_request (v : Pos Bool H1State) (hv : v.2 = .q) :
    H1.arena.edge v 0 false .p := by
  obtain ⟨w, s⟩ := v
  simp only at hv
  subst hv
  exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩

theorem h1_edge_two (v : Pos Bool H1State) (hv : v.2 = .p) :
    H1.arena.edge v 1 true .q := by
  obtain ⟨w, s⟩ := v
  simp only at hv
  subst hv
  exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem h1_edge_three (v : Pos Bool H1State) (hv : v.2 = .p) :
    H1.arena.edge v 2 false .q := by
  obtain ⟨w, s⟩ := v
  simp only at hv
  subst hv
  exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩

/-- Along a play of `H_1` the branch is the sequence of directions (the start is the root). -/
theorem h1_branch {π : ℕ → H1.arena.Edge} (n : ℕ) : H1.arena.branch π n = (π n).dir :=
  H1.arena.branch_of_init_nil rfl n

/-- Along a play of `H_1` the node visited at step `n` has length `n`. -/
theorem h1_src_length {π : ℕ → H1.arena.Edge} (hπ : H1.arena.IsPlay π) (n : ℕ) :
    (π n).src.1.length = n := by
  rw [hπ.src_length n, h1_init, List.length_nil, Nat.zero_add]

end BCMPK1
