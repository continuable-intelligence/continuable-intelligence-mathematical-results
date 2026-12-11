import NuclearBiasPairs.IndepTools
import NuclearBiasPairs.MainMore

set_option autoImplicit false

/-!
# Linearly independent measurements
-/

namespace NuclearBiasPairs

open Filter Topology Set Matrix

variable {n m : ℕ}

/-! ## Size three -/

theorem ExampleTwo.indep : LinearIndependent ℝ ExampleTwo.A := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have h0 : g 0 = 0 := by simpa [ExampleTwo.A] using congrFun (congrFun hg 0) 0
  have h1 : g 1 = 0 := by simpa [ExampleTwo.A] using congrFun (congrFun hg 2) 2
  intro i
  fin_cases i
  · exact h0
  · exact h1

theorem Example3.indep : LinearIndependent ℝ Example3.A := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have h0 : g 0 = 0 := by simpa [Example3.A] using congrFun (congrFun hg 2) 2
  have h1 : g 1 = 0 := by simpa [Example3.A] using congrFun (congrFun hg 0) 0
  have h2 : g 2 = 0 := by simpa [Example3.A, h0, h1] using congrFun (congrFun hg 0) 1
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The last column of the block diagonal matrices vanishes. -/
theorem block_column {X : Mat 3} (h : X ∈ Example3.Block) (a : Fin 2) :
    X a.castSucc (Fin.last 2) = 0 ∧ X (Fin.last 2) a.castSucc = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  fin_cases a
  · exact ⟨h1, h3⟩
  · exact ⟨h2, h4⟩

theorem block_of_P {X : Mat 3} (h : X ∈ ExampleTwo.P) : X ∈ Example3.Block :=
  (Example3.mem_block_iff X).2 h

/-- A counterexample of size three whose measured values and matrices vanish on the last column. -/
def BlockCounter (m : ℕ) : Prop := ∃ (A : Fin m → Mat 3) (y : Fin m → ℝ) (X : ℝ → ℝ → Mat 3)
    (Xinf : ℝ → Mat 3) (E Z : Mat 3), Counter A y X Xinf E Z ∧
    (∀ i (a : Fin 2), A i a.castSucc (Fin.last 2) = 0) ∧
    (∀ α : ℝ, 0 < α → ∀ t, 0 ≤ t → X α t ∈ Example3.Block) ∧ E ∈ Example3.Block ∧
    Z ∈ Example3.Block

theorem blockCounter_two : BlockCounter 2 := by
  obtain ⟨X, Xinf, h⟩ := exists_counter ExampleTwo.topEig ExampleTwo.indep ExampleTwo.isClosed_P
    (fun α _ X hX t ht => ExampleTwo.flow_mem hX ht) ExampleTwo.posSemidef_E ExampleTwo.observe_E
    (fun N hN => by
      obtain ⟨N', hN', h⟩ := ExampleTwo.attracts N hN
      exact ⟨N', hN', fun X₀ h1 h2 _ X hX => h X₀ h1 h2 X hX⟩)
    (fun x hx hP => ExampleTwo.traj_tendsto hx hP) ExampleTwo.posSemidef_Z ExampleTwo.observe_Z
    ExampleTwo.trace_lt
  refine ⟨_, _, X, Xinf, _, _, h, fun i a => ?_,
    fun α hα t ht => block_of_P (ExampleTwo.flow_mem (h.flow α hα) ht), ?_, ?_⟩
  · fin_cases i <;> fin_cases a <;> rfl
  · simp [Example3.Block, ExampleTwo.z]
  · simp [Example3.Block, ExampleTwo.Z]

theorem blockCounter_three : BlockCounter 3 := by
  obtain ⟨X, Xinf, h⟩ := exists_counter Example3.topEig Example3.indep Example3.isClosed_block
    (fun α _ X hX t ht => Example3.flow_block (by simp [Example3.Block]) hX ht)
    Example3.posSemidef_E Example3.observe_E Example3.E_attracts
    (fun x hx hP => Example3.traj_tendsto hx hP) Example3.posSemidef_Z Example3.observe_Z
    (by rw [Example3.trace_E, Example3.trace_Z]; norm_num)
  refine ⟨_, _, X, Xinf, _, _, h, fun i a => ?_,
    fun α hα t ht => Example3.flow_block (by simp [Example3.Block]) (h.flow α hα) ht, ?_, ?_⟩
  · fin_cases i <;> fin_cases a <;> rfl
  · simp [Example3.Block, Example3.E]
  · simp [Example3.Block, Example3.Z]

/-- There is a counterexample of size `n` with `m` linearly independent measurements. -/
def HasCounter (n m : ℕ) : Prop := ∃ (A : Fin m → Mat n) (y : Fin m → ℝ) (X : ℝ → ℝ → Mat n)
    (Xinf : ℝ → Mat n) (E Z : Mat n), Counter A y X Xinf E Z

theorem BlockCounter.add (h : BlockCounter m) {k : ℕ} (hk : k ≤ 2) : HasCounter 3 (m + k) := by
  obtain ⟨A, y, X, Xinf, E, Z, hc, hA, hX, hE, hZ⟩ := h
  obtain ⟨A', y', h', -⟩ := hc.add_column hA (fun α hα t ht => block_column (hX α hα t ht))
    (block_column hE) (block_column hZ) k hk
  exact ⟨A', y', X, Xinf, E, Z, h'⟩

theorem hasCounter_three (hm : 2 ≤ m) (hm5 : m ≤ 5) : HasCounter 3 m := by
  rcases Nat.lt_or_ge m 5 with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact blockCounter_two.add (by omega)
  · obtain rfl : m = 5 := by omega
    exact blockCounter_three.add (k := 2) le_rfl

/-! ## One more coordinate -/

theorem HasCounter.emb (h : HasCounter n m) {k : ℕ} (hk : k ≤ n) : HasCounter (n + 1) (m + k) := by
  obtain ⟨A, y, X, Xinf, E, Z, hc⟩ := h
  obtain ⟨A', y', h', -⟩ := hc.emb.add_column (fun i a => emb_castSucc_last 0 _ a)
    (fun α _ t _ a => ⟨emb_castSucc_last _ _ a, emb_last_castSucc _ _ a⟩)
    (fun a => ⟨emb_castSucc_last _ _ a, emb_last_castSucc _ _ a⟩)
    (fun a => ⟨emb_castSucc_last _ _ a, emb_last_castSucc _ _ a⟩) k hk
  exact ⟨A', y', _, _, _, _, h'⟩

theorem HasCounter.emb_diag (h : HasCounter n m) {k : ℕ} (hk : k ≤ n) :
    HasCounter (n + 1) (m + 1 + k) := by
  obtain ⟨A, y, X, Xinf, E, Z, hc⟩ := h
  obtain ⟨A', y', h', -⟩ := hc.emb_diag.add_column (fun i a => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last, emb_castSucc_last]
      · rw [Fin.snoc_castSucc, emb_castSucc_last])
    (fun α _ t _ a => ⟨emb_castSucc_last _ _ a, emb_last_castSucc _ _ a⟩)
    (fun a => ⟨emb_castSucc_last _ _ a, emb_last_castSucc _ _ a⟩)
    (fun a => ⟨emb_castSucc_last _ _ a, emb_last_castSucc _ _ a⟩) k hk
  exact ⟨A', y', _, _, _, _, h'⟩

theorem triangle_succ (n : ℕ) : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
  rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 by ring,
    Nat.add_mul_div_right _ _ two_pos]

/-- Counterexamples for every possible number of independent measurements. -/
theorem hasCounter (hn : 3 ≤ n) : ∀ m, 2 ≤ m → m < n * (n + 1) / 2 → HasCounter n m := by
  induction n, hn using Nat.le_induction with
  | base => exact fun m hm h => hasCounter_three hm (by omega)
  | succ n hn ih =>
    intro m hm h
    rw [triangle_succ] at h
    have h6 : 6 ≤ n * (n + 1) / 2 := by
      have h1 : 3 * 4 ≤ n * (n + 1) := Nat.mul_le_mul hn (by omega)
      omega
    rcases Nat.lt_or_ge m (n * (n + 1) / 2) with h1 | h1
    · exact (ih m hm h1).emb (k := 0) (Nat.zero_le n)
    · have h2 := ih (n * (n + 1) / 2 - 1) (by omega) (by omega)
      obtain ⟨k, hk⟩ : ∃ k, m = n * (n + 1) / 2 - 1 + 1 + k := ⟨m - n * (n + 1) / 2, by omega⟩
      rw [hk]
      exact h2.emb_diag (by omega)

/-! ## Measurements that span the symmetric matrices -/

/-- The symmetric matrices. -/
def symmetricMatrices (n : ℕ) : Submodule ℝ (Mat n) where
  carrier := {X | X.IsSymm}
  add_mem' := fun h1 h2 => h1.add h2
  zero_mem' := transpose_zero
  smul_mem' := fun c _ h => h.smul c

/-- A symmetric matrix as a function of unordered pairs. -/
def pairMap (n : ℕ) : Mat n →ₗ[ℝ] (Sym2 (Fin n) → ℝ) where
  toFun := fun X => Sym2.lift ⟨fun a b => X a b + X b a, fun _ _ => add_comm _ _⟩
  map_add' := fun X Z => by
    funext s
    induction s with | _ a b
    simp only [Sym2.lift_mk, Matrix.add_apply, Pi.add_apply]
    ring
  map_smul' := fun c X => by
    funext s
    induction s with | _ a b
    simp only [Sym2.lift_mk, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem finrank_symmetric_le (n : ℕ) :
    Module.finrank ℝ (symmetricMatrices n) ≤ n * (n + 1) / 2 := by
  have hinj : Function.Injective ((pairMap n).domRestrict (symmetricMatrices n)) := by
    rintro ⟨X, hX⟩ ⟨Z, hZ⟩ h
    have hX' : X.IsSymm := hX
    have hZ' : Z.IsSymm := hZ
    refine Subtype.ext (Matrix.ext fun a b => ?_)
    have h1 : X a b + X b a = Z a b + Z b a := congrFun h s(a, b)
    have e1 : X b a = X a b := hX'.apply a b
    have e2 : Z b a = Z a b := hZ'.apply a b
    change X a b = Z a b
    linarith
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin, Nat.choose_two_right] at h1
  rwa [Nat.add_sub_cancel, mul_comm] at h1

/-- Enough independent symmetric matrices span the identity. -/
theorem one_mem_span {A : Fin m → Mat n} (hA : ∀ i, (A i).IsSymm) (hind : LinearIndependent ℝ A)
    (hm : n * (n + 1) / 2 ≤ m) : (1 : Mat n) ∈ Submodule.span ℝ (Set.range A) := by
  have hle : Submodule.span ℝ (Set.range A) ≤ symmetricMatrices n := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hA i
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range A)) = m := by
    rw [finrank_span_eq_card hind, Fintype.card_fin]
  rw [Submodule.eq_of_le_of_finrank_le hle (by
    rw [hfin]
    exact (finrank_symmetric_le n).trans hm)]
  exact transpose_one

/-- **The conjecture for `m` independent measurements of size `n` holds exactly when `n ≤ 2`,
`m ≤ 1` or the measurements span all symmetric matrices.** -/
theorem independent_main : IndependentStatement := by
  intro n m
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨A, y, X, Xinf, E, Z, hc⟩ := hasCounter (n := n) (by omega) m (by omega) (by omega)
    exact hc.not_indep h
  · rintro (hn | hm | hm)
    · exact fun A y hA _ => conjecture_of_le_two hn m A y hA
    · exact fun A y hA _ => for_of_le_one hm A y hA
    · intro A y hA hind Xinit hX0 X Xinf Xhat h1 h2 h3 h4
      exact BiasData.of_one_mem ⟨hA, hX0, h1, h2, h3, h4⟩ (one_mem_span hA hind hm)

end NuclearBiasPairs
