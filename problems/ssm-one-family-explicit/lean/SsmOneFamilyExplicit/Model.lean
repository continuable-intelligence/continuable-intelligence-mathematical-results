import SsmOneFamilyExplicit.Statement

set_option autoImplicit false

/-!
# Facts about the model

Stream positions, interval summaries, and the dependence of block summaries.
-/

namespace SsmOneFamilyExplicit

open Matrix

theorem tableStream_one (N a : ℕ) (table : ℕ → ℕ → ℕ) : tableStream N a table 1 = a := by
  simp [tableStream]

theorem tableStream_entry (N a : ℕ) (table : ℕ → ℕ → ℕ) (i j : ℕ) (hj : j < N) :
    tableStream N a table (2 + i * N + j) = table i j := by
  have h : 2 + i * N + j - 2 = j + i * N := by omega
  have hN : 0 < N := by omega
  simp only [tableStream, h, Nat.add_mul_div_right _ _ hN, Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.zero_add]
  rw [if_neg (by omega)]

/-- The first token of a composition instance is `a`. -/
theorem composition_stream_one {N K : ℕ} (I : (composition N K).Instance) :
    (composition N K).stream I 1 = I.1 := by
  simp [composition, tableStream]

/-- The token at time `2 + i N + j` of a composition instance is `f_i(j)` (counted from `0`). -/
theorem composition_stream_entry {N K : ℕ} (I : (composition N K).Instance) (i : Fin K)
    (j : Fin N) : (composition N K).stream I (2 + i * N + j) = I.2 i j := by
  have h := tableStream_entry N I.1
    (fun i j => if hij : i < K ∧ j < N then I.2 ⟨i, hij.1⟩ ⟨j, hij.2⟩ else 0) i j j.2
  simp only [i.2, j.2, and_self, dite_true, Fin.eta] at h
  exact h

theorem HasFullPrecision.hasPrecision {L d m : ℕ} {S : SSM L d m} {T : Task} {p : ℕ}
    (hS : HasFullPrecision S T p) : HasPrecision S T p := by
  obtain ⟨V, hV, h⟩ := hS
  exact ⟨V, hV, fun I => (h I).1⟩

theorem HasPrecision.mono {L d m : ℕ} {S : SSM L d m} {T : Task} {p q : ℕ}
    (hS : HasPrecision S T p) (hpq : p ≤ q) : HasPrecision S T q := by
  obtain ⟨V, hV, h⟩ := hS
  exact ⟨V, hV.trans (Nat.pow_le_pow_right (by omega) hpq), h⟩

/-- The state after an interval is the interval summary applied to the state before it. -/
theorem scan_add {L d m : ℕ} (S : SSM L d m) (x : ℕ → ℕ) (ℓ s k : ℕ) :
    S.h x ℓ (s + k) = (S.segment x ℓ s k).1 *ᵥ S.h x ℓ s + (S.segment x ℓ s k).2 := by
  induction k with
  | zero => simp [SSM.segment]
  | succ k ih =>
    have : S.h x ℓ (s + (k + 1)) =
        S.A ℓ (s + k + 1) (S.y x (ℓ - 1) (s + k + 1)) *ᵥ S.h x ℓ (s + k) +
          S.B ℓ (s + k + 1) (S.y x (ℓ - 1) (s + k + 1)) *ᵥ S.y x (ℓ - 1) (s + k + 1) := rfl
    rw [this, ih]
    simp only [SSM.segment, mulVec_add, mulVec_mulVec, add_assoc]

namespace SSM

variable {L d m : ℕ} (S : SSM L d m)

theorem h_succ (x : ℕ → ℕ) (ℓ t : ℕ) :
    S.h x ℓ (t + 1) = S.A ℓ (t + 1) (S.y x (ℓ - 1) (t + 1)) *ᵥ S.h x ℓ t +
      S.B ℓ (t + 1) (S.y x (ℓ - 1) (t + 1)) *ᵥ S.y x (ℓ - 1) (t + 1) := rfl

theorem y_succ (x : ℕ → ℕ) (ℓ t : ℕ) :
    S.y x (ℓ + 1) t = S.out (ℓ + 1) t (S.h x (ℓ + 1) t) (S.y x ℓ t) := rfl

/-- On an interval with the same tokens and the same incoming states of the layers below `n`, the
outputs of the layers below `n` agree. -/
theorem y_congr {x x' : ℕ → ℕ} {s k n : ℕ} (hx : ∀ j < k, x (s + j + 1) = x' (s + j + 1))
    (hh : ∀ ℓ < n, S.h x (ℓ + 1) s = S.h x' (ℓ + 1) s) :
    ∀ ℓ ≤ n, ∀ j < k, S.y x ℓ (s + j + 1) = S.y x' ℓ (s + j + 1) := by
  intro ℓ
  induction ℓ with
  | zero => intro _ j hj; simp only [y, hx j hj]
  | succ ℓ ih =>
    intro hℓ j hj
    have hy := ih (by omega)
    have hst : ∀ i ≤ k, S.h x (ℓ + 1) (s + i) = S.h x' (ℓ + 1) (s + i) := by
      intro i
      induction i with
      | zero => exact fun _ => hh ℓ (by omega)
      | succ i it =>
        intro hi
        rw [← add_assoc, h_succ, h_succ, it (by omega), Nat.add_sub_cancel, hy i (by omega)]
    rw [y_succ, y_succ, hy j hj, add_assoc, hst (j + 1) (by omega)]

theorem segment_congr {x x' : ℕ → ℕ} {s ℓ : ℕ} :
    ∀ k, (∀ j < k, S.y x (ℓ - 1) (s + j + 1) = S.y x' (ℓ - 1) (s + j + 1)) →
      S.segment x ℓ s k = S.segment x' ℓ s k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [segment, segment_congr k fun j hj => h j (by omega), h k (by omega)]

end SSM

/-- The time before block `i`; block `0` is the first token. -/
def blockStart (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => 1 + i * N

/-- The length of block `i`. -/
def blockLength (N : ℕ) : ℕ → ℕ
  | 0 => 1
  | _ + 1 => N

theorem blockStart_succ (N i : ℕ) : blockStart N (i + 1) = blockStart N i + blockLength N i := by
  cases i with
  | zero => simp [blockStart, blockLength]
  | succ i => simp only [blockStart, blockLength]; ring

namespace SSM

variable {L d m : ℕ} (S : SSM L d m)

/-- The summary of layer `ℓ + 1` on block `i` of a stream: the composed affine map of the block.
-/
noncomputable def blockSummary (N : ℕ) (x : ℕ → ℕ) (ℓ i : ℕ) :
    Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) :=
  S.segment x (ℓ + 1) (blockStart N i) (blockLength N i)

/-- The state of a layer before block `i` is a function of its summaries on the earlier blocks. -/
theorem state_congr (N : ℕ) {x x' : ℕ → ℕ} (n i : ℕ)
    (h : ∀ ℓ < n, ∀ i' < i, S.blockSummary N x ℓ i' = S.blockSummary N x' ℓ i') :
    ∀ ℓ < n, S.h x (ℓ + 1) (blockStart N i) = S.h x' (ℓ + 1) (blockStart N i) := by
  induction i with
  | zero => intro _ _; rfl
  | succ i ih =>
    intro ℓ hℓ
    rw [blockStart_succ, scan_add, scan_add, ih (fun ℓ hℓ i' hi' => h ℓ hℓ i' (by omega)) ℓ hℓ]
    have := h ℓ hℓ i (by omega)
    simp only [blockSummary] at this
    rw [this]

/-- The summary of a layer on block `i` is a function of the tokens of the block and of the
summaries of the lower layers on the earlier blocks. -/
theorem blockSummary_congr (N : ℕ) {x x' : ℕ → ℕ} (ℓ i : ℕ)
    (hx : ∀ j < blockLength N i, x (blockStart N i + j + 1) = x' (blockStart N i + j + 1))
    (h : ∀ ℓ' < ℓ, ∀ i' < i, S.blockSummary N x ℓ' i' = S.blockSummary N x' ℓ' i') :
    S.blockSummary N x ℓ i = S.blockSummary N x' ℓ i := by
  refine S.segment_congr _ fun j hj => ?_
  rw [Nat.add_sub_cancel]
  exact S.y_congr hx (S.state_congr N ℓ i h) ℓ le_rfl j hj

/-- The outputs at the last time of block `i` are a function of the token at this time and of all
summaries of the blocks up to `i`. -/
theorem output_congr (N : ℕ) {x x' : ℕ → ℕ} (n i : ℕ)
    (hx : x (blockStart N (i + 1)) = x' (blockStart N (i + 1)))
    (h : ∀ ℓ < n, ∀ i' ≤ i, S.blockSummary N x ℓ i' = S.blockSummary N x' ℓ i') :
    ∀ ℓ ≤ n, S.y x ℓ (blockStart N (i + 1)) = S.y x' ℓ (blockStart N (i + 1)) := by
  have hst := S.state_congr N n (i + 1) fun ℓ hℓ i' hi' => h ℓ hℓ i' (by omega)
  intro ℓ
  induction ℓ with
  | zero => intro _; simp only [SSM.y, hx]
  | succ ℓ ih => intro hℓ; rw [S.y_succ, S.y_succ, ih (by omega), hst ℓ (by omega)]

end SSM

open Classical in
/-- Affine maps with entries in `V`. -/
theorem exists_summaries {d : ℕ} (V : Finset ℝ) {p : ℕ} (hV : V.card ≤ 2 ^ p) :
    ∃ W : Finset (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)),
      W.card ≤ 2 ^ ((d ^ 2 + d) * p) ∧
      ∀ q, (∀ i j, q.1 i j ∈ V) → (∀ i, q.2 i ∈ V) → q ∈ W := by
  refine ⟨((Fintype.piFinset fun _ : Fin d => Fintype.piFinset fun _ : Fin d => V) ×ˢ
    Fintype.piFinset fun _ : Fin d => V).image fun q => (Matrix.of q.1, q.2), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    simp only [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← pow_mul, ← pow_add, mul_comm _ p, pow_mul, sq]
    exact Nat.pow_le_pow_left hV _
  · intro q h1 h2
    refine Finset.mem_image.mpr ⟨(Matrix.of.symm q.1, q.2), ?_, rfl⟩
    simp only [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨h1, h2⟩

end SsmOneFamilyExplicit
