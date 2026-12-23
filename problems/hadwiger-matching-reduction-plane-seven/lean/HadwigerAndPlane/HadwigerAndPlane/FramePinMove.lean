import Mathlib
import HadwigerAndPlane.FramePeel
import HadwigerAndPlane.FramePinExtend

set_option autoImplicit false

/-!
# A violated tuple constraint is a move of the peeling

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: pin spaces and the rank modulo the pins (Section 4: "its rank modulo the
pins is the sum, over components and signs, of the dimensions of the spans of its classes in the
nominal quotients"), and the procedure. Definitions and proofs are ours, from mathlib alone; the
Lean code of the claim is not used.

* `rankModPins A C`: the dimension of the span of the classes of the columns of `C` in the quotient
  by the span of the pin basis `A`.
* `tupleEv`: the exact-image event of a tuple of nominal directions; `tupleRank`: its rank modulo
  the pins, summed over components and signs.
* `exists_pin_extension`: the extended pin state `p'` with ranks `rk p + tupleRank` holding the
  event inside the old pins.
* `tuple_mem_frameConstraints`, `violated_tuple_is_move`: a tuple constraint of positive rank,
  in particular a violated one, is a move `(tupleEv, tupleRank, p') ∈ frameConstraints p`;
  `tuple_automatic_or_inconsistent`: a constraint of rank `0` holds on all of `Pin p` or on
  none of it.
* `leaf_minentropy_tuple`: a leaf of the peeling over `frameConstraints` satisfies
  eq:leaf-minentropy for every tuple constraint of the paper.
-/

namespace HadwigerAndPlane

open Matrix

section RankModPins

variable {K : Type*} [Field K] {k : Type*} [Fintype k]

/-- The rank of a tuple of nominal directions `C` modulo the pins spanned by the columns of `A`
(Section 4): the dimension of the span of the classes of the columns of `C` in the nominal quotient
by the pin space. -/
noncomputable def rankModPins {r : ℕ} {u : Type*} (A : Matrix k (Fin r) K) (C : Matrix k u K) : ℕ :=
  Module.finrank K
    (Submodule.span K (Set.range ((Submodule.span K (Set.range A.col)).mkQ ∘ C.col)))

/-- Dimension count for the image of a submodule `W ≥ D` in the quotient by `D`. -/
theorem finrank_map_mkQ_add {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (D W : Submodule K V) (hDW : D ≤ W) :
    Module.finrank K (W.map D.mkQ) + Module.finrank K D = Module.finrank K W := by
  have h := LinearMap.finrank_range_add_finrank_ker (D.mkQ.domRestrict W)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at h
  rw [← h, (Submodule.comapSubtypeEquivOfLe hDW).finrank_eq]

theorem linearIndependent_col_of_leftInv {r : ℕ} (A : Matrix k (Fin r) K)
    (A' : Matrix (Fin r) k K) (hA : A' * A = 1) : LinearIndependent K A.col := by
  rw [← Matrix.mulVec_injective_iff]
  intro x y hxy
  have := congrArg (A' *ᵥ ·) hxy
  simpa [Matrix.mulVec_mulVec, hA] using this

/-- With the rank read off: the pin basis is extended by exactly `rankModPins A C` columns. -/
theorem exists_pin_basis_extension_rank {u : Type*} [Finite u] {r : ℕ} (A : Matrix k (Fin r) K)
    (A' : Matrix (Fin r) k K) (hA : A' * A = 1) (C : Matrix k u K) :
    ∃ (σ : Fin (rankModPins A C) → u) (A₂ : Matrix k (Fin (r + rankModPins A C)) K)
      (A₂' : Matrix (Fin (r + rankModPins A C)) k K),
      A₂' * A₂ = 1 ∧ (∀ i, A₂.col (Fin.castAdd _ i) = A.col i) ∧
      (∀ j, A₂.col (Fin.natAdd r j) = C.col (σ j)) ∧
      (∀ j, C.col j ∈ Submodule.span K (Set.range A₂.col)) := by
  obtain ⟨s, σ, A₂, A₂', h1, h2, h3, h4, h5⟩ := exists_pin_basis_extension A A' hA C
  set D := Submodule.span K (Set.range A.col) with hD
  have hDr : Module.finrank K D = r := by
    rw [hD, finrank_span_eq_card (linearIndependent_col_of_leftInv A A' hA), Fintype.card_fin]
  have hspan : Submodule.span K (Set.range A₂.col) = D ⊔ Submodule.span K (Set.range C.col) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [h2 i]
        exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
      · rw [h3 j]
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨σ j, rfl⟩)
    · refine sup_le ?_ ?_
      · rw [hD, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [← h2 i]
        exact Submodule.subset_span ⟨_, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact h4 j
  have hmap : Submodule.span K (Set.range (D.mkQ ∘ C.col)) =
      (D ⊔ Submodule.span K (Set.range C.col)).map D.mkQ := by
    rw [Set.range_comp, Submodule.span_image, Submodule.map_sup, Submodule.mkQ_map_self,
      bot_sup_eq]
  have hs : rankModPins A C = s := by
    have e : rankModPins A C = Module.finrank K
        ((D ⊔ Submodule.span K (Set.range C.col)).map D.mkQ) := by
      rw [← hmap]
      rfl
    have key := finrank_map_mkQ_add D (D ⊔ Submodule.span K (Set.range C.col)) le_sup_left
    rw [← hspan] at key e
    rw [h5, hDr] at key
    omega
  subst hs
  exact ⟨σ, A₂, A₂', h1, h2, h3, h4⟩

/-- Columns in the span of a basis with a left inverse are recovered through it. -/
theorem mul_leftInv_mul_of_mem_span {r : ℕ} {u : Type*} (A : Matrix k (Fin r) K)
    (A' : Matrix (Fin r) k K) (hA : A' * A = 1) (C : Matrix k u K)
    (hC : ∀ j, C.col j ∈ Submodule.span K (Set.range A.col)) : A * (A' * C) = C := by
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun K).1 (hC j)
  have hCΛ : C = A * Matrix.of (fun i j => c j i) := by
    ext a j
    have := congrFun (hc j) a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    change C.col j a = _
    rw [← this, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.of_apply, mul_comm]; rfl
  rw [hCΛ, ← Matrix.mul_assoc A', hA, Matrix.one_mul]

omit [Fintype k] in
/-- Rank `0` modulo the pins: every column lies in the pin space. -/
theorem mem_span_of_rankModPins_eq_zero [FiniteDimensional K (k → K)] {r : ℕ} {u : Type*}
    (A : Matrix k (Fin r) K) (C : Matrix k u K) (h0 : rankModPins A C = 0) (j : u) :
    C.col j ∈ Submodule.span K (Set.range A.col) := by
  unfold rankModPins at h0
  rw [Submodule.finrank_eq_zero] at h0
  have hj : (Submodule.span K (Set.range A.col)).mkQ (C.col j) ∈ (⊥ : Submodule K _) := by
    rw [← h0]
    exact Submodule.subset_span ⟨j, rfl⟩
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hj
  exact hj

/-- The plus images of an extended basis `[A | C σ]` are the concatenated images. -/
theorem mul_extend_eq {n : Type*} {r s : ℕ} {u : Type*} (M : Matrix n k K) (A : Matrix k (Fin r) K)
    (C : Matrix k u K) (σ : Fin s → u) (A₂ : Matrix k (Fin (r + s)) K)
    (hcast : ∀ i, A₂.col (Fin.castAdd s i) = A.col i)
    (hnat : ∀ j, A₂.col (Fin.natAdd r j) = C.col (σ j))
    (B : Matrix n (Fin r) K) (Bc : Matrix n u K) (hB : M * A = B) (hBc : M * C = Bc) :
    M * A₂ = Matrix.of fun a => Fin.append (B a) (fun j => Bc a (σ j)) := by
  ext a i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · have hx : ∀ x, A₂ x (Fin.castAdd s i) = A x i := fun x => congrFun (hcast i) x
    simp only [Matrix.mul_apply, hx, Matrix.of_apply, Fin.append_left, ← hB]
  · have hx : ∀ x, A₂ x (Fin.natAdd r j) = C x (σ j) := fun x => congrFun (hnat j) x
    simp only [Matrix.mul_apply, hx, Matrix.of_apply, Fin.append_right, ← hBc]

end RankModPins

section ColCombExtend

variable {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W] {k : Type*} [Fintype k]

/-- The minus images of an extended basis `[A | C σ]` are the concatenated images. -/
theorem colComb_extend_eq {r s : ℕ} {u : Type*} (A : Matrix k (Fin r) F) (C : Matrix k u F)
    (σ : Fin s → u) (A₂ : Matrix k (Fin (r + s)) F)
    (hcast : ∀ i, A₂.col (Fin.castAdd s i) = A.col i)
    (hnat : ∀ j, A₂.col (Fin.natAdd r j) = C.col (σ j))
    (c : k → W) (b : Fin r → W) (bc : u → W) (hb : colComb A c = b) (hbc : colComb C c = bc) :
    colComb A₂ c = Fin.append b (fun j => bc (σ j)) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · have hx : ∀ x, A₂ x (Fin.castAdd s i) = A x i := fun x => congrFun (hcast i) x
    simp only [colComb_apply, hx, Fin.append_left, ← hb]
  · have hx : ∀ x, A₂ x (Fin.natAdd r j) = C x (σ j) := fun x => congrFun (hnat j) x
    simp only [colComb_apply, hx, Fin.append_right, ← hbc]

/-- `colComb` of a product. -/
theorem colComb_mul {r u : Type*} [Fintype r] (A : Matrix k r F) (Λ : Matrix r u F) (c : k → W) :
    colComb (A * Λ) c = colComb Λ (colComb A c) := by
  funext j
  simp only [colComb_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by rw [mul_comm]

end ColCombExtend

section TupleMove

variable {ι : Type*} {d h N : ℕ}

/-- The exact-image event of a tuple of nominal directions: plus directions `Cp e` with images
`Bc e` and minus directions `Cm e` with images `bc e` at every component. -/
noncomputable def tupleEv [Finite ι] (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2))
    {up um : ι → Type*} (Cp : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (up e) (ZMod 2))
    (Bc : ∀ e, Matrix (Fin N) (up e) (ZMod 2))
    (Cm : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (um e) (ZMod 2))
    (bc : ∀ e, um e → Fin N → ZMod 2) : Finset (FrameSpace h N E₁ E₂) :=
  (Set.toFinite {x : FrameSpace h N E₁ E₂ |
    ∀ e, CompEv (Cp e) (Bc e) (Cm e) (bc e) (x e).1}).toFinset

/-- The rank of a tuple modulo the pins of `p` (Section 4), summed over components and signs. -/
noncomputable def tupleRank [Fintype ι] (p : FramePin ι d h N) {up um : ι → Type*}
    (Cp : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (up e) (ZMod 2))
    (Cm : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (um e) (ZMod 2)) : ℕ :=
  ∑ e, rankModPins (p.Ap e) (Cp e) + ∑ e, rankModPins (p.Am e) (Cm e)

/-- (Section 4): a tuple constraint is reduced to a basis of its span modulo the pins; the extended
pin state `p'` has ranks `rp e + rankModPins` and `rm e + rankModPins`, its pins contain the old
pins and the tuple's directions, and the event inside the old pins lies inside the new pins. -/
theorem exists_pin_extension [Finite ι] (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2))
    [DecidableEq (FrameSpace h N E₁ E₂)] (p : FramePin ι d h N) {up um : ι → Type*}
    [∀ e, Finite (up e)] [∀ e, Finite (um e)]
    (Cp : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (up e) (ZMod 2))
    (Bc : ∀ e, Matrix (Fin N) (up e) (ZMod 2))
    (Cm : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (um e) (ZMod 2))
    (bc : ∀ e, um e → Fin N → ZMod 2) :
    ∃ p' : FramePin ι d h N,
      (∀ e, p'.rp e = p.rp e + rankModPins (p.Ap e) (Cp e) ∧
        p'.rm e = p.rm e + rankModPins (p.Am e) (Cm e) ∧
        Submodule.span (ZMod 2) (Set.range (p.Ap e).col) ≤
          Submodule.span (ZMod 2) (Set.range (p'.Ap e).col) ∧
        (∀ j, (Cp e).col j ∈ Submodule.span (ZMod 2) (Set.range (p'.Ap e).col)) ∧
        Submodule.span (ZMod 2) (Set.range (p.Am e).col) ≤
          Submodule.span (ZMod 2) (Set.range (p'.Am e).col) ∧
        (∀ j, (Cm e).col j ∈ Submodule.span (ZMod 2) (Set.range (p'.Am e).col))) ∧
      tupleEv E₁ E₂ Cp Bc Cm bc ∩ framePin E₁ E₂ p ⊆ framePin E₁ E₂ p' := by
  choose σp Ap₂ Ap₂' hAp₂ hcp hnp hsp using
    fun e => exists_pin_basis_extension_rank (p.Ap e) (p.Ap' e) (p.hAp e) (Cp e)
  choose σm Am₂ Am₂' hAm₂ hcm hnm hsm using
    fun e => exists_pin_basis_extension_rank (p.Am e) (p.Am' e) (p.hAm e) (Cm e)
  let p' : FramePin ι d h N :=
    { rp := fun e => p.rp e + rankModPins (p.Ap e) (Cp e)
      rm := fun e => p.rm e + rankModPins (p.Am e) (Cm e)
      Ap := Ap₂
      Ap' := Ap₂'
      hAp := hAp₂
      B := fun e => Matrix.of fun a => Fin.append (p.B e a) (fun j => Bc e a (σp e j))
      Am := Am₂
      Am' := Am₂'
      hAm := hAm₂
      b := fun e => Fin.append (p.b e) (fun j => bc e (σm e j)) }
  have hle : ∀ {r s : ℕ} (A : Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (Fin r) (ZMod 2))
      (A₂ : Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (Fin (r + s)) (ZMod 2)),
      (∀ i, A₂.col (Fin.castAdd s i) = A.col i) →
      Submodule.span (ZMod 2) (Set.range A.col) ≤ Submodule.span (ZMod 2) (Set.range A₂.col) := by
    intro r s A A₂ hc
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [← hc i]
    exact Submodule.subset_span ⟨_, rfl⟩
  refine ⟨p', fun e => ⟨rfl, rfl, hle _ _ (hcp e), hsp e, hle _ _ (hcm e), hsm e⟩, ?_⟩
  intro x hx
  rw [Finset.mem_inter] at hx
  obtain ⟨hxE, hxP⟩ := hx
  rw [tupleEv, Set.Finite.mem_toFinset] at hxE
  rw [framePin, Set.Finite.mem_toFinset] at hxP ⊢
  intro e
  obtain ⟨hEp, hEm⟩ := hxE e
  obtain ⟨hPp, hPm⟩ := hxP e
  exact ⟨mul_extend_eq _ _ _ _ _ (hcp e) (hnp e) _ _ hPp hEp,
    colComb_extend_eq _ _ _ _ (hcm e) (hnm e) _ _ _ hPm hEm⟩

/-- The rank of the extended pin state is the old rank plus the rank of the tuple modulo the
pins. -/
theorem framePinRank_of_extension [Fintype ι] (p p' : FramePin ι d h N) {up um : ι → Type*}
    (Cp : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (up e) (ZMod 2))
    (Cm : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (um e) (ZMod 2))
    (hp : ∀ e, p'.rp e = p.rp e + rankModPins (p.Ap e) (Cp e))
    (hm : ∀ e, p'.rm e = p.rm e + rankModPins (p.Am e) (Cm e)) :
    framePinRank p' = framePinRank p + tupleRank p Cp Cm := by
  simp only [framePinRank, tupleRank, hp, hm, Finset.sum_add_distrib]
  ring

theorem tuple_mem_frameConstraints [Fintype ι] (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2))
    [DecidableEq (FrameSpace h N E₁ E₂)] (p : FramePin ι d h N) {up um : ι → Type*}
    [∀ e, Finite (up e)] [∀ e, Finite (um e)]
    (Cp : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (up e) (ZMod 2))
    (Bc : ∀ e, Matrix (Fin N) (up e) (ZMod 2))
    (Cm : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (um e) (ZMod 2))
    (bc : ∀ e, um e → Fin N → ZMod 2) (ht : 1 ≤ tupleRank p Cp Cm) :
    ∃ p' : FramePin ι d h N,
      (tupleEv E₁ E₂ Cp Bc Cm bc, tupleRank p Cp Cm, p') ∈ frameConstraints E₁ E₂ p := by
  obtain ⟨p', hp', hsub⟩ := exists_pin_extension E₁ E₂ p Cp Bc Cm bc
  exact ⟨p', ht, framePinRank_of_extension p p' Cp Cm (fun e => (hp' e).1)
    (fun e => (hp' e).2.1), hsub⟩

/-- Section 4: a tuple constraint of rank `0` modulo the pins is automatic (holds on all of `Pin p`)
or inconsistent (holds nowhere on `Pin p`). -/
theorem tuple_automatic_or_inconsistent [Fintype ι] (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2))
    [DecidableEq (FrameSpace h N E₁ E₂)] (p : FramePin ι d h N) {up um : ι → Type*}
    (Cp : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (up e) (ZMod 2))
    (Bc : ∀ e, Matrix (Fin N) (up e) (ZMod 2))
    (Cm : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (um e) (ZMod 2))
    (bc : ∀ e, um e → Fin N → ZMod 2) (h0 : tupleRank p Cp Cm = 0) :
    framePin E₁ E₂ p ⊆ tupleEv E₁ E₂ Cp Bc Cm bc ∨
      tupleEv E₁ E₂ Cp Bc Cm bc ∩ framePin E₁ E₂ p = ∅ := by
  have h0p : ∀ e, rankModPins (p.Ap e) (Cp e) = 0 := fun e => by
    have := Finset.sum_eq_zero_iff.1 (Nat.eq_zero_of_add_eq_zero_right h0) e (Finset.mem_univ e)
    exact this
  have h0m : ∀ e, rankModPins (p.Am e) (Cm e) = 0 := fun e => by
    have := Finset.sum_eq_zero_iff.1 (Nat.eq_zero_of_add_eq_zero_left h0) e (Finset.mem_univ e)
    exact this
  have hCp : ∀ e, p.Ap e * (p.Ap' e * Cp e) = Cp e := fun e =>
    mul_leftInv_mul_of_mem_span _ _ (p.hAp e) _ (mem_span_of_rankModPins_eq_zero _ _ (h0p e))
  have hCm : ∀ e, p.Am e * (p.Am' e * Cm e) = Cm e := fun e =>
    mul_leftInv_mul_of_mem_span _ _ (p.hAm e) _ (mem_span_of_rankModPins_eq_zero _ _ (h0m e))
  -- on `Pin p` the event is a constant proposition
  have key : ∀ x ∈ framePin E₁ E₂ p, (x ∈ tupleEv E₁ E₂ Cp Bc Cm bc ↔
      ∀ e, p.B e * (p.Ap' e * Cp e) = Bc e ∧ colComb (p.Am' e * Cm e) (p.b e) = bc e) := by
    intro x hx
    rw [framePin, Set.Finite.mem_toFinset] at hx
    rw [tupleEv, Set.Finite.mem_toFinset]
    refine forall_congr' fun e => ?_
    obtain ⟨hPp, hPm⟩ := hx e
    change PlusEv _ _ _ ∧ MinusEv _ _ _ ↔ _
    unfold PlusEv at hPp ⊢
    unfold MinusEv at hPm ⊢
    conv_lhs => rw [← hCp e, ← hCm e]
    rw [← Matrix.mul_assoc _ (p.Ap e), hPp, colComb_mul (p.Am e), hPm]
  by_cases hQ : ∀ e, p.B e * (p.Ap' e * Cp e) = Bc e ∧ colComb (p.Am' e * Cm e) (p.b e) = bc e
  · exact Or.inl fun x hx => (key x hx).2 hQ
  · refine Or.inr (Finset.eq_empty_of_forall_notMem fun x hx => ?_)
    rw [Finset.mem_inter] at hx
    exact hQ ((key x hx.2).1 hx.1)

theorem violated_tuple_is_move [Fintype ι] (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2))
    [DecidableEq (FrameSpace h N E₁ E₂)] (p : FramePin ι d h N) {up um : ι → Type*}
    [∀ e, Finite (up e)] [∀ e, Finite (um e)]
    (Cp : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (up e) (ZMod 2))
    (Bc : ∀ e, Matrix (Fin N) (up e) (ZMod 2))
    (Cm : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (um e) (ZMod 2))
    (bc : ∀ e, um e → Fin N → ZMod 2) {σ : FrameSpace h N E₁ E₂ → ℝ} (hσ : ∀ x, 0 ≤ σ x)
    {ζ : ℝ} (S : Finset (FrameSpace h N E₁ E₂))
    (hviol : (2 : ℝ) ^ (-(1 - ζ) * (tupleRank p Cp Cm : ℝ) * N) * ∑ x ∈ S, σ x <
      ∑ x ∈ S ∩ tupleEv E₁ E₂ Cp Bc Cm bc, σ x) :
    1 ≤ tupleRank p Cp Cm ∧ ∃ p' : FramePin ι d h N,
      (tupleEv E₁ E₂ Cp Bc Cm bc, tupleRank p Cp Cm, p') ∈ frameConstraints E₁ E₂ p := by
  have ht : 1 ≤ tupleRank p Cp Cm := by
    by_contra hlt
    have h0 : tupleRank p Cp Cm = 0 := by omega
    rw [h0] at hviol
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.rpow_zero, one_mul] at hviol
    exact absurd hviol (not_lt.2 (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
      fun x _ _ => hσ x))
  exact ⟨ht, tuple_mem_frameConstraints E₁ E₂ p Cp Bc Cm bc ht⟩

/-- eq:leaf-minentropy for the tuple constraints of the paper: a leaf of the peeling over
`frameConstraints` violates no exact-image tuple constraint, with the paper's nominal rank. -/
theorem leaf_minentropy_tuple [Fintype ι] (E₁ E₂ : ι → Matrix (Fin d) (Fin d) (ZMod 2))
    [DecidableEq (FrameSpace h N E₁ E₂)] {σ : FrameSpace h N E₁ E₂ → ℝ} (hσ : ∀ x, 0 ≤ σ x)
    {ζ : ℝ} {S : Finset (FrameSpace h N E₁ E₂)} {p : FramePin ι d h N}
    (hleaf : IsPeelLeaf σ framePinRank (framePin E₁ E₂) (frameConstraints E₁ E₂) ζ N S p)
    {up um : ι → Type*} [∀ e, Finite (up e)] [∀ e, Finite (um e)]
    (Cp : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (up e) (ZMod 2))
    (Bc : ∀ e, Matrix (Fin N) (up e) (ZMod 2))
    (Cm : ∀ e, Matrix ((Fin d ⊕ Fin h) ⊕ (Fin d ⊕ Fin h)) (um e) (ZMod 2))
    (bc : ∀ e, um e → Fin N → ZMod 2) :
    ∑ x ∈ S ∩ tupleEv E₁ E₂ Cp Bc Cm bc, σ x ≤
      (2 : ℝ) ^ (-(1 - ζ) * (tupleRank p Cp Cm : ℝ) * N) * ∑ x ∈ S, σ x := by
  by_contra hv
  obtain ⟨_, p', hc⟩ := violated_tuple_is_move E₁ E₂ p Cp Bc Cm bc hσ S (not_le.1 hv)
  exact hv (hleaf.2.2 _ hc)

end TupleMove

end HadwigerAndPlane
