import RotaBinary.ComplementUnitFrame

/-!
# Frames over the alphabet of coordinate vectors and `J`

**The alphabet.** The seven vectors `e_0, ..., e_5, J` of `𝔽₂⁶` have the single relation
`J = e_0 + ... + e_5`, so a basis made of them omits exactly one: the coordinate basis `e` omits
`J` (`alphabetBasis none`), and `uJ_s` omits `e_s` (`alphabetBasis (some s) = allOnesRowAt s`).
The frame `alphabetFrame b` is `(J - I, B_(b 0), ..., B_(b 3))`. Its rows are pairwise distinct
as sets exactly when the labels `b` are injective (`alphabetFrame_rows_ne`).

**The parity law.** For a set `S` of odd size the functional `x ↦ ∑_(d ∈ S) x_d` kills `J - e_a` for
`a ∈ S` (`sum_complementBasis_eq_zero`), takes the value `1` at `J` and at `e_t` for `t ∈ S`. Every
set of at most four coordinates and every alphabet vector have such an `S`
(`exists_odd_superset_sum_unitOrOnes`), so at most four vectors of `J - I` and one alphabet vector
are independent (`linearIndependent_snoc_complementBasis_unitOrOnes`): three vectors of `J - I`
generate neither a unit vector nor `J`. This puts every frame with injective labels in the remainder
of `R2' 5` (`remainderSix_alphabetFrame`).

**The two count laws on the whole class.** When no three labels are equal, every coordinate is held
by a row other than any given row, and at row `0` the windows holding `J` form a nonempty proper
set; the window counts `false_of_unitOrOnes_windows` and `false_of_complement_unitOrOnes_windows`
then exclude a chain at every row (`not_codimTwoChain_alphabetFrame`).

**Placement.** The frame `(J - I, uJ_0, uJ_1, uJ_2, uJ_3)` (`allOnesQuadFrame`) is placed with the
normals of the path `4 - 0 - 1 - 2 - 3 - 5` rooted at `4` (`allOnesQuadFrame_placed`). A permutation
`π` of the coordinates carries `alphabetFrame b` to `alphabetFrame (Option.map π ∘ b)`
(`alphabetFrame_relabel`), and the symmetric group is transitive on injective labels, so every
frame with injective labels is in the orbit of `allOnesQuadFrame` (no label `none`) or of
`complementUnitFrame` (one label `none`, after a renumbering of the rows), and is placed
(`exists_columnNormal_alphabetFrame`, `exists_columnNormal_of_alphabetFrame`).

## decide sites

The fixed labels: `quadLabels_injective`. The fixed placement: `allOnesQuadPlacement` (inverse laws
of five fixed permutations), `allOnesQuadParent_depth`, `allOnesQuad_orth`,
`allOnesQuadLeftInverse_spec`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset Submodule

/-- The basis over the alphabet `{e_0, ..., e_5, J}` labelled by the omitted vector: `none` for the
coordinate basis, `some s` for the coordinate basis with `e_s` replaced by `J`. -/
def alphabetBasis : Option (Fin 6) → Fin 6 → Fin 6 → ZMod 2
  | none => fun k => Pi.single k 1
  | some s => allOnesRowAt s

/-- The kind of the vector `k` of the basis labelled `o`: `none` for `J`, `some t` for `e_t`. -/
def alphabetKind : Option (Fin 6) → Fin 6 → Option (Fin 6)
  | none, k => some k
  | some s, k => if k = s then none else some k

/-- The frame `(J - I, B_(b 0), B_(b 1), B_(b 2), B_(b 3))` over the alphabet. -/
def alphabetFrame (b : Fin 4 → Option (Fin 6)) : Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  vecCons complementBasis fun j => alphabetBasis (b j)

theorem alphabetFrame_zero (b : Fin 4 → Option (Fin 6)) : alphabetFrame b 0 = complementBasis :=
  rfl

theorem alphabetFrame_succ (b : Fin 4 → Option (Fin 6)) (j : Fin 4) :
    alphabetFrame b j.succ = alphabetBasis (b j) :=
  rfl

theorem alphabetBasis_eq_unitOrOnes (o : Option (Fin 6)) (k : Fin 6) :
    alphabetBasis o k = unitOrOnes (alphabetKind o k) := by
  rcases o with _ | s
  · rfl
  · simp only [alphabetBasis, alphabetKind, allOnesRowAt]
    split_ifs <;> rfl

/-- The kinds of the rows `1, ..., 4` of `alphabetFrame b`. -/
def frameKind (b : Fin 4 → Option (Fin 6)) : Fin 5 → Fin 6 → Option (Fin 6) :=
  vecCons (fun k => some k) fun j => alphabetKind (b j)

theorem alphabetFrame_eq_unitOrOnes (b : Fin 4 → Option (Fin 6)) (i : Fin 5) (hi : i ≠ 0)
    (k : Fin 6) : alphabetFrame b i k = unitOrOnes (frameKind b i k) := by
  cases i using Fin.cases with
  | zero => exact absurd rfl hi
  | succ j =>
    rw [alphabetFrame_succ, alphabetBasis_eq_unitOrOnes]
    rfl

/-- A row of the alphabet holds `e_t` at the place `t` unless it is `uJ_t`. -/
theorem alphabetBasis_self_of_ne (o : Option (Fin 6)) (t : Fin 6) (h : o ≠ some t) :
    alphabetBasis o t = Pi.single t 1 := by
  rcases o with _ | s
  · rfl
  · have hts : t ≠ s := fun e => h (by rw [e])
    exact allOnesRowAt_of_ne hts

theorem exists_ne_ne (t k : Fin 6) : ∃ d : Fin 6, d ≠ t ∧ d ≠ k := by
  by_contra hno
  push Not at hno
  have hsub : (univ : Finset (Fin 6)) ⊆ {t, k} := by
    intro d _
    by_cases hd : d = t
    · simp [hd]
    · simp [hno d hd]
  have h1 := card_le_card hsub
  rw [card_univ, Fintype.card_fin] at h1
  have h2 : ({t, k} : Finset (Fin 6)).card ≤ 2 := card_le_two
  omega

theorem unitOrOnes_injective : Function.Injective unitOrOnes := by
  intro o o' h
  rcases o with _ | t <;> rcases o' with _ | t'
  · rfl
  · obtain ⟨d, hd⟩ := exists_ne t'
    have h1 := congrFun h d
    simp [unitOrOnes, hd] at h1
  · obtain ⟨d, hd⟩ := exists_ne t
    have h1 := congrFun h d
    simp [unitOrOnes, hd] at h1
  · have h1 := congrFun h t
    by_contra hne
    have htt : t ≠ t' := fun e => hne (by rw [e])
    simp [unitOrOnes, htt] at h1

/-- A vector of `J - I` is no vector of the alphabet. -/
theorem complementBasis_ne_unitOrOnes (k : Fin 6) (o : Option (Fin 6)) :
    complementBasis k ≠ unitOrOnes o := by
  intro h
  rcases o with _ | t
  · have h1 := congrFun h k
    simp [complementBasis, unitOrOnes] at h1
  · obtain ⟨d, hdt, hdk⟩ := exists_ne_ne t k
    have h1 := congrFun h d
    simp [complementBasis, unitOrOnes, hdt, hdk] at h1

theorem alphabetKind_some_ne (s k : Fin 6) : alphabetKind (some s) k ≠ some s := by
  simp only [alphabetKind]
  split_ifs with h
  · simp
  · simpa using h

/-- Two bases of the alphabet with different labels differ as sets. -/
theorem alphabetBasis_rows_ne {o o' : Option (Fin 6)} (h : o ≠ o') :
    ∃ k, ∀ k', alphabetBasis o k ≠ alphabetBasis o' k' := by
  suffices hk : ∃ k, ∀ k', alphabetKind o k ≠ alphabetKind o' k' by
    obtain ⟨k, hk⟩ := hk
    refine ⟨k, fun k' => ?_⟩
    rw [alphabetBasis_eq_unitOrOnes, alphabetBasis_eq_unitOrOnes]
    exact unitOrOnes_injective.ne (hk k')
  rcases o with _ | s <;> rcases o' with _ | s'
  · exact absurd rfl h
  · exact ⟨s', fun k' e => alphabetKind_some_ne s' k' e.symm⟩
  · refine ⟨s, fun k' => ?_⟩
    simp [alphabetKind]
  · have hss : s ≠ s' := fun e => h (by rw [e])
    refine ⟨s', fun k' e => alphabetKind_some_ne s' k' ?_⟩
    rw [← e]
    simp [alphabetKind, Ne.symm hss]

/-- **The rows of a frame with injective labels are pairwise distinct as sets.** -/
theorem alphabetFrame_rows_ne (b : Fin 4 → Option (Fin 6)) (hb : Function.Injective b) :
    ∀ i j : Fin 5, i ≠ j → ∃ k, ∀ k', alphabetFrame b i k ≠ alphabetFrame b j k' := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact absurd rfl hij
    | succ j =>
      refine ⟨0, fun k' => ?_⟩
      rw [alphabetFrame_zero, alphabetFrame_succ, alphabetBasis_eq_unitOrOnes]
      exact complementBasis_ne_unitOrOnes _ _
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      refine ⟨0, fun k' => ?_⟩
      rw [alphabetFrame_zero, alphabetFrame_succ, alphabetBasis_eq_unitOrOnes]
      exact (complementBasis_ne_unitOrOnes _ _).symm
    | succ j =>
      have hb' : b i ≠ b j := fun e => hij (by rw [hb e])
      obtain ⟨k, hk⟩ := alphabetBasis_rows_ne hb'
      exact ⟨k, fun k' => by rw [alphabetFrame_succ, alphabetFrame_succ]; exact hk k'⟩

/-- **The parity law**: for `S` of odd size and `a ∈ S` the coordinates of `J - e_a` on `S` sum to
zero. -/
theorem sum_complementBasis_eq_zero {N : ℕ} (S : Finset (Fin N)) (hS : Odd S.card) {a : Fin N}
    (ha : a ∈ S) : ∑ d ∈ S, complementBasis a d = 0 := by
  have h : ∀ d, complementBasis a d = 1 - (Pi.single a (1 : ZMod 2) : Fin N → ZMod 2) d := by
    intro d
    by_cases hd : d = a
    · subst hd
      simp [complementBasis]
    · simp [complementBasis, hd]
  rw [sum_congr rfl fun d _ => h d, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
    (ZMod.natCast_eq_one_iff_odd).2 hS]
  simp [Pi.single_apply, ha]

/-- Every set of at most four coordinates lies in a set `S` of odd size on which the coordinates
of a given alphabet vector sum to one. -/
theorem exists_odd_superset_sum_unitOrOnes (R : Finset (Fin 6)) (hR : R.card ≤ 4)
    (o : Option (Fin 6)) :
    ∃ S : Finset (Fin 6), R ⊆ S ∧ Odd S.card ∧ ∑ d ∈ S, unitOrOnes o d = 1 := by
  classical
  set R' : Finset (Fin 6) := o.elim R fun t => insert t R with hR'
  have hRR' : R ⊆ R' := by
    rcases o with _ | t
    · exact subset_rfl
    · exact subset_insert t R
  have hc : R'.card ≤ 5 := by
    rcases o with _ | t
    · change R.card ≤ 5
      omega
    · exact (card_insert_le t R).trans (by omega)
  have key : ∀ S : Finset (Fin 6), R' ⊆ S → Odd S.card → ∑ d ∈ S, unitOrOnes o d = 1 := by
    intro S hS hodd
    rcases o with _ | t
    · simp only [unitOrOnes]
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact (ZMod.natCast_eq_one_iff_odd).2 hodd
    · have ht : t ∈ S := hS (mem_insert_self t R)
      simp [unitOrOnes, Pi.single_apply, ht]
  rcases Nat.even_or_odd R'.card with he | ho
  · obtain ⟨z, hz⟩ : ∃ z, z ∉ R' := by
      by_contra hno
      push Not at hno
      have h1 := card_le_card (fun x (_ : x ∈ (univ : Finset (Fin 6))) => hno x)
      rw [card_univ, Fintype.card_fin] at h1
      omega
    refine ⟨insert z R', hRR'.trans (subset_insert z R'), ?_, key _ (subset_insert z R') ?_⟩ <;>
      rw [card_insert_of_notMem hz] <;> exact he.add_one
  · exact ⟨R', hRR', ho, key R' subset_rfl ho⟩

/-- **At most four vectors of `J - I` and one alphabet vector are independent.** -/
theorem linearIndependent_snoc_complementBasis_unitOrOnes {k : ℕ} (hk : k ≤ 4) (a : Fin k → Fin 6)
    (ha : Function.Injective a) (o : Option (Fin 6)) :
    LinearIndependent (ZMod 2) (Fin.snoc (α := fun _ => Fin 6 → ZMod 2)
      (fun t => complementBasis (a t)) (unitOrOnes o)) := by
  classical
  have hR : (univ.image a).card ≤ 4 := by
    have := card_image_le (s := (univ : Finset (Fin k))) (f := a)
    rw [card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨S, hRS, hodd, hsum⟩ := exists_odd_superset_sum_unitOrOnes _ hR o
  rw [linearIndependent_finSnoc]
  refine ⟨(linearIndependent_complementBasis ⟨3, rfl⟩).comp a ha, fun hmem => ?_⟩
  let φ : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    ∑ d ∈ S, LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 6 => ZMod 2) d
  have hφ : ∀ v, φ v = ∑ d ∈ S, v d := by
    intro v
    simp [φ]
  have hle : span (ZMod 2) (Set.range fun t => complementBasis (a t)) ≤ LinearMap.ker φ := by
    rw [span_le]
    rintro _ ⟨t, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ]
    exact sum_complementBasis_eq_zero S hodd (hRS (mem_image_of_mem a (mem_univ t)))
  have h1 := hle hmem
  rw [LinearMap.mem_ker, hφ, hsum] at h1
  exact one_ne_zero h1

theorem linearIndependent_alphabetBasis (o : Option (Fin 6)) :
    LinearIndependent (ZMod 2) (alphabetBasis o) := by
  rcases o with _ | s
  · exact Pi.linearIndependent_single_one (Fin 6) (ZMod 2)
  · exact linearIndependent_allOnesRowAt s

/-- **A frame with injective labels lies in the remainder of `R2' 5`.** -/
theorem remainderSix_alphabetFrame (b : Fin 4 → Option (Fin 6)) (hb : Function.Injective b) :
    RemainderSix (alphabetFrame b) := by
  have hker : ∀ P : Matrix (Fin 6) (Fin 6) (ZMod 2), P.det ≠ 0 →
      LinearMap.ker (Matrix.mulVecLin P) = ⊥ := fun P hP =>
    Matrix.ker_mulVecLin_eq_bot_iff.2 fun v hv => Matrix.eq_zero_of_mulVec_eq_zero hP hv
  refine ⟨fun i => ?_, fun P hP π hW => ?_, fun e P hP π hW => ?_, fun e c π h => ?_⟩
  · cases i using Fin.cases with
    | zero => exact linearIndependent_complementBasis ⟨3, rfl⟩
    | succ j => exact linearIndependent_alphabetBasis (b j)
  · have hli := linearIndependent_snoc_complementBasis_unitOrOnes (k := 3) (by norm_num)
      (fun t => π 0 (Fin.castAdd 3 t)) ((π 0).injective.comp (Fin.castAdd_injective 3 3))
      (alphabetKind (b 0) (π 1 (Fin.castAdd 3 0)))
    refine false_of_independent_support (Fin.castAdd 3 : Fin 3 → Fin 6) _
      (hli.map' (Matrix.mulVecLin P) (hker P hP)) fun i y hy => ?_
    have hy3 : 3 ≤ (y : ℕ) := by
      by_contra hlt
      exact hy ⟨y, by omega⟩ (Fin.ext rfl)
    have hys : y = Fin.natAdd 3 (⟨(y : ℕ) - 3, by omega⟩ : Fin 3) := Fin.ext (by simp; omega)
    rw [hys]
    induction i using Fin.lastCases with
    | last =>
      simp only [Function.comp_apply, Fin.snoc_last, Matrix.mulVecLin_apply]
      rw [← alphabetBasis_eq_unitOrOnes]
      exact hW 1 0 _
    | cast t =>
      simp only [Function.comp_apply, Fin.snoc_castSucc, Matrix.mulVecLin_apply]
      exact hW 0 t _
  · have hli := linearIndependent_snoc_complementBasis_unitOrOnes (k := 2) (by norm_num)
      (fun t => π 0 (e.symm (0, t))) (fun t t' htt => by simpa using htt)
      (alphabetKind (b 0) (π 1 (e.symm (0, 0))))
    refine false_of_independent_support (fun t : Fin 2 => e.symm (0, t)) _
      (hli.map' (Matrix.mulVecLin P) (hker P hP)) fun i y hy => ?_
    have hlev : (0 : Fin 3) < (e y).1 := by
      by_contra hle
      have h0 : (e y).1 = 0 := Fin.le_zero_iff.1 (not_lt.1 hle)
      exact hy (e y).2 (by rw [← h0, Prod.mk.eta, Equiv.symm_apply_apply])
    induction i using Fin.lastCases with
    | last =>
      simp only [Function.comp_apply, Fin.snoc_last, Matrix.mulVecLin_apply]
      rw [← alphabetBasis_eq_unitOrOnes]
      exact hW 1 0 0 y hlev
    | cast t =>
      simp only [Function.comp_apply, Fin.snoc_castSucc, Matrix.mulVecLin_apply]
      exact hW 0 0 t y hlev
  · have hcard : 1 < ((univ : Finset (Fin 2)).image e)ᶜ.card := by
      rw [card_compl, Fintype.card_fin]
      have := card_image_le (s := (univ : Finset (Fin 2))) (f := e)
      rw [card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨j1, h1, j2, h2, h12⟩ := one_lt_card.1 hcard
    have hout : ∀ j0, j0 ∈ ((univ : Finset (Fin 2)).image e)ᶜ → ∀ j, e j ≠ j0 :=
      fun j0 hj0 j hj => (mem_compl.1 hj0) (mem_image.2 ⟨j, mem_univ _, hj⟩)
    exact false_of_rows_eq_of_ne_range _ (alphabetFrame_rows_ne b hb j1 j2 h12) c π
      (h j1 (hout j1 h1)) (h j2 (hout j2 h2))

/-- With no three equal labels, a row other than any given row holds `e_t`. -/
theorem exists_label_ne (b : Fin 4 → Option (Fin 6))
    (hb3 : ∀ o, (univ.filter fun j => b j = o).card ≤ 2) (t : Fin 6) (i0 : Fin 5) :
    ∃ j : Fin 4, j.succ ≠ i0 ∧ b j ≠ some t := by
  by_contra hno
  push Not at hno
  have h1 : (univ.filter fun j : Fin 4 => j.succ = i0).card ≤ 1 :=
    card_le_one.2 fun x hx y hy =>
      Fin.succ_injective _ ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
  have h2 : (univ.filter fun j : Fin 4 => ¬ j.succ = i0) ⊆ univ.filter fun j => b j = some t :=
    fun j hj => mem_filter.2 ⟨mem_univ _, hno j (mem_filter.1 hj).2⟩
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 4)))
    (fun j : Fin 4 => j.succ = i0)
  rw [card_univ, Fintype.card_fin] at h3
  have h4 := card_le_card h2
  have h5 := hb3 (some t)
  omega

/-- With no three equal labels, some row is `uJ_s`. -/
theorem exists_label_some (b : Fin 4 → Option (Fin 6))
    (hb3 : ∀ o, (univ.filter fun j => b j = o).card ≤ 2) : ∃ j s, b j = some s := by
  by_contra hno
  push Not at hno
  have hall : (univ.filter fun j => b j = none) = univ := by
    rw [filter_eq_self]
    intro j _
    rcases h : b j with _ | s
    · rfl
    · exact absurd h (hno j s)
  have h1 := hb3 none
  rw [hall, card_univ, Fintype.card_fin] at h1
  omega

/-- **No chain at row `0`** (the count with four alphabet rows). -/
theorem not_codimTwoChain_alphabetFrame_zero (b : Fin 4 → Option (Fin 6))
    (hb3 : ∀ o, (univ.filter fun j => b j = o).card ≤ 2) :
    ¬ CodimTwoChain (alphabetFrame b) 0 := by
  rintro ⟨Φ, σ0, hΦ, hker, hind⟩
  have hc : ∀ j : Fin 4,
      ((finSuccAboveEquiv (0 : Fin 5) j : {x : Fin 5 // x ≠ 0}) : Fin 5) = j.succ := by
    intro j
    simp only [finSuccAboveEquiv_apply]
    rfl
  refine false_of_unitOrOnes_windows Φ hΦ (fun j c => alphabetKind (b j) (σ0 j.succ c))
    (fun j c => ?_) (fun c => ?_) (fun t => ?_) ?_ ?_
  · have h := hker c j.succ (Fin.succ_ne_zero j)
    rwa [alphabetFrame_succ, alphabetBasis_eq_unitOrOnes] at h
  · have h := (linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 5))).2 (hind c)
    convert h using 1
    funext j
    simp only [Function.comp_apply]
    rw [hc j, alphabetFrame_succ, alphabetBasis_eq_unitOrOnes]
  · obtain ⟨j, -, hj⟩ := exists_label_ne b hb3 t 0
    refine ⟨(σ0 j.succ).symm t, ?_⟩
    have h := (hker ((σ0 j.succ).symm t) j.succ (Fin.succ_ne_zero j)).1
    rwa [Equiv.apply_symm_apply, alphabetFrame_succ, alphabetBasis_self_of_ne _ _ hj,
      mulVec_coord_apply] at h
  · obtain ⟨j, s, hjs⟩ := exists_label_some b hb3
    refine ⟨(σ0 j.succ).symm s, mem_filter.2 ⟨mem_univ _, j, ?_⟩⟩
    rw [Equiv.apply_symm_apply, hjs]
    simp [alphabetKind]
  · intro hD
    rw [eq_univ_iff_forall] at hD
    have hsub : (univ : Finset (Fin 6)) ⊆
        univ.image fun j : Fin 4 => (σ0 j.succ).symm ((b j).getD 0) := by
      intro c _
      obtain ⟨j, hj⟩ := (mem_filter.1 (hD c)).2
      refine mem_image.2 ⟨j, mem_univ _, ?_⟩
      rcases hbj : b j with _ | s
      · rw [hbj] at hj
        simp [alphabetKind] at hj
      · rw [hbj] at hj
        simp only [alphabetKind] at hj
        split_ifs at hj with hks
        · rw [Option.getD_some, ← hks, Equiv.symm_apply_apply]
    have h1 := card_le_card hsub
    have h2 := card_image_le (s := (univ : Finset (Fin 4)))
      (f := fun j : Fin 4 => (σ0 j.succ).symm ((b j).getD 0))
    rw [card_univ, Fintype.card_fin] at h1 h2
    omega

/-- **No chain at the rows `1, ..., 4`** (the count with `J - I` and three alphabet rows). -/
theorem not_codimTwoChain_alphabetFrame_of_ne_zero (b : Fin 4 → Option (Fin 6))
    (hb3 : ∀ o, (univ.filter fun j => b j = o).card ≤ 2) (i0 : Fin 5) (hi0 : i0 ≠ 0) :
    ¬ CodimTwoChain (alphabetFrame b) i0 := by
  rintro ⟨Φ, σ0, hΦ, hker, hind⟩
  have he0 : ((finSuccAboveEquiv i0 0 : {x // x ≠ i0}) : Fin 5) = 0 := by
    simp only [finSuccAboveEquiv_apply]
    exact Fin.succAbove_ne_zero_zero hi0
  have hes : ∀ j : Fin 3, ((finSuccAboveEquiv i0 j.succ : {x // x ≠ i0}) : Fin 5) ≠ 0 := by
    intro j h
    simp only [finSuccAboveEquiv_apply] at h
    apply Fin.succ_ne_zero j
    apply Fin.succAbove_right_injective (p := i0)
    rw [h, Fin.succAbove_ne_zero_zero hi0]
  refine false_of_complement_unitOrOnes_windows Φ hΦ (σ0 0)
    (fun j c => frameKind b (finSuccAboveEquiv i0 j.succ)
      (σ0 (finSuccAboveEquiv i0 j.succ) c))
    (fun c => hker c 0 (Ne.symm hi0)) (fun j c => ?_) (fun c => ?_) (fun t => ?_)
  · have h := hker c (finSuccAboveEquiv i0 j.succ) (finSuccAboveEquiv i0 j.succ).2
    rwa [alphabetFrame_eq_unitOrOnes _ _ (hes j)] at h
  · have h := (linearIndependent_equiv (finSuccAboveEquiv i0)).2 (hind c)
    convert h using 1
    funext j
    cases j using Fin.cases with
    | zero =>
      simp only [cons_val_zero, Function.comp_apply]
      rw [he0]
      rfl
    | succ j =>
      simp only [cons_val_succ, Function.comp_apply]
      exact (alphabetFrame_eq_unitOrOnes _ _ (hes j) _).symm
  · obtain ⟨j, hj0, hjt⟩ := exists_label_ne b hb3 t i0
    refine ⟨(σ0 j.succ).symm t, ?_⟩
    have h := (hker ((σ0 j.succ).symm t) j.succ hj0).1
    rwa [Equiv.apply_symm_apply, alphabetFrame_succ, alphabetBasis_self_of_ne _ _ hjt,
      mulVec_coord_apply] at h

/-- **The two count laws on the whole alphabet class**: with no three equal labels the frame has
no chain at any row. -/
theorem not_codimTwoChain_alphabetFrame (b : Fin 4 → Option (Fin 6))
    (hb3 : ∀ o, (univ.filter fun j => b j = o).card ≤ 2) (i0 : Fin 5) :
    ¬ CodimTwoChain (alphabetFrame b) i0 := by
  by_cases h : i0 = 0
  · subst h
    exact not_codimTwoChain_alphabetFrame_zero b hb3
  · exact not_codimTwoChain_alphabetFrame_of_ne_zero b hb3 i0 h

/-- **A frame with injective labels lies in the remainder after the chain law.** -/
theorem chainRemainderSix_alphabetFrame (b : Fin 4 → Option (Fin 6))
    (hb : Function.Injective b) : ChainRemainderSix (alphabetFrame b) := by
  refine ⟨remainderSix_alphabetFrame b hb, not_codimTwoChain_alphabetFrame b (fun o => ?_)⟩
  have h1 : (univ.filter fun j => b j = o).card ≤ 1 :=
    card_le_one.2 fun x hx y hy => hb ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
  omega

/-- The frame `(J - I, uJ_0, uJ_1, uJ_2, uJ_3)`: the complement basis and the coordinate basis with
`e_s` replaced by `J` for `s = 0, 1, 2, 3`. -/
def allOnesQuadFrame : Fin 5 → Fin 6 → Fin 6 → ZMod 2 :=
  ![complementBasis, allOnesRowAt 0, allOnesRowAt 1, allOnesRowAt 2, allOnesRowAt 3]

/-- The labels of `allOnesQuadFrame`. -/
def quadLabels : Fin 4 → Option (Fin 6) := ![some 0, some 1, some 2, some 3]

theorem allOnesQuadFrame_eq : allOnesQuadFrame = alphabetFrame quadLabels := by
  funext i
  fin_cases i <;> rfl

/-- The labels are distinct (decide site). -/
theorem quadLabels_injective : Function.Injective quadLabels := by
  decide

/-- **The frame `(J - I, uJ_0, uJ_1, uJ_2, uJ_3)` lies in the remainder after the chain law**, with
five pairwise distinct rows. -/
theorem chainRemainderSix_allOnesQuadFrame : ChainRemainderSix allOnesQuadFrame := by
  rw [allOnesQuadFrame_eq]
  exact chainRemainderSix_alphabetFrame _ quadLabels_injective

theorem allOnesQuadFrame_rows_ne : ∀ i j : Fin 5, i ≠ j →
    ∃ k, ∀ k', allOnesQuadFrame i k ≠ allOnesQuadFrame j k' := by
  rw [allOnesQuadFrame_eq]
  exact alphabetFrame_rows_ne _ quadLabels_injective

/-- The placement of `allOnesQuadFrame`: row `i` puts its vector `σ i c` into column `c`. -/
def allOnesQuadPlacement (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![5, 3, 0, 1, 4, 2], ![5, 2, 0, 4, 3, 1], ![2, 5, 3, 1, 0, 4],
    ![3, 2, 4, 5, 1, 0], ![1, 4, 5, 0, 2, 3]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![2, 3, 5, 1, 4, 0], ![2, 5, 1, 4, 3, 0], ![4, 3, 0, 2, 5, 1],
    ![5, 4, 1, 0, 2, 3], ![3, 0, 4, 5, 1, 2]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- The tree of the normals: the path `4 - 0 - 1 - 2 - 3 - 5` with root `4`; vertex `c` is the lower
end of the edge of column `c`. -/
def allOnesQuadParent : Fin 6 → Option (Fin 6) :=
  ![some 4, some 0, some 1, some 2, none, some 3]

/-- The depth of a vertex in the tree `allOnesQuadParent`. -/
def allOnesQuadDepth : Fin 6 → ℕ := ![1, 2, 3, 4, 0, 5]

/-- The parent lies one level higher (decide site). -/
theorem allOnesQuadParent_depth : ∀ x y : Fin 6,
    allOnesQuadParent x = some y → allOnesQuadDepth y < allOnesQuadDepth x := by
  decide

/-- Every entry of column `c` is killed by the edge vector of the vertex `c` (decide site). -/
theorem allOnesQuad_orth : ∀ (i : Fin 5) (c : Fin 6),
    ∑ j, edgeVec (some c) (allOnesQuadParent c) j *
      allOnesQuadFrame i (allOnesQuadPlacement i c) j = 0 := by
  decide

/-- A left inverse of column `c` of the placement: row `i` reads the coefficient of the entry of
row `i`. -/
def allOnesQuadLeftInverse (c : Fin 6) : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![1, 0, 1, 0, 0, 0],
      ![1, 0, 0, 1, 0, 0], ![1, 1, 0, 0, 0, 0]],
    ![![1, 0, 0, 1, 0, 0], ![1, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 1],
      ![0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0]],
    ![![1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0],
      ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 1]],
    ![![0, 1, 1, 0, 0, 0], ![0, 0, 1, 0, 1, 0], ![0, 1, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 1], ![1, 0, 1, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 1], ![1, 0, 0, 0, 0, 1],
      ![0, 1, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 1]],
    ![![0, 0, 1, 1, 0, 0], ![0, 1, 0, 1, 0, 0], ![0, 0, 0, 1, 1, 0],
      ![1, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0]]]
    : Fin 6 → Fin 5 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off column `c` (decide site). -/
theorem allOnesQuadLeftInverse_spec : ∀ (c : Fin 6) (i j : Fin 5),
    (allOnesQuadLeftInverse c *ᵥ allOnesQuadFrame i (allOnesQuadPlacement i c)) j =
      if i = j then 1 else 0 := by
  decide

theorem allOnesQuadPlacement_column_indep (c : Fin 6) :
    LinearIndependent (ZMod 2) fun i =>
      allOnesQuadFrame i (allOnesQuadPlacement i c) := by
  have hstd := (linearIndependent_iff_det_ne_zero (1 : Matrix (Fin 5) (Fin 5) (ZMod 2))).2
    (by rw [Matrix.det_one]; exact one_ne_zero)
  refine LinearIndependent.of_comp (Matrix.mulVecLin (allOnesQuadLeftInverse c)) ?_
  convert hstd using 1
  funext i j
  simp only [Function.comp_apply, Matrix.mulVecLin_apply]
  rw [Matrix.one_apply]
  exact allOnesQuadLeftInverse_spec c i j

/-- **The frame `(J - I, uJ_0, uJ_1, uJ_2, uJ_3)` is placed** with the normals of a rooted path. -/
theorem allOnesQuadFrame_placed :
    LinearIndependent (ZMod 2) (columnNormal allOnesQuadFrame allOnesQuadPlacement) :=
  linearIndependent_columnNormal_of_forest _ _ allOnesQuadParent allOnesQuadDepth
    allOnesQuadParent_depth 1 allOnesQuadPlacement_column_indep
    fun i c => allOnesQuad_orth i c

/-- A permutation of the coordinates sends `uJ_u` to `uJ_(π u)`, reordered by `π`. -/
theorem allOnesRowAt_relabel (π : Equiv.Perm (Fin 6)) (u k j : Fin 6) :
    allOnesRowAt (π u) (π k) j = allOnesRowAt u k (π.symm j) := by
  by_cases hku : k = u
  · simp [allOnesRowAt, hku]
  · have hku' : π k ≠ π u := fun h => hku (π.injective h)
    simp only [allOnesRowAt, if_neg hku, if_neg hku', Pi.single_apply, Equiv.symm_apply_eq]

/-- **A permutation of the coordinates acts on the labels**: `π` carries `alphabetFrame b` to
`alphabetFrame (Option.map π ∘ b)`, every row reordered by `π`. -/
theorem alphabetFrame_relabel (π : Equiv.Perm (Fin 6)) (b : Fin 4 → Option (Fin 6)) (i : Fin 5)
    (k j : Fin 6) :
    alphabetFrame (fun m => (b m).map π) i (π k) j = alphabetFrame b i k (π.symm j) := by
  cases i using Fin.cases with
  | zero =>
    simp only [alphabetFrame_zero, complementBasis, Equiv.symm_apply_eq]
  | succ m =>
    rw [alphabetFrame_succ, alphabetFrame_succ]
    rcases b m with _ | s
    · simp [alphabetBasis, Pi.single_apply, Equiv.symm_apply_eq]
    · exact allOnesRowAt_relabel π s k j

/-- Placements move along the action on the labels. -/
theorem exists_columnNormal_alphabetFrame_map (π : Equiv.Perm (Fin 6))
    (b : Fin 4 → Option (Fin 6))
    (h : ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (alphabetFrame b) σ)) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (alphabetFrame fun m => (b m).map π) σ) :=
  exists_columnNormal_of_relabel (alphabetFrame b) _ π (fun _ => π)
    (fun i k j => alphabetFrame_relabel π b i k j) h

theorem complementUnitFrame_eq_alphabetFrame :
    complementUnitFrame = alphabetFrame ![none, some 0, some 1, some 2] := by
  funext i
  fin_cases i <;> rfl

/-- **Every frame with injective labels is placed**: with no label `none` it is in the orbit of
`allOnesQuadFrame`, with one label `none` (after a renumbering of the rows) in the orbit of
`complementUnitFrame`. -/
theorem exists_columnNormal_alphabetFrame (b : Fin 4 → Option (Fin 6))
    (hb : Function.Injective b) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (alphabetFrame b) σ) := by
  classical
  by_cases hn : ∃ m, b m = none
  · obtain ⟨m, hm⟩ := hn
    apply exists_columnNormal_of_perm_rows _ (Equiv.swap (0 : Fin 4).succ m.succ)
    have hrow : (fun i => alphabetFrame b (Equiv.swap (0 : Fin 4).succ m.succ i)) =
        alphabetFrame (b ∘ Equiv.swap 0 m) := by
      funext i
      cases i using Fin.cases with
      | zero =>
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero 0).symm (Fin.succ_ne_zero m).symm]
        rfl
      | succ j =>
        rw [(Fin.succ_injective 4).swap_apply]
        rfl
    rw [hrow]
    have hb' : Function.Injective (b ∘ Equiv.swap 0 m) := hb.comp (Equiv.swap 0 m).injective
    have hb0 : (b ∘ Equiv.swap 0 m) 0 = none := by
      simp [Equiv.swap_apply_left, hm]
    have hf : ∀ j : Fin 3, (b ∘ Equiv.swap 0 m) j.succ =
        some (((b ∘ Equiv.swap 0 m) j.succ).getD 0) := by
      intro j
      rcases h : (b ∘ Equiv.swap 0 m) j.succ with _ | s
      · exact absurd (hb' (h.trans hb0.symm)) (Fin.succ_ne_zero j)
      · rfl
    have hfinj : Function.Injective fun j : Fin 3 => ((b ∘ Equiv.swap 0 m) j.succ).getD 0 :=
      fun x y hxy =>
        Fin.succ_injective _ (hb' ((hf x).trans ((congrArg some hxy).trans (hf y).symm)))
    obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
      (fun j : Fin 3 => (Fin.castLE (by norm_num : 3 ≤ 6) j : Fin 6)) _
      (Fin.castLE_injective (by norm_num : 3 ≤ 6)) hfinj
    have heq : b ∘ Equiv.swap 0 m = fun j => ((![none, some 0, some 1, some 2] :
        Fin 4 → Option (Fin 6)) j).map π := by
      funext j
      cases j using Fin.cases with
      | zero => rw [hb0]; rfl
      | succ j =>
        rw [hf j, ← hπ j]
        fin_cases j <;> rfl
    rw [heq]
    apply exists_columnNormal_alphabetFrame_map
    rw [← complementUnitFrame_eq_alphabetFrame]
    exact ⟨complementUnitPlacement, complementUnitFrame_placed⟩
  · push Not at hn
    have hf : ∀ j, b j = some ((b j).getD 0) := by
      intro j
      rcases h : b j with _ | s
      · exact absurd h (hn j)
      · rfl
    have hfinj : Function.Injective fun j => (b j).getD 0 :=
      fun x y hxy => hb ((hf x).trans ((congrArg some hxy).trans (hf y).symm))
    obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
      (fun j : Fin 4 => (Fin.castLE (by norm_num : 4 ≤ 6) j : Fin 6)) _
      (Fin.castLE_injective (by norm_num : 4 ≤ 6)) hfinj
    have heq : b = fun j => (quadLabels j).map π := by
      funext j
      rw [hf j, ← hπ j]
      fin_cases j <;> rfl
    rw [heq]
    apply exists_columnNormal_alphabetFrame_map
    rw [← allOnesQuadFrame_eq]
    exact ⟨allOnesQuadPlacement, allOnesQuadFrame_placed⟩

/-- **Every frame of the alphabet with pairwise distinct rows is placed**, in any renumbering `τ`
of the rows and any orders `ρ` inside the rows. -/
theorem exists_columnNormal_of_alphabetFrame (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2)
    (b : Fin 4 → Option (Fin 6)) (hb : Function.Injective b) (τ : Equiv.Perm (Fin 5))
    (ρ : Fin 5 → Equiv.Perm (Fin 6)) (hA : ∀ i k, A (τ i) (ρ i k) = alphabetFrame b i k) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  apply exists_columnNormal_of_perm_rows A τ
  exact exists_columnNormal_of_relabel (alphabetFrame b) (fun i => A (τ i)) 1 ρ
    (fun i k j => by rw [hA]; rfl) (exists_columnNormal_alphabetFrame b hb)

/-- **The alphabet part of `R2' 5`**: every frame `(J - I, B_1, ..., B_4)` with
pairwise distinct `B_i` from `{e, uJ_0, ..., uJ_5}` lies in the remainder after the chain law, has
five pairwise distinct rows, and is placed. -/
theorem alphabetFrame_chainRemainderSix_rows_ne_placed (b : Fin 4 → Option (Fin 6))
    (hb : Function.Injective b) :
    ChainRemainderSix (alphabetFrame b) ∧
      (∀ i j, i ≠ j → ∃ k, ∀ k', alphabetFrame b i k ≠ alphabetFrame b j k') ∧
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
        LinearIndependent (ZMod 2) (columnNormal (alphabetFrame b) σ) :=
  ⟨chainRemainderSix_alphabetFrame b hb, alphabetFrame_rows_ne b hb,
    exists_columnNormal_alphabetFrame b hb⟩

end RotaBinary
