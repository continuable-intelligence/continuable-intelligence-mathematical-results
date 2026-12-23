import CayleyPGroupTimesTwo.ExchangeAssembly

set_option autoImplicit false

/-!
# Joint references, the reduction by orbits, and the exact strength of the law

Setting of `CoherentLadder.lean` and
`ExchangeAssembly.lean`: `φ: G →* Q` with central kernel, a section `s`, labellings `Q → G`,
their voltages `factorVolt`, and the switched labellings `switchLabel U κ ℓ`.

* **`jointCover_count`** (reduction by orbits): switched labellings `switchLabel (U i) (κi i) ℓ`
  whose references `κi i` agree with a target `κ` off a set `O i`, with coefficients that cancel
  pointwise on `U i ∩ O i` and cover `Q` with net multiplicity `M` on `U i \ O i`, satisfy, together
  with `ℓ` at the coefficient `M - Σ c`, the edge identity of `M` times `κ`. For the references of
  a jump label `a` (`fun _ => a` with `O = ∅`, `revLabel φ a x` with `O` the orbit of `x`) this is
  the reduction of the identity to the net multiplicities on each orbit.
* **`JointCoverAt`**, **`JointCoverLaw`**,
  **`edgeCoverData_of_jointCoverLaw`**, **`JointCOV`**, **`hcovData_of_jointCov`**,
  **`statement_of_jointCov`**: the producer of `HCovData`
  (reductions to the hypothesis `JointCOV`).
* **`jointCoverAt_iff`** (exact strength, obstruction): for every one-cycle `ℓ` the conclusion
  of the law at `ℓ` holds iff some one-cycle labelling with labels in `S ∪ S⁻¹` has voltage
  `≠ 1`.

Uniform in the groups, the sets, the families and the coefficients; no
enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section ExchangeJoint

/-- **Reduction by orbits.** Pointwise edge count of a joint family of switched labellings. -/
theorem jointCover_count {G Q ι : Type} [DecidableEq G] [DecidableEq Q] (ℓ κ : Q → G)
    (I : Finset ι) (U O : ι → Finset Q) (κi : ι → Q → G) (c : ι → ℤ) (M : ℤ)
    (hagree : ∀ i ∈ I, ∀ q, q ∉ O i → κi i q = κ q)
    (h1 : ∀ q, ∑ i ∈ I, (if q ∈ U i ∧ q ∉ O i then c i else 0) = M)
    (h0 : ∀ q, ∑ i ∈ I, (if q ∈ U i ∧ q ∈ O i then c i else 0) = 0)
    (h0y : ∀ q y, ∑ i ∈ I, (if q ∈ U i ∧ q ∈ O i ∧ κi i q = y then c i else 0) = 0)
    (q : Q) (y : G) :
    (if ℓ q = y then M - ∑ i ∈ I, c i else 0) +
        ∑ i ∈ I, (if switchLabel (U i) (κi i) ℓ q = y then c i else 0) =
      if κ q = y then M else 0 := by
  have key : ∀ i ∈ I, (if switchLabel (U i) (κi i) ℓ q = y then c i else 0) =
      (if κ q = y then (if q ∈ U i ∧ q ∉ O i then c i else 0) else 0) +
        (if q ∈ U i ∧ q ∈ O i ∧ κi i q = y then c i else 0) +
        (if ℓ q = y then c i - (if q ∈ U i ∧ q ∉ O i then c i else 0) -
          (if q ∈ U i ∧ q ∈ O i then c i else 0) else 0) := by
    intro i hi
    unfold switchLabel
    by_cases hO : q ∈ O i
    · by_cases hU : q ∈ U i <;> by_cases hk : κi i q = y <;> by_cases hl : ℓ q = y <;>
        by_cases hκ : κ q = y <;> simp [hO, hU, hk, hl, hκ]
    · have ha := hagree i hi q hO
      by_cases hU : q ∈ U i <;> by_cases hl : ℓ q = y <;> by_cases hκ : κ q = y <;>
        simp [hO, hU, ha, hl, hκ]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_add_distrib, h0y q y]
  by_cases hκ : κ q = y <;> by_cases hl : ℓ q = y <;>
    simp only [hκ, hl, if_true, if_false, Finset.sum_const_zero, Finset.sum_sub_distrib, h1 q,
      h0 q] <;> ring

variable {G Q : Type} [Group G] [Group Q]

open scoped IsMulCommutative

/-- **The joint cover at one base labelling `ℓ`**: a target `κ` with `V(κ) ≠ 1` and a joint
family of one-cycle switched labellings in the form of `jointCover_count` with `p ∤ M`. -/
def JointCoverAt [Fintype Q] [DecidableEq Q] [DecidableEq G] (p : ℕ) (φ : G →* Q) (S : Set G)
    (s : Q → G) (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (ℓ : Q → G) : Prop :=
  ∃ κ : Q → G, factorVolt φ s hs hker κ ≠ 1 ∧
    ∃ (ι : Type) (I : Finset ι) (U O : ι → Finset Q) (κi : ι → Q → G) (c : ι → ℤ) (M : ℤ),
      (∀ i ∈ I, ∀ q, κi i q ∈ S ∨ (κi i q)⁻¹ ∈ S) ∧ (∀ i ∈ I, ∀ q, q ∉ O i → κi i q = κ q) ∧
      (∀ i ∈ I, IsOneCycle (succMap φ (switchLabel (U i) (κi i) ℓ))) ∧
      (∀ q, ∑ i ∈ I, (if q ∈ U i ∧ q ∉ O i then c i else 0) = M) ∧
      (∀ q, ∑ i ∈ I, (if q ∈ U i ∧ q ∈ O i then c i else 0) = 0) ∧
      (∀ q y, ∑ i ∈ I, (if q ∈ U i ∧ q ∈ O i ∧ κi i q = y then c i else 0) = 0) ∧
      ¬ (p : ℤ) ∣ M

/-- **`JointCoverLaw`** for `φ` and `S`: the joint cover at every one-cycle `ℓ` with labels in
`S ∪ S⁻¹`
and `V(ℓ) = 1`. -/
def JointCoverLaw [Fintype Q] [DecidableEq Q] [DecidableEq G] (p : ℕ) (φ : G →* Q)
    (S : Set G) : Prop :=
  ∀ (s : Q → G) (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (ℓ : Q → G),
    (∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) → IsOneCycle (succMap φ ℓ) → factorVolt φ s hs hker ℓ = 1 →
      JointCoverAt p φ S s hs hker ℓ

/-- The labellings of a joint family together with `ℓ`, indexed by `Option ι`. -/
def jointLab {ι : Type} [DecidableEq Q] (ℓ : Q → G) (U : ι → Finset Q) (κi : ι → Q → G) :
    Option ι → Q → G :=
  fun o => o.elim ℓ (fun i => switchLabel (U i) (κi i) ℓ)

/-- The coefficients of a joint family together with `ℓ` at `M - Σ c`. -/
def jointCoef {ι : Type} (I : Finset ι) (c : ι → ℤ) (M : ℤ) : Option ι → ℤ :=
  fun o => o.elim (M - ∑ i ∈ I, c i) c

omit [Group G] [Group Q] in
/-- The edge identity of a joint family, in the indexing of `EdgeCoverData`. -/
theorem jointCover_edge {ι : Type} [DecidableEq G] [DecidableEq Q] (ℓ κ : Q → G) (I : Finset ι)
    (U O : ι → Finset Q) (κi : ι → Q → G) (c : ι → ℤ) (M : ℤ)
    (hagree : ∀ i ∈ I, ∀ q, q ∉ O i → κi i q = κ q)
    (h1 : ∀ q, ∑ i ∈ I, (if q ∈ U i ∧ q ∉ O i then c i else 0) = M)
    (h0 : ∀ q, ∑ i ∈ I, (if q ∈ U i ∧ q ∈ O i then c i else 0) = 0)
    (h0y : ∀ q y, ∑ i ∈ I, (if q ∈ U i ∧ q ∈ O i ∧ κi i q = y then c i else 0) = 0) :
    ∀ q y, ∑ o ∈ Finset.insertNone I,
      (if jointLab ℓ U κi o q = y then jointCoef I c M o else 0) = if κ q = y then M else 0 := by
  intro q y
  rw [Finset.sum_insertNone]
  exact jointCover_count ℓ κ I U O κi c M hagree h1 h0 h0y q y

/-- Labels and one-cycle property of the joint family together with `ℓ`. -/
theorem jointLab_props {ι : Type} [Fintype Q] [DecidableEq Q] (φ : G →* Q) (S : Set G)
    (ℓ : Q → G) (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hcyc : IsOneCycle (succMap φ ℓ))
    (I : Finset ι) (U : ι → Finset Q) (κi : ι → Q → G)
    (hlab : ∀ i ∈ I, ∀ q, κi i q ∈ S ∨ (κi i q)⁻¹ ∈ S)
    (hsw : ∀ i ∈ I, IsOneCycle (succMap φ (switchLabel (U i) (κi i) ℓ))) :
    (∀ o ∈ Finset.insertNone I, ∀ q, jointLab ℓ U κi o q ∈ S ∨ (jointLab ℓ U κi o q)⁻¹ ∈ S) ∧
      ∀ o ∈ Finset.insertNone I, IsOneCycle (succMap φ (jointLab ℓ U κi o)) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | i) hi q
    · exact hℓ q
    · change switchLabel (U i) (κi i) ℓ q ∈ S ∨ (switchLabel (U i) (κi i) ℓ q)⁻¹ ∈ S
      unfold switchLabel
      split_ifs
      · exact hlab i (Finset.some_mem_insertNone.1 hi) q
      · exact hℓ q
  · rintro (_ | i) hi
    · exact hcyc
    · exact hsw i (Finset.some_mem_insertNone.1 hi)

/-- **`JointCoverLaw` gives the edge-cover data.** -/
theorem edgeCoverData_of_jointCoverLaw [Fintype Q] [DecidableEq Q] [DecidableEq G] {p : ℕ}
    (hp : p.Prime) (φ : G →* Q) (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center G)
    (hcard : Nat.card φ.ker = p) (S : Set G) (ℓ : Q → G) (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S)
    (hcyc : IsOneCycle (succMap φ ℓ)) (h : JointCoverLaw p φ S) : EdgeCoverData S := by
  set s : Q → G := Function.surjInv hφ with hsdef
  have hs : ∀ q, φ (s q) = q := Function.surjInv_eq hφ
  have hpk : (Nat.card φ.ker).Prime := by rw [hcard]; exact hp
  by_cases hν : factorVolt φ s hs hker ℓ = 1
  · obtain ⟨κ, hκ, ι, I, U, O, κi, c, M, hlab, hagree, hsw, h1, h0, h0y, hM⟩ :=
      h s hs hker ℓ hℓ hcyc hν
    obtain ⟨hlab', hcyc'⟩ := jointLab_props φ S ℓ hℓ hcyc I U κi hlab hsw
    refine ⟨Q, inferInstance, inferInstance, φ, hker, hφ, hpk, s, hs, Option ι,
      Finset.insertNone I, jointLab ℓ U κi, jointCoef I c M, κ, M, hlab', hcyc',
      jointCover_edge ℓ κ I U O κi c M hagree h1 h0 h0y, hκ, ?_⟩
    rw [hcard]
    exact hM
  · refine ⟨Q, inferInstance, inferInstance, φ, hker, hφ, hpk, s, hs, Unit, {()}, fun _ => ℓ,
      fun _ => 1, ℓ, 1, fun _ _ => hℓ, fun _ _ => hcyc, ?_, hν, ?_⟩
    · intro q x
      simp
    · rw [hcard]
      exact fun h1 => hp.not_dvd_one (by exact_mod_cast h1)

/-- **Exact strength of the joint cover.** For every one-cycle base labelling `ℓ`, the joint
cover at `ℓ` exists iff some one-cycle labelling with labels in `S ∪ S⁻¹` has voltage `≠ 1`. -/
theorem jointCoverAt_iff [Fintype Q] [DecidableEq Q] [DecidableEq G] (φ : G →* Q)
    (S : Set G) (s : Q → G) (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G)
    (hp : (Nat.card φ.ker).Prime) (ℓ : Q → G) (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S)
    (hcyc : IsOneCycle (succMap φ ℓ)) :
    JointCoverAt (Nat.card φ.ker) φ S s hs hker ℓ ↔
      ∃ lab : Q → G, (∀ q, lab q ∈ S ∨ (lab q)⁻¹ ∈ S) ∧ IsOneCycle (succMap φ lab) ∧
        factorVolt φ s hs hker lab ≠ 1 := by
  constructor
  · rintro ⟨κ, hκ, ι, I, U, O, κi, c, M, hlab, hagree, hsw, h1, h0, h0y, hM⟩
    obtain ⟨hlab', hcyc'⟩ := jointLab_props φ S ℓ hℓ hcyc I U κi hlab hsw
    have hprod := factorVolt_zpow_eq_of_edgeCover φ s hs hker (Finset.insertNone I)
      (jointLab ℓ U κi) (jointCoef I c M) κ M (jointCover_edge ℓ κ I U O κi c M hagree h1 h0 h0y)
    have hne := zpow_ne_one_of_mem_ker φ hp _ (factorVolt_mem_ker φ s hs hker κ) hκ M hM
    rw [← hprod] at hne
    obtain ⟨o, ho, hvo⟩ : ∃ o ∈ Finset.insertNone I,
        factorVolt φ s hs hker (jointLab ℓ U κi o) ≠ 1 := by
      by_contra hcon
      push Not at hcon
      exact hne (Finset.prod_eq_one (fun o ho => by rw [hcon o ho, one_zpow]))
    exact ⟨jointLab ℓ U κi o, hlab' o ho, hcyc' o ho, hvo⟩
  · rintro ⟨lab, hlab, hlc, hlv⟩
    have hsw : switchLabel (Finset.univ : Finset Q) lab ℓ = lab :=
      funext fun q => by simp [switchLabel]
    refine ⟨lab, hlv, Unit, {()}, fun _ => Finset.univ, fun _ => ∅, fun _ => lab, fun _ => 1, 1,
      fun _ _ => hlab, fun _ _ _ _ => rfl, fun _ _ => by rw [hsw]; exact hlc, ?_, ?_, ?_, ?_⟩
    · intro q
      simp
    · intro q
      simp
    · intro q y
      simp
    · exact fun h1 => hp.not_dvd_one (by exact_mod_cast h1)

/-- **JointCOV**: for every case of `CollisionRemainder` an admissible `N` with the joint cover law
`JointCoverLaw` for `quotMap N`. -/
def JointCOV : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (P : Type) [Group P] [Fintype P] [DecidableEq P], IsPGroup p P →
      (∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
        Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
          AllCayleyHamiltonian (Q × C2)) →
      3 ≤ Fintype.card (P × C2) →
      ∀ S : Set (P × C2), (mulCayley S).Connected → ((1 : P), zeta) ∉ S →
        Subgroup.closure (Prod.fst '' {x ∈ S | x.2 = zeta}) ≠ ⊤ →
        (∀ x ∈ S, x.1 ∈ Subgroup.center P → x = 1) →
        ¬ (Nat.card (commutator P) ≤ p ^ 2 ∧ ∀ e ∈ commutator P, e ^ p = 1) →
        ¬ CutSquareConfig p P S → ¬ TwoCosetPlusConfig p P S → ¬ ParallelLadderConfig P S →
        ¬ CollisionConfig p P S →
        ∃ N : Subgroup P, N ≤ Subgroup.center P ∧ Nat.card N = p ∧ N ≠ ⊤ ∧
          ∀ [N.Normal] [Fintype (P ⧸ N)] [DecidableEq (P ⧸ N)], JointCoverLaw p (quotMap N) S

/-- `JointCOV` gives the edge-cover data. -/
theorem hcovData_of_jointCov (h : JointCOV) : HCovData := by
  intro p hp hp2 P _ _ _ hP hIH h3 S hconn hz hodd hc hD hC hT hL hK
  obtain ⟨N, hNc, hNp, hNtop, hlaw⟩ := h p hp hp2 P hP hIH h3 S hconn hz hodd hc hD hC hT hL hK
  have : N.Normal := normal_of_le_center_adm N hNc
  classical
  obtain ⟨hφ, hker, hcard, ℓ, hℓ, hcyc⟩ := exchangeConfig hp hP hIH S hconn N hNc hNp hNtop
  exact edgeCoverData_of_jointCoverLaw hp (quotMap N) hφ hker hcard S ℓ hℓ hcyc hlaw

/-- **Assembly (joint-reference form).** `JointCOV` implies `Statement`. -/
theorem statement_of_jointCov (h : JointCOV) : Statement :=
  statement_of_hcov (hcovData_of_jointCov h)

end ExchangeJoint

end CayleyPGroupTimesTwo
