import CayleyPGroupTimesTwo.ExchangeConfig
import CayleyPGroupTimesTwo.ExchangeEdgeCover

set_option autoImplicit false

/-!
# Assembly: the edge-cover data and the single-reference cover law

Two reductions of `Statement`, each to a
hypothesis written as a predicate:

* `EdgeCoverData S`: the data of `hasHamiltonianCycle_of_edgeCover_prime` (a central quotient of
  prime kernel, one-cycle labellings `lab i`, integers `c i`, a labelling `κ` and `M` with the
  edge identity, `V(κ) ≠ 1`, `|ker| ∤ M`); `hasHamiltonianCycle_of_edgeCoverData`.
* `HCovData`: `EdgeCoverData S` for every case of `CollisionRemainder` (its binders and
  hypotheses verbatim); **`statement_of_hcov : HCovData → Statement`**.
* `CoverLaw p φ S` (with one reference: for every one-cycle `ℓ` with labels in `S ∪ S⁻¹` and
  `V(ℓ) = 1`, a reference `κ` with `V(κ) ≠ V(ℓ)`, its exchange permutation `T` and an integer
  cover of `Q` by `T`-closed one-cycle switch sets with net multiplicity `mult`, `p ∤ mult`);
  `edgeCoverData_of_coverLaw` (a cover gives the edge identity with the switched labellings
  and `ℓ`).
* `COV` (an admissible `N` with `CoverLaw p (quotMap N) S`, for every case of
  `CollisionRemainder`); `hcovData_of_cov` (through `exchangeConfig`);
  **`statement_of_cov : COV → Statement`**.

Both theorems are implications: they reduce `Statement` to `HCovData` and to `COV`.

Uniform in the groups, the sets and the data; no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section ExchangeAssembly

/-- **The data of the edge-cover law** for `S`: a central quotient of prime kernel and the
hypotheses of `hasHamiltonianCycle_of_edgeCover_prime`. -/
def EdgeCoverData {G : Type} [Group G] [DecidableEq G] (S : Set G) : Prop :=
  ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (φ : G →* Q) (hker : φ.ker ≤ Subgroup.center G),
    Function.Surjective φ ∧ (Nat.card φ.ker).Prime ∧
    ∃ (s : Q → G) (hs : ∀ q, φ (s q) = q) (ι : Type) (I : Finset ι) (lab : ι → Q → G)
      (c : ι → ℤ) (κ : Q → G) (M : ℤ),
      (∀ i ∈ I, ∀ q, lab i q ∈ S ∨ (lab i q)⁻¹ ∈ S) ∧ (∀ i ∈ I, IsOneCycle (succMap φ (lab i))) ∧
      (∀ q x, ∑ i ∈ I, (if lab i q = x then c i else 0) = if κ q = x then M else 0) ∧
      factorVolt φ s hs hker κ ≠ 1 ∧ ¬ (Nat.card φ.ker : ℤ) ∣ M

/-- The edge-cover data give a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_edgeCoverData {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (S : Set G) (h : EdgeCoverData S) (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) := by
  obtain ⟨Q, _, _, φ, hker, hφ, hp, s, hs, ι, I, lab, c, κ, M, hlab, hcyc, hcov, hκ, hM⟩ := h
  exact hasHamiltonianCycle_of_edgeCover_prime φ hφ hker hp S s hs I lab hlab hcyc c κ M hcov hκ
    hM h3

/-- **`HCovData`**: the edge-cover data for every case of `CollisionRemainder`. -/
def HCovData : Prop :=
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
        EdgeCoverData S

/-- `CollisionRemainder` from the edge-cover data. -/
theorem collisionRemainder_of_hcov (h : HCovData) : CollisionRemainder := by
  intro p hp hp2 P _ _ _ hP hIH h3 S hconn hz hodd hc hD hC hT hL hK
  exact hasHamiltonianCycle_of_edgeCoverData S
    (h p hp hp2 P hP hIH h3 S hconn hz hodd hc hD hC hT hL hK) h3

/-- **Assembly (edge-cover form).** `HCovData` implies `Statement`. -/
theorem statement_of_hcov (h : HCovData) : Statement :=
  statement_iff_collisionRemainder.2 (collisionRemainder_of_hcov h)

/-- **The cover law with one reference** for `φ` and `S`. -/
def CoverLaw {G Q : Type} [Group G] [Group Q] [Fintype Q] [DecidableEq Q] (p : ℕ) (φ : G →* Q)
    (S : Set G) : Prop :=
  ∀ (s : Q → G) (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (ℓ : Q → G),
    (∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) → IsOneCycle (succMap φ ℓ) → factorVolt φ s hs hker ℓ = 1 →
    ∃ κ : Q → G, (∀ q, κ q ∈ S ∨ (κ q)⁻¹ ∈ S) ∧
      factorVolt φ s hs hker κ ≠ factorVolt φ s hs hker ℓ ∧
      ∃ T : Equiv.Perm Q, (∀ w, w * φ (κ w) = T w * φ (ℓ (T w))) ∧
        ∃ (𝒰 : Finset (Finset Q)) (c : Finset Q → ℤ) (mult : ℤ),
          (∀ U ∈ 𝒰, (∀ x ∈ U, T x ∈ U) ∧ IsOneCycle (succMap φ (switchLabel U κ ℓ))) ∧
          (∀ w, ∑ U ∈ 𝒰, (if w ∈ U then c U else 0) = mult) ∧ ¬ (p : ℤ) ∣ mult

/-- The edge count of one switched labelling. -/
theorem switchLabel_count {G Q : Type} [DecidableEq G] [DecidableEq Q] (U : Finset Q)
    (κ ℓ : Q → G) (c : ℤ) (q : Q) (x : G) :
    (if switchLabel U κ ℓ q = x then c else 0) =
      (if κ q = x then (if q ∈ U then c else 0) else 0) +
        (if ℓ q = x then c - (if q ∈ U then c else 0) else 0) := by
  unfold switchLabel
  by_cases hq : q ∈ U <;> by_cases hk : κ q = x <;> by_cases hl : ℓ q = x <;> simp [hq, hk, hl]

/-- **A single-reference cover gives the edge-cover data.** -/
theorem edgeCoverData_of_coverLaw {G Q : Type} [Group G] [Group Q] [Fintype Q] [DecidableEq Q]
    [DecidableEq G] {p : ℕ} (hp : p.Prime) (φ : G →* Q) (hφ : Function.Surjective φ)
    (hker : φ.ker ≤ Subgroup.center G) (hcard : Nat.card φ.ker = p) (S : Set G) (ℓ : Q → G)
    (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hcyc : IsOneCycle (succMap φ ℓ))
    (h : CoverLaw p φ S) : EdgeCoverData S := by
  set s : Q → G := Function.surjInv hφ with hsdef
  have hs : ∀ q, φ (s q) = q := Function.surjInv_eq hφ
  have hpk : (Nat.card φ.ker).Prime := by rw [hcard]; exact hp
  by_cases hν : factorVolt φ s hs hker ℓ = 1
  · obtain ⟨κ, hκ, hne, T, -, 𝒰, c, mult, h𝒰, hcov, hm⟩ := h s hs hker ℓ hℓ hcyc hν
    refine ⟨Q, inferInstance, inferInstance, φ, hker, hφ, hpk, s, hs, Option (Finset Q),
      Finset.insertNone 𝒰, fun o => o.elim ℓ (fun U => switchLabel U κ ℓ),
      fun o => o.elim (mult - ∑ U ∈ 𝒰, c U) c, κ, mult, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_ | U) _ q
      · exact hℓ q
      · change switchLabel U κ ℓ q ∈ S ∨ (switchLabel U κ ℓ q)⁻¹ ∈ S
        unfold switchLabel
        split_ifs
        · exact hκ q
        · exact hℓ q
    · rintro (_ | U) hU
      · exact hcyc
      · exact (h𝒰 U (Finset.some_mem_insertNone.1 hU)).2
    · intro q x
      rw [Finset.sum_insertNone]
      change (if ℓ q = x then mult - ∑ U ∈ 𝒰, c U else 0) +
        ∑ U ∈ 𝒰, (if switchLabel U κ ℓ q = x then c U else 0) = _
      simp_rw [switchLabel_count]
      rw [Finset.sum_add_distrib]
      by_cases hk : κ q = x <;> by_cases hl : ℓ q = x <;>
        simp only [hk, hl, if_true, if_false, Finset.sum_const_zero, hcov q,
          Finset.sum_sub_distrib] <;> ring
    · rwa [hν] at hne
    · rw [hcard]
      exact hm
  · refine ⟨Q, inferInstance, inferInstance, φ, hker, hφ, hpk, s, hs, Unit, {()}, fun _ => ℓ,
      fun _ => 1, ℓ, 1, fun _ _ => hℓ, fun _ _ => hcyc, ?_, hν, ?_⟩
    · intro q x
      simp
    · rw [hcard]
      exact fun h1 => hp.not_dvd_one (by exact_mod_cast h1)

/-- **COV**: for every case of `CollisionRemainder` an admissible `N` with the single-reference
cover law for `quotMap N`. -/
def COV : Prop :=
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
          ∀ [N.Normal] [Fintype (P ⧸ N)] [DecidableEq (P ⧸ N)], CoverLaw p (quotMap N) S

/-- `COV` gives the edge-cover data. -/
theorem hcovData_of_cov (h : COV) : HCovData := by
  intro p hp hp2 P _ _ _ hP hIH h3 S hconn hz hodd hc hD hC hT hL hK
  obtain ⟨N, hNc, hNp, hNtop, hlaw⟩ := h p hp hp2 P hP hIH h3 S hconn hz hodd hc hD hC hT hL hK
  have : N.Normal := normal_of_le_center_adm N hNc
  classical
  obtain ⟨hφ, hker, hcard, ℓ, hℓ, hcyc⟩ := exchangeConfig hp hP hIH S hconn N hNc hNp hNtop
  exact edgeCoverData_of_coverLaw hp (quotMap N) hφ hker hcard S ℓ hℓ hcyc hlaw

/-- **Assembly (single-reference form).** `COV` implies `Statement`. -/
theorem statement_of_cov (h : COV) : Statement :=
  statement_of_hcov (hcovData_of_cov h)

end ExchangeAssembly

end CayleyPGroupTimesTwo
