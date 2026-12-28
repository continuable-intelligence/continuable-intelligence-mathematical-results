import DepolarizingThreshold.SchwarzThreeUses

/-! Real invariants of channels with the max law under tensor products, and their frontier.

`MaxLaw p₀` says: some real invariant `Λ` of square Kraus families on finite types is unchanged
by reindexing the Kraus index and the basis, obeys the max law `Λ (K ⊗ L) ≤ max (Λ K) (Λ L)`,
certifies the symmetrized Schwarz test at the level `1/2` (`Λ K ≤ 1/2 → SchwarzTest K`), and
has `Λ (D_{p₀}) ≤ 1/2`.

Law. The one-site split `K^{⊗(m+1)} = K ⊗ K^{⊗m}`, reindexed by `Fin.consEquiv`
(`krausPow_succ_eq_relabel`), carries the max law from one use to every number of uses
(`schwarzTest_of_maxLaw`). Conversely the indicator of the reindexed powers of `D_{p₀}`
(`powerIndicator`) is such an invariant as soon as every power passes the test: the tensor
product of two powers is a reindexed power (`tensor_krausPow_eq_relabel`, the split of strings by
`Fin.appendEquiv`), and the test is invariant under reindexing (`schwarzTest_relabelKraus`). So
the max law is the test on all powers (`maxLaw_iff`); the three-use certificate gives its
frontier `11/50 < p₀` (`elevenFiftieths_lt_of_maxLaw`), above the one-use frontier
`3(2 - √2)/8` of the kappa law, and the failure of the max law at every `p < 1/4` is the
failure of the test family at every `p < 1/4` (`forall_not_maxLaw_iff`). Satisfiability
witness: `maxLaw_quarter`. Consumer: `not_statement_of_maxLaw`.

The hypothesis `MaxLaw p₀` is the subject of the implications, not a premise.

Decide sites: none. `fin_cases` sites: none. `omega` sites: none.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

section Reindex

variable {κ κ' κ'' α α' α'' : Type*}

/-- A square Kraus family reindexed along bijections of the Kraus index and of the basis. -/
def relabelKraus (e : κ ≃ κ') (f : α ≃ α') (K : κ → Matrix α α ℂ) : κ' → Matrix α' α' ℂ :=
  fun k => (K (e.symm k)).submatrix f.symm f.symm

theorem relabelKraus_relabelKraus (e : κ ≃ κ') (f : α ≃ α') (e' : κ' ≃ κ'') (f' : α' ≃ α'')
    (K : κ → Matrix α α ℂ) :
    relabelKraus e' f' (relabelKraus e f K) = relabelKraus (e.trans e') (f.trans f') K := by
  funext k
  ext y x
  simp [relabelKraus]

theorem relabelKraus_symm (e : κ ≃ κ') (f : α ≃ α') (K : κ → Matrix α α ℂ) :
    relabelKraus e.symm f.symm (relabelKraus e f K) = K := by
  funext k
  ext y x
  simp [relabelKraus]

/-- Reindexing commutes with the tensor product. -/
theorem tensor_relabelKraus {μ μ' β β' : Type*} (e : κ ≃ κ') (f : α ≃ α') (e₂ : μ ≃ μ')
    (f₂ : β ≃ β') (K : κ → Matrix α α ℂ) (L : μ → Matrix β β ℂ) :
    tensor (relabelKraus e f K) (relabelKraus e₂ f₂ L) =
      relabelKraus (e.prodCongr e₂) (f.prodCongr f₂) (tensor K L) := by
  funext k
  ext y x
  simp [relabelKraus, tensor, kroneckerMap_apply]

/-- The Heisenberg-picture map of a reindexed family. -/
theorem adjointMap_relabelKraus [Fintype κ] [Fintype κ'] [Fintype α] [Fintype α'] (e : κ ≃ κ')
    (f : α ≃ α') (K : κ → Matrix α α ℂ) (X : Matrix α' α' ℂ) :
    adjointMap (relabelKraus e f K) X =
      (adjointMap K (X.submatrix f f)).submatrix f.symm f.symm := by
  ext a b
  simp only [adjointMap, relabelKraus, Matrix.sum_apply, submatrix_apply, mul_apply,
    conjTranspose_apply]
  refine Fintype.sum_equiv e.symm _ _ fun k => ?_
  refine Fintype.sum_equiv f.symm _ _ fun j => ?_
  congr 1
  exact Fintype.sum_equiv f.symm _ _ fun i => by simp

/-- The symmetrized Schwarz test is invariant under reindexing. -/
theorem schwarzTest_relabelKraus [Fintype κ] [Fintype κ'] [Fintype α] [Fintype α'] (e : κ ≃ κ')
    (f : α ≃ α') {K : κ → Matrix α α ℂ} (h : SchwarzTest K) :
    SchwarzTest (relabelKraus e f K) := by
  intro L
  have hL : (L * Lᴴ + Lᴴ * L).submatrix f f =
      L.submatrix f f * (L.submatrix f f)ᴴ + (L.submatrix f f)ᴴ * L.submatrix f f := by
    simp only [conjTranspose_submatrix, submatrix_mul_equiv]
    rfl
  have H := (h (L.submatrix f f)).submatrix f.symm
  rw [adjointMap_relabelKraus, adjointMap_relabelKraus, hL]
  convert H using 1
  simp only [conjTranspose_submatrix, submatrix_mul_equiv]
  rfl

end Reindex

section Powers

variable {κ α : Type*}

/-- One-site split: `K^{⊗(m+1)}` is `K ⊗ K^{⊗m}` reindexed by `Fin.consEquiv`. -/
theorem krausPow_succ_eq_relabel (K : κ → Matrix α α ℂ) (m : ℕ) :
    krausPow K (m + 1) =
      relabelKraus (Fin.consEquiv fun _ => κ) (Fin.consEquiv fun _ => α)
        (tensor K (krausPow K m)) := by
  funext s
  ext y x
  simp [relabelKraus, tensor, krausPow, kroneckerMap_apply, Fin.prod_univ_succ, Fin.consEquiv,
    Fin.tail]

/-- One use as a power: `K^{⊗1}` is `K` reindexed by `Equiv.funUnique`. -/
theorem eq_relabel_krausPow_one (K : κ → Matrix α α ℂ) :
    K = relabelKraus (Equiv.funUnique (Fin 1) κ) (Equiv.funUnique (Fin 1) α) (krausPow K 1) := by
  funext k
  ext y x
  simp [relabelKraus, krausPow]

/-- Two powers in a tensor product: `K^{⊗a} ⊗ K^{⊗b}` is `K^{⊗(a+b)}` reindexed by the split of
strings (`Fin.appendEquiv`). -/
theorem tensor_krausPow_eq_relabel (K : κ → Matrix α α ℂ) (a b : ℕ) :
    tensor (krausPow K a) (krausPow K b) =
      relabelKraus (Fin.appendEquiv a b).symm (Fin.appendEquiv a b).symm (krausPow K (a + b)) := by
  funext s
  ext y x
  simp [relabelKraus, tensor, krausPow, kroneckerMap_apply, Fin.prod_univ_add]

end Powers

/-- The max law at `p₀`: a real invariant of square Kraus families, unchanged by reindexing, with
`Λ (K ⊗ L) ≤ max (Λ K) (Λ L)`, certifying the symmetrized Schwarz test at the level `1/2`, and
with `Λ (D_{p₀}) ≤ 1/2`. -/
def MaxLaw (p₀ : ℝ) : Prop :=
  ∃ Λ : ∀ {κ α : Type} [Fintype κ] [Fintype α], (κ → Matrix α α ℂ) → ℝ,
    (∀ {κ α κ' α' : Type} [Fintype κ] [Fintype α] [Fintype κ'] [Fintype α'] (e : κ ≃ κ')
        (f : α ≃ α') (K : κ → Matrix α α ℂ), Λ (relabelKraus e f K) = Λ K) ∧
    (∀ {κ α μ β : Type} [Fintype κ] [Fintype α] [Fintype μ] [Fintype β]
        (K : κ → Matrix α α ℂ) (L : μ → Matrix β β ℂ), Λ (tensor K L) ≤ max (Λ K) (Λ L)) ∧
    (∀ {κ α : Type} [Fintype κ] [Fintype α] (K : κ → Matrix α α ℂ),
        Λ K ≤ 1 / 2 → SchwarzTest K) ∧
    Λ (depolarizing p₀) ≤ 1 / 2

/-- The max law gives the test on every number `m ≥ 1` of uses (induction on the one-site split). -/
theorem schwarzTest_of_maxLaw {p₀ : ℝ} (h : MaxLaw p₀) {m : ℕ} (hm : 1 ≤ m) :
    SchwarzTest (krausPow (depolarizing p₀) m) := by
  obtain ⟨Λ, hre, hten, hts, hD⟩ := h
  refine hts _ ?_
  induction m, hm using Nat.le_induction with
  | base =>
    rw [eq_relabel_krausPow_one (depolarizing p₀), hre] at hD
    exact hD
  | succ m _ ih =>
    rw [krausPow_succ_eq_relabel, hre]
    exact (hten _ _).trans (max_le hD ih)

/-- The max law gives the test on every number of uses. -/
theorem schwarzTest_all_of_maxLaw {p₀ : ℝ} (h0 : 0 ≤ p₀) (h1 : p₀ ≤ 1) (h : MaxLaw p₀) (m : ℕ) :
    SchwarzTest (krausPow (depolarizing p₀) m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact schwarzTest_krausPow_mono (depolarizing_isTracePreserving h0 h1) (Nat.zero_le 1)
      (schwarzTest_of_maxLaw h le_rfl)
  · exact schwarzTest_of_maxLaw h hm

/-- Frontier of the max law: every `p₀` with `MaxLaw p₀` exceeds `11/50`. -/
theorem elevenFiftieths_lt_of_maxLaw {p₀ : ℝ} (h0 : 0 ≤ p₀) (h : MaxLaw p₀) : 11 / 50 < p₀ := by
  by_contra hp
  exact not_schwarzTest_of_le_elevenFiftieths h0 (not_lt.mp hp) le_rfl
    (schwarzTest_of_maxLaw h (by norm_num))

/-- The max law fails at every `p ∈ [0, 11/50]`. -/
theorem not_maxLaw_of_le {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 11 / 50) : ¬ MaxLaw p := fun h =>
  absurd (elevenFiftieths_lt_of_maxLaw h0 h) (not_lt.mpr hp)

/-- Consumer: the max law at one `p₀ ∈ [0, 1/4)` refutes `Statement`. -/
theorem not_statement_of_maxLaw {p₀ : ℝ} (h0 : 0 ≤ p₀) (h1 : p₀ < 1 / 4) (h : MaxLaw p₀) :
    ¬ Statement :=
  not_statement_of_schwarzTest h0 h1 (schwarzTest_all_of_maxLaw h0 (by linarith) h)

section Indicator

/-- `K` is a reindexed power `D_{p₀}^{⊗m}` with `m ≥ 1`. -/
def IsDepolarizingPower (p₀ : ℝ) {κ α : Type} (K : κ → Matrix α α ℂ) : Prop :=
  ∃ (m : ℕ) (e : (Fin m → Fin 4) ≃ κ) (f : (Fin m → Fin 2) ≃ α),
    1 ≤ m ∧ K = relabelKraus e f (krausPow (depolarizing p₀) m)

open Classical in
/-- The indicator invariant: `1/2` on the reindexed powers of `D_{p₀}`, `1` elsewhere. -/
noncomputable def powerIndicator (p₀ : ℝ) {κ α : Type} (K : κ → Matrix α α ℂ) : ℝ :=
  if IsDepolarizingPower p₀ K then 1 / 2 else 1

variable {p₀ : ℝ}

theorem powerIndicator_of {κ α : Type} {K : κ → Matrix α α ℂ} (hK : IsDepolarizingPower p₀ K) :
    powerIndicator p₀ K = 1 / 2 :=
  if_pos hK

theorem powerIndicator_of_not {κ α : Type} {K : κ → Matrix α α ℂ}
    (hK : ¬ IsDepolarizingPower p₀ K) : powerIndicator p₀ K = 1 :=
  if_neg hK

theorem powerIndicator_le_one {κ α : Type} (K : κ → Matrix α α ℂ) : powerIndicator p₀ K ≤ 1 := by
  by_cases hK : IsDepolarizingPower p₀ K
  · rw [powerIndicator_of hK]
    norm_num
  · rw [powerIndicator_of_not hK]

theorem isDepolarizingPower_relabelKraus_iff {κ α κ' α' : Type} (e : κ ≃ κ') (f : α ≃ α')
    (K : κ → Matrix α α ℂ) :
    IsDepolarizingPower p₀ (relabelKraus e f K) ↔ IsDepolarizingPower p₀ K := by
  constructor
  · rintro ⟨m, e₀, f₀, hm, hK⟩
    refine ⟨m, e₀.trans e.symm, f₀.trans f.symm, hm, ?_⟩
    rw [← relabelKraus_relabelKraus, ← hK, relabelKraus_symm]
  · rintro ⟨m, e₀, f₀, hm, rfl⟩
    exact ⟨m, e₀.trans e, f₀.trans f, hm, relabelKraus_relabelKraus _ _ _ _ _⟩

theorem isDepolarizingPower_tensor {κ α μ β : Type} {K : κ → Matrix α α ℂ}
    {L : μ → Matrix β β ℂ} (hK : IsDepolarizingPower p₀ K) (hL : IsDepolarizingPower p₀ L) :
    IsDepolarizingPower p₀ (tensor K L) := by
  obtain ⟨a, e₁, f₁, ha, rfl⟩ := hK
  obtain ⟨b, e₂, f₂, hb, rfl⟩ := hL
  refine ⟨a + b, (Fin.appendEquiv a b).symm.trans (e₁.prodCongr e₂),
    (Fin.appendEquiv a b).symm.trans (f₁.prodCongr f₂), le_add_right ha, ?_⟩
  rw [tensor_relabelKraus, tensor_krausPow_eq_relabel, relabelKraus_relabelKraus]

theorem isDepolarizingPower_depolarizing : IsDepolarizingPower p₀ (depolarizing p₀) :=
  ⟨1, Equiv.funUnique (Fin 1) (Fin 4), Equiv.funUnique (Fin 1) (Fin 2), le_rfl,
    eq_relabel_krausPow_one _⟩

end Indicator

/-- The indicator of the reindexed powers is a max-law invariant when every power passes the
test. -/
theorem maxLaw_of_schwarzTest {p₀ : ℝ}
    (hT : ∀ m : ℕ, 1 ≤ m → SchwarzTest (krausPow (depolarizing p₀) m)) : MaxLaw p₀ := by
  refine ⟨fun K => powerIndicator p₀ K, ?_, ?_, ?_, ?_⟩
  · intro κ α κ' α' _ _ _ _ e f K
    dsimp only
    by_cases hK : IsDepolarizingPower p₀ K
    · rw [powerIndicator_of hK,
        powerIndicator_of ((isDepolarizingPower_relabelKraus_iff e f K).mpr hK)]
    · rw [powerIndicator_of_not hK,
        powerIndicator_of_not fun h => hK ((isDepolarizingPower_relabelKraus_iff e f K).mp h)]
  · intro κ α μ β _ _ _ _ K L
    dsimp only
    by_cases hK : IsDepolarizingPower p₀ K
    · by_cases hL : IsDepolarizingPower p₀ L
      · rw [powerIndicator_of (isDepolarizingPower_tensor hK hL), powerIndicator_of hK,
          powerIndicator_of hL, max_self]
      · rw [powerIndicator_of_not hL]
        exact (powerIndicator_le_one _).trans (le_max_right _ _)
    · rw [powerIndicator_of_not hK]
      exact (powerIndicator_le_one _).trans (le_max_left _ _)
  · intro κ α _ _ K hK
    dsimp only at hK
    by_cases hP : IsDepolarizingPower p₀ K
    · obtain ⟨m, e, f, hm, rfl⟩ := hP
      exact schwarzTest_relabelKraus e f (hT m hm)
    · rw [powerIndicator_of_not hP] at hK
      norm_num at hK
  · exact (powerIndicator_of isDepolarizingPower_depolarizing).le

/-- The max law is the symmetrized Schwarz test on all powers. -/
theorem maxLaw_iff {p₀ : ℝ} (h0 : 0 ≤ p₀) (h1 : p₀ ≤ 1) :
    MaxLaw p₀ ↔ ∀ m : ℕ, SchwarzTest (krausPow (depolarizing p₀) m) :=
  ⟨schwarzTest_all_of_maxLaw h0 h1, fun hT => maxLaw_of_schwarzTest fun m _ => hT m⟩

/-- Satisfiability witness of the hypothesis `MaxLaw p₀`. -/
theorem maxLaw_quarter : MaxLaw (1 / 4) :=
  maxLaw_of_schwarzTest fun m _ => schwarzTest_quarter m

/-- The failure of the max law at every `p < 1/4` is the failure of the test family there. -/
theorem forall_not_maxLaw_iff :
    (∀ p : ℝ, 0 ≤ p → p < 1 / 4 → ¬ MaxLaw p) ↔
      ∀ p : ℝ, 0 ≤ p → p < 1 / 4 → ∃ m : ℕ, ¬ SchwarzTest (krausPow (depolarizing p) m) := by
  constructor
  · intro h p h0 h1
    by_contra hne
    exact h p h0 h1 ((maxLaw_iff h0 (by linarith)).mpr fun m => by
      by_contra hm
      exact hne ⟨m, hm⟩)
  · rintro h p h0 h1 hM
    obtain ⟨m, hm⟩ := h p h0 h1
    exact hm (schwarzTest_all_of_maxLaw h0 (by linarith) hM m)

end DepolarizingThreshold
