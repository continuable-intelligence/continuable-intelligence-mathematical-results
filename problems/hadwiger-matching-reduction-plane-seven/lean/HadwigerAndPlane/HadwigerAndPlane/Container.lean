import Mathlib
import HadwigerAndPlane.SampleCount
import HadwigerAndPlane.Fingerprint

set_option autoImplicit false

/-!
# Containers and the sample

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026, proof of
Proposition prop:raw-to-graph, "Terminal exceptions in the sample", Section 3) is read as literature
and credited. Its probability over the uniform space `Fin m → Ω` is written here as a ratio of
cardinalities of finite sets, with no measure and no sample. The claim's Lean is not read. All
parameters are arguments.

* Units are ordered pairs of raw vertices; `holeConflict` is the conflict relation (four cross
  holes). `IsContainerCover` says that every independent set of non-hole units lies, up to the
  exceptions `S i` (raw vertices) and `E i` (units), in one container `i`.
* Deterministic step: `cm_add_two_le_of_cover` (fewer than `k1` positions of exceptional type and
  fewer than `k2` disjoint ordered position pairs of exceptional type in every container give
  `cm + 2 ≤ k1 + k2`).
* Two product counts: `card_filter_forall_mem` and `card_filter_forall_pair_le`.
* Count form: `exists_cm_add_two_le_of_count` (first moment over the containers).
* Containers of the fingerprints for the uniform law on the raw vertices:
  `exists_cm_add_two_le_of_supersaturation` and, at `k1 = k2 = ⌈m / 200⌉₊`,
  `exists_cm_lt_of_supersaturation`. The supersaturation input is the subject of the implication.

Used by: `HoleSparseFamily`, `sparseTouchingFamily_of_holes`, `counterexampleFamily_of_sparse` and
the first conjunct of `Statement`.
-/

namespace HadwigerAndPlane

open Module

/-- A pair packing: ordered pairs of distinct positions, distinct members sharing no position. -/
def IsPairPacking {m : ℕ} (D : Finset (Fin m × Fin m)) : Prop :=
  (∀ d ∈ D, d.1 ≠ d.2) ∧ ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' →
    d.1 ≠ d'.1 ∧ d.1 ≠ d'.2 ∧ d.2 ≠ d'.1 ∧ d.2 ≠ d'.2

/-- A subfamily of a pair packing is a pair packing. -/
theorem IsPairPacking.subset {m : ℕ} {D D' : Finset (Fin m × Fin m)} (hD : IsPairPacking D)
    (h : D' ⊆ D) : IsPairPacking D' :=
  ⟨fun d hd => hD.1 d (h hd), fun d hd d' hd' hne => hD.2 d (h hd) d' (h hd') hne⟩

open Classical in
/-- The pair packings with `k` members. -/
noncomputable def pairPackings (m k : ℕ) : Finset (Finset (Fin m × Fin m)) :=
  (Finset.univ.powersetCard k).filter IsPairPacking

/-- There are at most `m ^ (2 k)` pair packings with `k` members. -/
theorem card_pairPackings_le (m k : ℕ) : (pairPackings m k).card ≤ m ^ (2 * k) := by
  classical
  calc (pairPackings m k).card
      ≤ ((Finset.univ : Finset (Fin m × Fin m)).powersetCard k).card := Finset.card_filter_le _ _
    _ = (m * m).choose k := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    _ ≤ (m * m) ^ k := Nat.choose_le_pow _ _
    _ = m ^ (2 * k) := by rw [pow_mul, sq]

section Count

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Product count: the lists whose entries at the positions `P` lie in `S`. -/
theorem card_filter_forall_mem {m : ℕ} (P : Finset (Fin m)) (S : Finset Ω) :
    (Finset.univ.filter fun o : Fin m → Ω => ∀ p ∈ P, o p ∈ S).card =
      S.card ^ P.card * Fintype.card Ω ^ (m - P.card) := by
  classical
  have hset : (Finset.univ.filter fun o : Fin m → Ω => ∀ p ∈ P, o p ∈ S) =
      Fintype.piFinset fun p => if p ∈ P then S else Finset.univ := by
    ext o
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h p
      by_cases hp : p ∈ P
      · rw [if_pos hp]; exact h p hp
      · rw [if_neg hp]; exact Finset.mem_univ _
    · intro h p hp
      have := h p
      rwa [if_pos hp] at this
  rw [hset, Fintype.card_piFinset, Finset.prod_apply_ite, Finset.prod_const, Finset.prod_const,
    Finset.card_univ]
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun p => p ∈ P)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  have hP : (Finset.univ.filter fun p : Fin m => p ∈ P).card = P.card := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hP] at hc ⊢
  congr 2
  omega

/-- Product count: the lists whose type pairs at the members of a pair packing `D` lie in `E`. -/
theorem card_filter_forall_pair_le {m : ℕ} (D : Finset (Fin m × Fin m)) (hD : IsPairPacking D)
    (E : Finset (Ω × Ω)) :
    (Finset.univ.filter fun o : Fin m → Ω => ∀ d ∈ D, (o d.1, o d.2) ∈ E).card ≤
      E.card ^ D.card * Fintype.card Ω ^ (m - 2 * D.card) := by
  classical
  set cov : Finset (Fin m) := D.biUnion fun d => {d.1, d.2} with hcov
  have hcovc : cov.card = 2 * D.card := by
    rw [hcov, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun d hd => Finset.card_pair (hD.1 d hd), Finset.sum_const,
        smul_eq_mul, mul_comm]
    · intro d hd d' hd' hne
      have h := hD.2 d hd d' hd' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp hp'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hp'
      rcases hp with rfl | rfl <;> rcases hp' with h1 | h1 <;> tauto
  let φ : (Fin m → Ω) → (D → Ω × Ω) × ({p : Fin m // p ∉ cov} → Ω) :=
    fun o => (fun d => (o d.1.1, o d.1.2), fun p => o p.1)
  have hle := Finset.card_le_card_of_injOn φ
    (s := Finset.univ.filter fun o : Fin m → Ω => ∀ d ∈ D, (o d.1, o d.2) ∈ E)
    (t := (Fintype.piFinset fun _ : D => E) ×ˢ Finset.univ)
    (by
      intro o ho
      have ho' : ∀ d ∈ D, (o d.1, o d.2) ∈ E := (Finset.mem_filter.1 (Finset.mem_coe.1 ho)).2
      simp only [φ, Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_univ,
        and_true]
      intro d
      exact ho' d.1 d.2)
    (by
      intro o _ o' _ h
      funext p
      by_cases hp : p ∈ cov
      · rw [hcov, Finset.mem_biUnion] at hp
        obtain ⟨d, hd, hpd⟩ := hp
        have h1 := congrFun (congrArg Prod.fst h) ⟨d, hd⟩
        simp only [φ, Prod.mk.injEq] at h1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpd
        rcases hpd with rfl | rfl
        · exact h1.1
        · exact h1.2
      · have h2 := congrFun (congrArg Prod.snd h) ⟨p, hp⟩
        simpa [φ] using h2)
  refine hle.trans (le_of_eq ?_)
  have hsub : Fintype.card {p : Fin m // p ∉ cov} = m - 2 * D.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hcovc]
  rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Finset.card_univ, Fintype.card_coe, Fintype.card_fun, hsub]

end Count

section Holes

variable {X V Ω : Type*} [AddCommGroup X] [Module (ZMod 2) X] [AddCommGroup V]
  [Module (ZMod 2) V] (a : Dual (ZMod 2) X) (T : LinearMap.BilinForm (ZMod 2) X)
  (U : Ω → X →ₗ[ZMod 2] V) (u : Ω → Dual (ZMod 2) V)

/-- The conflict relation on units (Section 3): all four cross holes. -/
def holeConflict (x y : Ω × Ω) : Prop :=
  IsHole a T U u x.1 y.1 ∧ IsHole a T U u x.1 y.2 ∧ IsHole a T U u x.2 y.1 ∧
    IsHole a T U u x.2 y.2

/-- A container cover: every independent set of non-hole units lies in one container `i` up to
units with an end in `S i` and units of `E i` (the terminal cut of the container). -/
def IsContainerCover {ι : Type*} (Cont : Finset ι) (S : ι → Finset Ω)
    (E : ι → Finset (Ω × Ω)) : Prop :=
  ∀ I : Finset (Ω × Ω), (∀ x ∈ I, ¬ IsHole a T U u x.1 x.2) →
    (∀ x ∈ I, ∀ y ∈ I, ¬ holeConflict a T U u x y) →
      ∃ i ∈ Cont, ∀ x ∈ I, x.1 ∈ S i ∨ x.2 ∈ S i ∨ x ∈ E i

variable {a T U u}

/-- Deterministic step of the containers (Section 3): if in every container fewer than `k1`
positions have a type in `S i` and every pair packing of type pairs in `E i` has fewer than `k2`
members, then `cm + 2 ≤ k1 + k2`. -/
theorem cm_add_two_le_of_cover [DecidableEq Ω] {ι : Type*} {Cont : Finset ι}
    {S : ι → Finset Ω} {E : ι → Finset (Ω × Ω)} (hcov : IsContainerCover a T U u Cont S E)
    {m k1 k2 : ℕ} (o : Fin m → Ω)
    (hS : ∀ i ∈ Cont, (Finset.univ.filter fun p => o p ∈ S i).card < k1)
    (hE : ∀ i ∈ Cont, ∀ D : Finset (Fin m × Fin m), IsPairPacking D →
      (∀ d ∈ D, (o d.1, o d.2) ∈ E i) → D.card < k2) :
    connectedMatchingNumber (holeGraph a T U u o) + 2 ≤ k1 + k2 := by
  classical
  obtain ⟨M, hM, hMc⟩ := exists_isTouchingMatching_card_eq (G := holeGraph a T U u o) le_rfl
  obtain ⟨h1, h2, h3⟩ := hM
  set I : Finset (Ω × Ω) := M.biUnion fun e =>
    ((e ×ˢ e).filter fun d => d.1 ≠ d.2).image fun d => (o d.1, o d.2) with hI
  have memI : ∀ x ∈ I, ∃ e ∈ M, ∃ p ∈ e, ∃ q ∈ e, p ≠ q ∧ x = (o p, o q) := by
    intro x hx
    rw [hI, Finset.mem_biUnion] at hx
    obtain ⟨e, he, hx⟩ := hx
    rw [Finset.mem_image] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    rw [Finset.mem_filter, Finset.mem_product] at hd
    exact ⟨e, he, d.1, hd.1.1, d.2, hd.1.2, hd.2, rfl⟩
  have Imem : ∀ e ∈ M, ∀ p ∈ e, ∀ q ∈ e, p ≠ q → (o p, o q) ∈ I := by
    intro e he p hp q hq hpq
    rw [hI, Finset.mem_biUnion]
    refine ⟨e, he, Finset.mem_image.2 ⟨(p, q), ?_, rfl⟩⟩
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hp, hq⟩, hpq⟩
  have adj : ∀ e ∈ M, ∀ p ∈ e, ∀ q ∈ e, p ≠ q → ¬ IsHole a T U u (o p) (o q) :=
    fun e he p hp q hq hpq => ((h1 e he).2 hp hq hpq).2
  have pair : ∀ e ∈ M, ∀ p ∈ e, ∀ q ∈ e, p ≠ q → ∀ v ∈ e, v = p ∨ v = q := by
    intro e he p hp q hq hpq v hv
    have hpe : ({p, q} : Finset (Fin m)) = e := Finset.eq_of_subset_of_card_le
      (by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption)
      (by rw [Finset.card_pair hpq, (h1 e he).1])
    rw [← hpe] at hv
    simpa using hv
  have hnohole : ∀ x ∈ I, ¬ IsHole a T U u x.1 x.2 := by
    intro x hx
    obtain ⟨e, he, p, hp, q, hq, hpq, rfl⟩ := memI x hx
    exact adj e he p hp q hq hpq
  have hindep : ∀ x ∈ I, ∀ y ∈ I, ¬ holeConflict a T U u x y := by
    intro x hx y hy hc
    obtain ⟨e, he, p, hp, q, hq, hpq, rfl⟩ := memI x hx
    obtain ⟨f, hf, p', hp', q', hq', hpq', rfl⟩ := memI y hy
    obtain ⟨c11, c12, c21, c22⟩ := hc
    by_cases hef : e = f
    · subst hef
      by_cases hpp : p' = p
      · exact adj e he p hp q' hq' (fun h => hpq' (hpp.trans h)) c12
      · exact adj e he p hp p' hp' (Ne.symm hpp) c11
    · obtain ⟨v, hv, w, hw, hvw⟩ := h3 e he f hf hef
      rcases pair e he p hp q hq hpq v hv with rfl | rfl <;>
        rcases pair f hf p' hp' q' hq' hpq' w hw with rfl | rfl
      · exact hvw.2 c11
      · exact hvw.2 c12
      · exact hvw.2 c21
      · exact hvw.2 c22
  obtain ⟨i, hi, hcovI⟩ := hcov I hnohole hindep
  set M1 := M.filter fun e => ∃ p ∈ e, o p ∈ S i with hM1
  set M2 := M.filter fun e => ¬ ∃ p ∈ e, o p ∈ S i with hM2
  have hsplit : M1.card + M2.card = M.card := Finset.card_filter_add_card_filter_not _
  have hne1 : ∀ e ∈ M1, (e.filter fun p => o p ∈ S i).Nonempty := by
    intro e he
    rw [hM1, Finset.mem_filter] at he
    obtain ⟨p, hp, hpS⟩ := he.2
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hpS⟩⟩
  have hM1le : M1.card ≤ (Finset.univ.filter fun p => o p ∈ S i).card := by
    calc M1.card = ∑ e ∈ M1, 1 := by rw [Finset.card_eq_sum_ones]
      _ ≤ ∑ e ∈ M1, (e.filter fun p => o p ∈ S i).card :=
          Finset.sum_le_sum fun e he => Finset.card_pos.2 (hne1 e he)
      _ = (M1.biUnion fun e => e.filter fun p => o p ∈ S i).card := by
          rw [Finset.card_biUnion]
          intro e he f hf hef
          exact Finset.disjoint_filter_filter
            (h2 e (Finset.mem_of_mem_filter e he) f (Finset.mem_of_mem_filter f hf) hef)
      _ ≤ _ := Finset.card_le_card (by
          intro p hp
          rw [Finset.mem_biUnion] at hp
          obtain ⟨e, -, hp⟩ := hp
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩)
  set D : Finset (Fin m × Fin m) := M2.biUnion fun e => (e ×ˢ e).filter fun d => d.1 < d.2
    with hD
  have memD : ∀ d ∈ D, ∃ e ∈ M2, d.1 ∈ e ∧ d.2 ∈ e ∧ d.1 < d.2 := by
    intro d hd
    rw [hD, Finset.mem_biUnion] at hd
    obtain ⟨e, he, hd⟩ := hd
    rw [Finset.mem_filter, Finset.mem_product] at hd
    exact ⟨e, he, hd.1.1, hd.1.2, hd.2⟩
  have hpack : IsPairPacking D := by
    refine ⟨fun d hd => ?_, fun d hd d' hd' hne => ?_⟩
    · obtain ⟨e, -, -, -, hlt⟩ := memD d hd
      exact ne_of_lt hlt
    · obtain ⟨e, he, h1e, h2e, hlt⟩ := memD d hd
      obtain ⟨f, hf, h1f, h2f, hlt'⟩ := memD d' hd'
      have heM := Finset.mem_of_mem_filter e he
      have hfM := Finset.mem_of_mem_filter f hf
      by_cases hef : e = f
      · subst hef
        exfalso
        apply hne
        rcases pair e heM d.1 h1e d.2 h2e (ne_of_lt hlt) d'.1 h1f with h | h <;>
          rcases pair e heM d.1 h1e d.2 h2e (ne_of_lt hlt) d'.2 h2f with g | g
        · rw [h, g] at hlt'; exact absurd hlt' (lt_irrefl _)
        · exact Prod.ext h.symm g.symm
        · rw [h, g] at hlt'; exact absurd (hlt.trans hlt') (lt_irrefl _)
        · rw [h, g] at hlt'; exact absurd hlt' (lt_irrefl _)
      · have hdisj := Finset.disjoint_left.1 (h2 e heM f hfM hef)
        exact ⟨fun h => hdisj h1e (by rw [h]; exact h1f), fun h => hdisj h1e (by rw [h]; exact h2f),
          fun h => hdisj h2e (by rw [h]; exact h1f), fun h => hdisj h2e (by rw [h]; exact h2f)⟩
  have hM2le : M2.card ≤ D.card := by
    calc M2.card = ∑ e ∈ M2, 1 := by rw [Finset.card_eq_sum_ones]
      _ ≤ ∑ e ∈ M2, ((e ×ˢ e).filter fun d => d.1 < d.2).card := by
          refine Finset.sum_le_sum fun e he => Finset.card_pos.2 ?_
          have heM := Finset.mem_of_mem_filter e he
          obtain ⟨p, hp, q, hq, hpq⟩ :=
            Finset.one_lt_card.1 (by rw [(h1 e heM).1]; norm_num : 1 < e.card)
          rcases lt_or_gt_of_ne hpq with hlt | hlt
          · exact ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hlt⟩⟩
          · exact ⟨(q, p), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hq, hp⟩, hlt⟩⟩
      _ = D.card := by
          rw [hD, Finset.card_biUnion]
          intro e he f hf hef
          refine Finset.disjoint_filter_filter (Finset.disjoint_product.2 (Or.inl ?_))
          exact h2 e (Finset.mem_of_mem_filter e he) f (Finset.mem_of_mem_filter f hf) hef
  have hDE : ∀ d ∈ D, (o d.1, o d.2) ∈ E i := by
    intro d hd
    obtain ⟨e, he, h1e, h2e, hlt⟩ := memD d hd
    have heM := Finset.mem_of_mem_filter e he
    have hnot := (Finset.mem_filter.1 he).2
    rcases hcovI _ (Imem e heM d.1 h1e d.2 h2e (ne_of_lt hlt)) with h | h | h
    · exact (hnot ⟨d.1, h1e, h⟩).elim
    · exact (hnot ⟨d.2, h2e, h⟩).elim
    · exact h
  have hD2 := hE i hi D hpack hDE
  have hS1 := hS i hi
  omega

variable (a T U u)

/-- Count form of the containers (Section 3, as a ratio of cardinalities): if the sum over the
containers of the two product bounds is below `|Ω| ^ m`, some list has `cm + 2 ≤ k1 + k2`. -/
theorem exists_cm_add_two_le_of_count [Fintype Ω] {ι : Type*}
    {Cont : Finset ι} {S : ι → Finset Ω} {E : ι → Finset (Ω × Ω)}
    (hcov : IsContainerCover a T U u Cont S E) {m k1 k2 : ℕ}
    (hcount : ∑ i ∈ Cont, (m.choose k1 * (S i).card ^ k1 * Fintype.card Ω ^ (m - k1) +
      m ^ (2 * k2) * (E i).card ^ k2 * Fintype.card Ω ^ (m - 2 * k2)) < Fintype.card Ω ^ m) :
    ∃ o : Fin m → Ω, connectedMatchingNumber (holeGraph a T U u o) + 2 ≤ k1 + k2 := by
  classical
  let badS : ι → Finset (Fin m → Ω) := fun i =>
    ((Finset.univ : Finset (Fin m)).powersetCard k1).biUnion fun P =>
      Finset.univ.filter fun o : Fin m → Ω => ∀ p ∈ P, o p ∈ S i
  let badE : ι → Finset (Fin m → Ω) := fun i =>
    (pairPackings m k2).biUnion fun D =>
      Finset.univ.filter fun o : Fin m → Ω => ∀ d ∈ D, (o d.1, o d.2) ∈ E i
  have hbS : ∀ i, (badS i).card ≤ m.choose k1 * (S i).card ^ k1 * Fintype.card Ω ^ (m - k1) := by
    intro i
    refine Finset.card_biUnion_le.trans (le_of_eq ?_)
    calc ∑ P ∈ (Finset.univ : Finset (Fin m)).powersetCard k1,
          (Finset.univ.filter fun o : Fin m → Ω => ∀ p ∈ P, o p ∈ S i).card
        = ∑ P ∈ (Finset.univ : Finset (Fin m)).powersetCard k1,
            (S i).card ^ k1 * Fintype.card Ω ^ (m - k1) := by
          refine Finset.sum_congr rfl fun P hP => ?_
          rw [card_filter_forall_mem, (Finset.mem_powersetCard.1 hP).2]
      _ = m.choose k1 * (S i).card ^ k1 * Fintype.card Ω ^ (m - k1) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_assoc]
  have hbE : ∀ i, (badE i).card ≤
      m ^ (2 * k2) * (E i).card ^ k2 * Fintype.card Ω ^ (m - 2 * k2) := by
    intro i
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ D ∈ pairPackings m k2,
          (Finset.univ.filter fun o : Fin m → Ω => ∀ d ∈ D, (o d.1, o d.2) ∈ E i).card
        ≤ ∑ D ∈ pairPackings m k2, (E i).card ^ k2 * Fintype.card Ω ^ (m - 2 * k2) := by
          refine Finset.sum_le_sum fun D hD => ?_
          have hD' := hD
          rw [pairPackings, Finset.mem_filter, Finset.mem_powersetCard] at hD'
          have := card_filter_forall_pair_le D hD'.2 (E i)
          rwa [hD'.1.2] at this
      _ = (pairPackings m k2).card * ((E i).card ^ k2 * Fintype.card Ω ^ (m - 2 * k2)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m ^ (2 * k2) * ((E i).card ^ k2 * Fintype.card Ω ^ (m - 2 * k2)) :=
          Nat.mul_le_mul_right _ (card_pairPackings_le m k2)
      _ = _ := by rw [mul_assoc]
  obtain ⟨o, ho⟩ := exists_sample_of_card_lt (Cont.biUnion fun i => badS i ∪ badE i) (by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_biUnion_le (lt_of_le_of_lt (Finset.sum_le_sum fun i _ =>
      (Finset.card_union_le _ _).trans (Nat.add_le_add (hbS i) (hbE i))) hcount))
  refine ⟨o, cm_add_two_le_of_cover hcov o (fun i hi => ?_) (fun i hi D hD hDE => ?_)⟩
  · by_contra hk
    obtain ⟨P, hP, hPc⟩ := Finset.exists_subset_card_eq (not_lt.1 hk)
    apply ho
    rw [Finset.mem_biUnion]
    refine ⟨i, hi, Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨P, ?_, ?_⟩)⟩
    · exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hPc⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun p hp => (Finset.mem_filter.1 (hP hp)).2⟩
  · by_contra hk
    obtain ⟨D', hD', hD'c⟩ := Finset.exists_subset_card_eq (not_lt.1 hk)
    apply ho
    rw [Finset.mem_biUnion]
    refine ⟨i, hi, Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨D', ?_, ?_⟩)⟩
    · rw [pairPackings, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, hD'c⟩, hD.subset hD'⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun d hd => hDE d (hD' hd)⟩

open Real in
/-- The hypothesis `hconf` over `Finset.univ` is unsatisfiable for symmetric `T` as soon as a capped
law is carried by hole pairs (`not_supersaturation_univ`); superseded by
`exists_cm_add_two_le_of_supersaturation_residual` and `exists_cm_lt_of_supersaturation_units`. -/
theorem exists_cm_add_two_le_of_supersaturation [Fintype Ω] [Nonempty Ω]
    {A B ε : ℝ} (hA : 0 < A) (hB : 1 ≤ B) (hε : 0 < ε) (hε1 : ε < 1)
    (hconf : ∀ σ, IsCappedLaw (fun _ : Ω => 1 / (Fintype.card Ω : ℝ)) Finset.univ A B σ →
      ε ≤ conflictMass (holeConflict a T U u) σ)
    {m k1 k2 : ℕ} (hk1 : k1 ≤ m) (hk2 : 2 * k2 ≤ m)
    (hcount : ((Finset.univ.filter fun F : Finset (Ω × Ω) =>
        F.card ≤ 1 + ⌈log B / (-log (1 - ε))⌉₊).card : ℝ) *
        ((m.choose k1 : ℝ) / A ^ k1 + (m : ℝ) ^ (2 * k2) / B ^ k2) < 1) :
    ∃ o : Fin m → Ω, connectedMatchingNumber (holeGraph a T U u o) + 2 ≤ k1 + k2 := by
  classical
  set n : ℝ := (Fintype.card Ω : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have hn0' : n ≠ 0 := hn0.ne'
  have hB0 : 0 < B := by linarith
  set μ : Ω → ℝ := fun _ => 1 / n with hμ
  have hμpos : ∀ x, 0 < μ x := fun _ => by rw [hμ]; positivity
  have hμ1 : ∑ x, μ x = 1 := by
    simp only [hμ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hn]
    field_simp
  set c : ℝ := (m.choose k1 : ℝ) / A ^ k1 + (m : ℝ) ^ (2 * k2) / B ^ k2 with hc
  set Cont := Finset.univ.filter fun F : Finset (Ω × Ω) =>
    F.card ≤ 1 + ⌈log B / (-log (1 - ε))⌉₊ with hCont
  set Tm : Finset (Ω × Ω) → Finset (Ω × Ω) := fun F =>
    fpTerminal (cappedLaws μ A B) (fun p => μ p.1 * μ p.2) (holeConflict a T U u)
      Finset.univ F with hTm
  have hcut : ∀ R : Finset (Ω × Ω), ∃ S : Finset Ω, ∃ E : Finset (Ω × Ω),
      (∑ x ∈ S, μ x < 1 / A ∧ ∑ p ∈ E, μ p.1 * μ p.2 < 1 / B) ∧
      ((¬ ∃ σ, IsCappedLaw μ R A B σ) → ∀ p ∈ R, p.1 ∈ S ∨ p.2 ∈ S ∨ p ∈ E) := by
    intro R
    by_cases h : ∃ σ, IsCappedLaw μ R A B σ
    · refine ⟨∅, ∅, ⟨?_, ?_⟩, fun h' => absurd h h'⟩
      · rw [Finset.sum_empty]; exact one_div_pos.2 hA
      · rw [Finset.sum_empty]; exact one_div_pos.2 hB0
    · obtain ⟨S, E, -, hS, hE, hcv⟩ :=
        terminal_cut_paper μ (fun x => (hμpos x).le) R hA hB0 h
      exact ⟨S, E, ⟨hS, hE⟩, fun _ => hcv⟩
  choose Sf Ef hSE hcovf using hcut
  have hcov : IsContainerCover a T U u Cont (fun F => Sf (Tm F)) (fun F => Ef (Tm F)) := by
    intro I _ hind
    obtain ⟨F, -, hIT, hno, hcard, -⟩ := fingerprint_capped μ hμpos hμ1 hA hB
      (holeConflict a T U u) Finset.univ hε hε1 hconf I (Finset.subset_univ _) hind
    refine ⟨F, ?_, fun x hx => hcovf (Tm F) hno x (hIT hx)⟩
    rw [hCont, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hcard⟩
  have hS' : ∀ F, ((Sf (Tm F)).card : ℝ) ≤ n / A := by
    intro F
    have h := (hSE (Tm F)).1
    simp only [hμ, Finset.sum_const, nsmul_eq_mul] at h
    have he : ((Sf (Tm F)).card : ℝ) = (Sf (Tm F)).card * (1 / n) * n := by field_simp
    rw [he, div_eq_mul_one_div n A, mul_comm n]
    exact mul_le_mul_of_nonneg_right h.le hn0.le
  have hE' : ∀ F, ((Ef (Tm F)).card : ℝ) ≤ n ^ 2 / B := by
    intro F
    have h := (hSE (Tm F)).2
    simp only [hμ, Finset.sum_const, nsmul_eq_mul] at h
    have he : ((Ef (Tm F)).card : ℝ) = (Ef (Tm F)).card * (1 / n * (1 / n)) * n ^ 2 := by
      field_simp
    rw [he, div_eq_mul_one_div (n ^ 2) B, mul_comm (n ^ 2)]
    exact mul_le_mul_of_nonneg_right h.le (by positivity)
  have hterm : ∀ F, (m.choose k1 : ℝ) * ((Sf (Tm F)).card : ℝ) ^ k1 * n ^ (m - k1) +
      (m : ℝ) ^ (2 * k2) * ((Ef (Tm F)).card : ℝ) ^ k2 * n ^ (m - 2 * k2) ≤ n ^ m * c := by
    intro F
    have h1 : ((Sf (Tm F)).card : ℝ) ^ k1 * n ^ (m - k1) ≤ n ^ m / A ^ k1 := by
      calc ((Sf (Tm F)).card : ℝ) ^ k1 * n ^ (m - k1) ≤ (n / A) ^ k1 * n ^ (m - k1) := by
            gcongr; exact hS' F
        _ = n ^ m / A ^ k1 := by
            rw [div_pow, div_mul_eq_mul_div, ← pow_add, Nat.add_sub_cancel' hk1]
    have h2 : ((Ef (Tm F)).card : ℝ) ^ k2 * n ^ (m - 2 * k2) ≤ n ^ m / B ^ k2 := by
      calc ((Ef (Tm F)).card : ℝ) ^ k2 * n ^ (m - 2 * k2)
          ≤ (n ^ 2 / B) ^ k2 * n ^ (m - 2 * k2) := by
            gcongr; exact hE' F
        _ = n ^ m / B ^ k2 := by
            rw [div_pow, div_mul_eq_mul_div, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hk2]
    calc (m.choose k1 : ℝ) * ((Sf (Tm F)).card : ℝ) ^ k1 * n ^ (m - k1) +
          (m : ℝ) ^ (2 * k2) * ((Ef (Tm F)).card : ℝ) ^ k2 * n ^ (m - 2 * k2)
        = (m.choose k1 : ℝ) * (((Sf (Tm F)).card : ℝ) ^ k1 * n ^ (m - k1)) +
          (m : ℝ) ^ (2 * k2) * (((Ef (Tm F)).card : ℝ) ^ k2 * n ^ (m - 2 * k2)) := by ring
      _ ≤ (m.choose k1 : ℝ) * (n ^ m / A ^ k1) + (m : ℝ) ^ (2 * k2) * (n ^ m / B ^ k2) := by
          gcongr
      _ = n ^ m * c := by rw [hc]; ring
  refine exists_cm_add_two_le_of_count a T U u hcov ?_
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  refine lt_of_le_of_lt (Finset.sum_le_sum fun F _ => hterm F) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (Cont.card : ℝ) * (n ^ m * c) = (Cont.card * c) * n ^ m := by ring
    _ < 1 * n ^ m := mul_lt_mul_of_pos_right hcount (pow_pos hn0 m)
    _ = n ^ m := one_mul _

open Real in
/-- The hypothesis `hconf` over `Finset.univ` is unsatisfiable for symmetric `T` as soon as a capped
law is carried by hole pairs (`not_supersaturation_univ`); superseded by
`exists_cm_add_two_le_of_supersaturation_residual` and `exists_cm_lt_of_supersaturation_units`. -/
theorem exists_cm_lt_of_supersaturation [Fintype Ω] [Nonempty Ω]
    {A B ε : ℝ} (hA : 0 < A) (hB : 1 ≤ B) (hε : 0 < ε) (hε1 : ε < 1)
    (hconf : ∀ σ, IsCappedLaw (fun _ : Ω => 1 / (Fintype.card Ω : ℝ)) Finset.univ A B σ →
      ε ≤ conflictMass (holeConflict a T U u) σ)
    {m : ℕ} (hm : 2 ≤ m)
    (hcount : ((Finset.univ.filter fun F : Finset (Ω × Ω) =>
        F.card ≤ 1 + ⌈log B / (-log (1 - ε))⌉₊).card : ℝ) *
        ((m.choose ⌈(m : ℚ) / 200⌉₊ : ℝ) / A ^ ⌈(m : ℚ) / 200⌉₊ +
          (m : ℝ) ^ (2 * ⌈(m : ℚ) / 200⌉₊) / B ^ ⌈(m : ℚ) / 200⌉₊) < 1) :
    ∃ o : Fin m → Ω, (connectedMatchingNumber (holeGraph a T U u o) : ℚ) < (m : ℚ) / 100 := by
  have hk : (⌈(m : ℚ) / 200⌉₊ : ℚ) < (m : ℚ) / 200 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmq : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have h2k : 2 * ⌈(m : ℚ) / 200⌉₊ ≤ m := by
    have h' : ((2 * ⌈(m : ℚ) / 200⌉₊ : ℕ) : ℚ) < ((m + 1 : ℕ) : ℚ) := by push_cast; linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h')
  obtain ⟨o, ho⟩ := exists_cm_add_two_le_of_supersaturation a T U u hA hB hε hε1 hconf
    (by omega) h2k hcount
  refine ⟨o, ?_⟩
  have h' : ((connectedMatchingNumber (holeGraph a T U u o) + 2 : ℕ) : ℚ) ≤
      ((⌈(m : ℚ) / 200⌉₊ + ⌈(m : ℚ) / 200⌉₊ : ℕ) : ℚ) := by exact_mod_cast ho
  push_cast at h'
  linarith

end Holes

end HadwigerAndPlane
