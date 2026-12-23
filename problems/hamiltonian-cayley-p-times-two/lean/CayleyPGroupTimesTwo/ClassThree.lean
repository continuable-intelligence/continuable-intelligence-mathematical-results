import CayleyPGroupTimesTwo.ClassTwo

set_option autoImplicit false

/-!
# The case `P' ≅ C_p × C_p`, class three: the centralizing branch

* `commutator_top_ne`: in a finite `p`-group, `⁅N, P⁆ ≠ N` for every normal `N ≠ 1` (the lower
  central series reaches `1`);
* `gamma_three_central`: if `|P'| = p²` and `P'` is not central, then `γ₃ = ⁅P', P⁆` is central,
  inside `P'`, of order `p`;
* `hasHamiltonianCycle_of_minimal_centralizing`: `S₀ ⊆ S` minimal generating, `o ∈ S₀` odd,
  `c ∈ S₀ \ {o}`
  with every commutator `[c, x]`, `x ∈ S₀ \ {c}`, in `N` ⟹ Hamiltonian cycle (Burnside's basis
  theorem gives `φ c ∉ ⟨φ (S₀ \ {c})⟩`; `hasHamiltonianCycle_of_centralizing`);
* `hasHamiltonianCycle_of_class_three_centralizing`: the same at the case, class three, with
  `N = γ₃`.

Uniform in `p` and `P`; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- **`⁅N, P⁆ ≠ N` for a nontrivial normal subgroup of a finite `p`-group.** Otherwise `N` lies in
every term of the lower central series, which reaches `⊥`. -/
theorem commutator_top_ne {p : ℕ} (hp : p.Prime) {P : Type} [Group P] [Finite P]
    (hP : IsPGroup p P) (N : Subgroup P) (hN : N ≠ ⊥) : ⁅N, (⊤ : Subgroup P)⁆ ≠ N := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  have hle : ∀ k, N ≤ (⊤ : Subgroup P).lowerCentralSeries k := by
    intro k
    induction k with
    | zero => exact le_top
    | succ k ih =>
      rw [Subgroup.lowerCentralSeries_succ, ← h]
      exact Subgroup.commutator_mono ih le_rfl
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 hP.isNilpotent
  exact hN (eq_bot_iff.2 (hn ▸ hle n))

/-- A subgroup whose commutator with `⊤` is trivial is central. -/
theorem le_center_of_commutator_top_eq_bot {P : Type} [Group P] {N : Subgroup P}
    (h : ⁅N, (⊤ : Subgroup P)⁆ = ⊥) : N ≤ Subgroup.center P := by
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.coe_top,
    Subgroup.centralizer_univ] at h
  exact h

/-- **`γ₃` at the case, class three.** If `|P'| = p²` and `P'` is not central, then
`γ₃ = ⁅P', P⁆` is central, contained in `P'` and of order `p`. -/
theorem gamma_three_central {p : ℕ} (hp : p.Prime) {P : Type} [Group P] [Finite P]
    (hP : IsPGroup p P) (hcard : Nat.card (commutator P) = p ^ 2)
    (hnc : ¬ commutator P ≤ Subgroup.center P) :
    ⁅commutator P, (⊤ : Subgroup P)⁆ ≤ Subgroup.center P ∧
      ⁅commutator P, (⊤ : Subgroup P)⁆ ≤ commutator P ∧
      Nat.card (⁅commutator P, (⊤ : Subgroup P)⁆ : Subgroup P) = p := by
  have : Fact p.Prime := ⟨hp⟩
  set N := ⁅commutator P, (⊤ : Subgroup P)⁆ with hNdef
  have hNle : N ≤ commutator P := Subgroup.commutator_le_left _ _
  have hNbot : N ≠ ⊥ := fun h => hnc (le_center_of_commutator_top_eq_bot h)
  have hP'bot : commutator P ≠ ⊥ := fun h => hnc (by rw [h]; exact bot_le)
  have hNne : N ≠ commutator P := commutator_top_ne hp hP _ hP'bot
  -- `|N|` divides `p²`, is not `1` and not `p²`
  have hdvd : Nat.card N ∣ p ^ 2 := hcard ▸ Subgroup.card_dvd_of_le hNle
  obtain ⟨i, hi2, hi⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact hNbot (Subgroup.card_eq_one.1 (by rw [hi, pow_zero]))
  have hi2' : i ≠ 2 := by
    rintro rfl
    exact hNne (Subgroup.eq_of_le_of_card_ge hNle (by rw [hi, hcard]))
  have hi1 : i = 1 := by omega
  rw [hi1, pow_one] at hi
  refine ⟨?_, hNle, hi⟩
  -- `⁅N, P⁆` is a proper subgroup of `N`, of order dividing `p`, hence trivial
  apply le_center_of_commutator_top_eq_bot
  have hN'le : ⁅N, (⊤ : Subgroup P)⁆ ≤ N := Subgroup.commutator_le_left _ _
  by_contra hne
  have hN'ne : ⁅N, (⊤ : Subgroup P)⁆ ≠ N := commutator_top_ne hp hP _ hNbot
  have hdvd' : Nat.card (⁅N, (⊤ : Subgroup P)⁆ : Subgroup P) ∣ p :=
    hi ▸ Subgroup.card_dvd_of_le hN'le
  rcases (Nat.dvd_prime hp).1 hdvd' with h1 | h1
  · exact hne (Subgroup.card_eq_one.1 h1)
  · exact hN'ne (Subgroup.eq_of_le_of_card_ge hN'le (by rw [h1, hi]))

/-- **The centralizing step from a minimal generating set.** Let `p` be an odd prime, `P` a finite
`p`-group
with the strong-induction hypothesis of `ResidualStatement`, `N ≤ Z(P) ∩ P'` of order `p`, `S`
connected, `S₀ ⊆ S` a minimal generating set, `o ∈ S₀` odd and `c ∈ S₀ \ {o}` with
`[c, x] ∈ N` for every `x ∈ S₀ \ {c}`. Then `mulCayley S` has a Hamiltonian cycle: central `c`
by `hasHamiltonianCycle_of_central_odd` or `hasHamiltonianCycle_of_central_even`, otherwise
Burnside's basis theorem gives `φ c ∉ ⟨φ (S₀ \ {c})⟩` over `P / N` and the centralizing step
(`hasHamiltonianCycle_of_centralizing`) applies. -/
theorem hasHamiltonianCycle_of_minimal_centralizing {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {P : Type} [Group P] [Fintype P] [DecidableEq P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
        AllCayleyHamiltonian (Q × C2))
    (N : Subgroup P) (hNc : N ≤ Subgroup.center P) (hNP' : N ≤ commutator P)
    (hNp : Nat.card N = p) (S S₀ : Set (P × C2)) (hS₀S : S₀ ⊆ S)
    (hS₀gen : Subgroup.closure S₀ = ⊤)
    (hmin : ∀ A, A ⊆ S₀ → Subgroup.closure A = ⊤ → A = S₀) {o c : P × C2} (hoS₀ : o ∈ S₀)
    (ho : o.2 = zeta) (hcS₀ : c ∈ S₀) (hco : c ≠ o)
    (hcomm : ∀ x ∈ S₀ \ {c}, c.1⁻¹ * x.1⁻¹ * c.1 * x.1 ∈ N) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : N.Normal := normal_of_le_center hNc
  have hconn : (mulCayley S).Connected := by
    rw [connected_iff_closure_eq_top, eq_top_iff, ← hS₀gen]
    exact Subgroup.closure_mono hS₀S
  have h3 : 3 ≤ Fintype.card (P × C2) := by
    rw [card_prod_C2, ← Nat.card_eq_fintype_card]
    have h1 := Subgroup.card_le_card_group N
    have h2 : 0 < Nat.card P := Nat.card_pos
    have := hp.two_le
    omega
  set T := S₀ \ {c} with hTdef
  have hTS₀ : T ⊆ S₀ := Set.sdiff_subset
  have hTS : T ⊆ S := hTS₀.trans hS₀S
  have hoT : o ∈ T := ⟨hoS₀, fun h => hco (Set.mem_singleton_iff.1 h).symm⟩
  have hcS : c ∈ S := hS₀S hcS₀
  have hinsert : insert c T = S₀ :=
    Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hcS₀)
  set φ₂ : P × C2 →* (P ⧸ commutator P) × C2 :=
    MonoidHom.prodMap (QuotientGroup.mk' (commutator P)) (MonoidHom.id C2) with hφ₂def
  have hφ₂ : Function.Surjective φ₂ := fun q => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective q.1
    exact ⟨(y, q.2), Prod.ext hy rfl⟩
  have hPodd : Odd (Nat.card P) := by
    obtain ⟨m, hm⟩ := hP.exists_card_eq
    rw [hm]
    exact (hp.odd_of_ne_two hp2).pow
  have hzeta : ∀ A : Set (P × C2), o ∈ A → ((1 : P), zeta) ∈ Subgroup.closure A := by
    intro A hoA
    have h := (Subgroup.closure A).pow_mem (Subgroup.subset_closure hoA) (Nat.card P)
    have ho' : o ^ Nat.card P = ((1 : P), zeta) :=
      Prod.ext (by rw [Prod.pow_fst]; exact pow_card_eq_one')
        (by rw [Prod.pow_snd, ho, zeta_pow_odd hPodd])
    rwa [ho'] at h
  have hQgen : Subgroup.closure (φ₂ '' S₀) = ⊤ := by
    rw [← MonoidHom.map_closure, hS₀gen, Subgroup.map_top_of_surjective _ hφ₂]
  have hcK : φ₂ c ∉ Subgroup.closure (φ₂ '' T) := by
    intro hc'
    have hT : Subgroup.closure T = ⊤ := by
      apply eq_top_of_map_commutator hp hP (hzeta T hoT)
      rw [MonoidHom.map_closure, eq_top_iff, ← hQgen, Subgroup.closure_le, ← hinsert,
        Set.image_insert_eq, Set.insert_subset_iff]
      exact ⟨hc', Subgroup.subset_closure⟩
    have hcT : c ∈ T := (hmin T hTS₀ hT) ▸ hcS₀
    exact hcT.2 rfl
  by_cases hcc : c.1 ∈ Subgroup.center P
  · have hc1 : c ≠ 1 := by
      rintro rfl
      exact hcK (by rw [map_one]; exact Subgroup.one_mem _)
    obtain ⟨t, ε⟩ := c
    rcases C2_eq_one_or_zeta ε with rfl | rfl
    · exact hasHamiltonianCycle_of_central_even hP hIH S hconn hcc
        (fun h => hc1 (Prod.ext h rfl)) hcS
    · exact hasHamiltonianCycle_of_central_odd hp hp2 hP h3 S hconn hcc hcS
  refine hasHamiltonianCycle_of_centralizing hp hp2 hP hIH N hNc hNp S T hTS hoT ho hcS hcc
    hcomm ?_ ?_
  · intro h
    apply hcK
    have h' := Subgroup.mem_map_of_mem (MonoidHom.prodMap
      (QuotientGroup.map N (commutator P) (MonoidHom.id P) hNP') (MonoidHom.id C2)) h
    rw [MonoidHom.map_closure, Set.image_image] at h'
    exact h'
  · rw [hinsert, ← MonoidHom.map_closure, hS₀gen, Subgroup.map_top_of_surjective]
    intro q
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective q.1
    exact ⟨(y, q.2), Prod.ext hy rfl⟩

/-- **The case `P' ≅ C_p × C_p`, class three, centralizing branch.** Let `p` be
an odd prime, `P` a finite `p`-group with the strong-induction hypothesis of `ResidualStatement`,
`|P'| = p²` and `P'` not central (class three). If some minimal generating set `S₀ ⊆ S` has an odd
`o` and a further `c` whose commutators with `S₀ \ {c}` lie in `γ₃ = ⁅P', P⁆`, then `mulCayley S`
has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_class_three_centralizing {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {P : Type} [Group P] [Fintype P] [DecidableEq P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
        AllCayleyHamiltonian (Q × C2))
    (hcard : Nat.card (commutator P) = p ^ 2) (hnc : ¬ commutator P ≤ Subgroup.center P)
    (S S₀ : Set (P × C2)) (hS₀S : S₀ ⊆ S) (hS₀gen : Subgroup.closure S₀ = ⊤)
    (hmin : ∀ A, A ⊆ S₀ → Subgroup.closure A = ⊤ → A = S₀) {o c : P × C2} (hoS₀ : o ∈ S₀)
    (ho : o.2 = zeta) (hcS₀ : c ∈ S₀) (hco : c ≠ o)
    (hcomm : ∀ x ∈ S₀ \ {c}, c.1⁻¹ * x.1⁻¹ * c.1 * x.1 ∈ ⁅commutator P, (⊤ : Subgroup P)⁆) :
    HasHamiltonianCycle (mulCayley S) := by
  obtain ⟨hNc, hNP', hNp⟩ := gamma_three_central hp hP hcard hnc
  exact hasHamiltonianCycle_of_minimal_centralizing hp hp2 hP hIH _ hNc hNP' hNp S S₀ hS₀S
    hS₀gen hmin hoS₀ ho hcS₀ hco hcomm

end CayleyPGroupTimesTwo
