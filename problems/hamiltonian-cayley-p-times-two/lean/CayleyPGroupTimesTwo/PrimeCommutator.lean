import CayleyPGroupTimesTwo.PrismStep

set_option autoImplicit false

/-!
# Commutator subgroup of prime order

`hasHamiltonianCycle_of_card_commutator`: for an odd prime `p` and a finite `p`-group `P` with
`|P'| = p`, every connected Cayley graph `mulCayley S` on `P × ℤ₂` in which no element `x ≠ 1`
of `S` has central projection (the last hypothesis of `ResidualStatement`) has a Hamiltonian cycle.

The theorem is an instance of `hasHamiltonianCycle_of_prism` (file `PrismStep.lean`) with the data:

* `Q = P^{ab} × ℤ₂`, `φ = Abelianization.of × id`, `ker φ = P' × 1` of order `p`, central because
  a commutator subgroup of prime order of a `p`-group is central
  (`commutator_le_center_of_card_eq_prime`: otherwise `⁅P', P⁆ = P'` and `P'` lies in every term of
  the lower central series, against nilpotency);
* an odd label `o ∈ S` and a finite set `T ⊆ S` containing `o`, of maximal size such that `φ(T)`
  does not generate `Q` (`{o}` qualifies: if `φ o` generated `Q`, `o` would be central);
  `K = ⟨φ(T)⟩`, and `c ∈ S` with `φ c ∉ K`, so that `⟨φ c⟩ K = Q` by maximality and `Q / K` is
  cyclic of order `R = orderOf (φ c K) ≥ 2`;
* `K ≅ K₁ × ℤ₂` (`K` contains `(φ o)^{|P^{ab}|} = (1, ζ)`), `K₁` a nontrivial commutative
  `p`-group (it contains `(of o.1)²`, and `of o.1 ≠ 1` since `o.1 ∉ P' ≤ Z(P)`); the Hamiltonian
  cycle of `K` comes from `hamiltonian_of_commGroup` and its labels are lifted to `T`;
* `c ≠ 1` lies in `S`, so it is not central.

Literature placement (cited, outside Lean): is covered by E. Ghaderpour, D. W. Morris,
arXiv:1111.6216v1, Theorem 1.2 (nilpotent groups with cyclic commutator subgroup;
`(P × ℤ₂)' = P' × 1`). Here it is a case of the proof toward `P'` noncyclic, not a result.
No enumeration: the maximal set `T` is an extremal choice; no case is checked one by one.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- A commutator subgroup of prime order of a finite `p`-group is central. -/
theorem commutator_le_center_of_card_eq_prime {p : ℕ} (hp : p.Prime) {P : Type} [Group P]
    [Finite P] (hP : IsPGroup p P) (hcard : Nat.card (commutator P) = p) :
    commutator P ≤ Subgroup.center P := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← Subgroup.commutator_top_right_eq_bot_iff_le_center]
  have hle : ⁅commutator P, (⊤ : Subgroup P)⁆ ≤ commutator P :=
    Subgroup.commutator_le_left _ _
  have hdvd : Nat.card (⁅commutator P, (⊤ : Subgroup P)⁆ : Subgroup P) ∣ p :=
    hcard ▸ Subgroup.card_dvd_of_le hle
  rcases (Nat.dvd_prime hp).1 hdvd with h1 | h1
  · exact Subgroup.card_eq_one.1 h1
  · exfalso
    have heq : ⁅commutator P, (⊤ : Subgroup P)⁆ = commutator P :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [h1, hcard])
    have hlcs : ∀ n, commutator P ≤ (⊤ : Subgroup P).lowerCentralSeries (n + 1) := by
      intro n
      induction n with
      | zero => rw [Subgroup.top_lowerCentralSeries_one]
      | succ n ih =>
        rw [Subgroup.lowerCentralSeries_succ, ← heq]
        exact Subgroup.commutator_mono ih le_rfl
    obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 hP.isNilpotent
    have h := hlcs n
    rw [Subgroup.lowerCentralSeries_succ, hn, Subgroup.commutator_bot_left, le_bot_iff] at h
    rw [h, Subgroup.card_bot] at hcard
    exact hp.one_lt.ne hcard

/-- The abelianization map is onto. -/
theorem abelianization_of_surjective (P : Type) [Group P] :
    Function.Surjective (Abelianization.of : P →* Abelianization P) := fun x =>
  QuotientGroup.mk_surjective x

/-- An element of `S` with central projection is `1`, so every other element is not central. -/
theorem exists_not_commute_of_residual {P : Type} [Group P] {S : Set (P × C2)}
    (hres : ∀ x ∈ S, x.1 ∈ Subgroup.center P → x = 1) {c : P × C2} (hc : c ∈ S)
    (hc1 : c ≠ 1) : ∃ g : P × C2, c * g ≠ g * c := by
  have hnc : c.1 ∉ Subgroup.center P := fun h => hc1 (hres c hc h)
  rw [Subgroup.mem_center_iff] at hnc
  push Not at hnc
  obtain ⟨h, hh⟩ := hnc
  refine ⟨(h, 1), fun he => hh ?_⟩
  exact (congrArg Prod.fst he).symm

/-- If every image `φ g` is a power of `φ o` and the kernel is central, `o` is central. -/
theorem commute_of_forall_mem_zpowers {G Q : Type} [Group G] [Group Q] (φ : G →* Q)
    (hker : φ.ker ≤ Subgroup.center G) (o : G) (h : ∀ g, φ g ∈ Subgroup.zpowers (φ o))
    (g : G) : o * g = g * o := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (h g)
  have hν : (o ^ n)⁻¹ * g ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hn, inv_mul_cancel]
  have hcen := Subgroup.mem_center_iff.1 (hker hν) o
  have hg : g = o ^ n * ((o ^ n)⁻¹ * g) := by rw [mul_inv_cancel_left]
  calc o * g = o * (o ^ n * ((o ^ n)⁻¹ * g)) := by rw [← hg]
    _ = o ^ n * (o * ((o ^ n)⁻¹ * g)) := by
        rw [← mul_assoc, (Commute.self_zpow o n).eq, mul_assoc]
    _ = o ^ n * (((o ^ n)⁻¹ * g) * o) := by rw [hcen]
    _ = g * o := by rw [← mul_assoc, ← hg]

/-- **Commutator subgroup of prime order.** For an odd prime `p` and a finite `p`-group `P`
with `|P'| = p`, every connected Cayley graph `mulCayley S` on `P × ℤ₂` in which no element
`x ≠ 1` of `S` has central projection has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_card_commutator {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P)
    (hcard : Nat.card (commutator P) = p) (S : Set (P × C2))
    (hconn : (mulCayley S).Connected) (hres : ∀ x ∈ S, x.1 ∈ Subgroup.center P → x = 1) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  let _instP : Fintype P := Fintype.ofFinite _
  have : Fact p.Prime := ⟨hp⟩
  have hPZ := commutator_le_center_of_card_eq_prime hp hP hcard
  have hsurjA := abelianization_of_surjective P
  have : Finite (Abelianization P) := Finite.of_surjective _ hsurjA
  let _instA : Fintype (Abelianization P) := Fintype.ofFinite _
  have hA : IsPGroup p (Abelianization P) := hP.of_surjective _ hsurjA
  let φ : P × C2 →* Abelianization P × C2 :=
    MonoidHom.prodMap Abelianization.of (MonoidHom.id C2)
  have hφ : Function.Surjective φ := fun q => by
    obtain ⟨y, hy⟩ := hsurjA q.1
    exact ⟨(y, q.2), Prod.ext hy rfl⟩
  have hmemker : ∀ x : P × C2, x ∈ φ.ker ↔ x.1 ∈ commutator P ∧ x.2 = 1 := by
    intro x
    rw [MonoidHom.mem_ker, ← Abelianization.ker_of, MonoidHom.mem_ker, Prod.ext_iff]
    rfl
  have hker : φ.ker ≤ Subgroup.center (P × C2) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := (hmemker x).1 hx
    rw [Subgroup.mem_center_iff]
    intro g
    exact Prod.ext (Subgroup.mem_center_iff.1 (hPZ hx1) g.1) (mul_comm _ _)
  have hcardker : Nat.card φ.ker = p := by
    rw [← hcard]
    refine Nat.card_congr (Equiv.ofBijective (fun x => (⟨x.1.1, ((hmemker x).1 x.2).1⟩ :
      commutator P)) ⟨fun x y hxy => ?_, fun y => ⟨⟨(y.1, 1), (hmemker _).2 ⟨y.2, rfl⟩⟩, rfl⟩⟩)
    have h1 := congrArg Subtype.val hxy
    exact Subtype.ext (Prod.ext h1 (((hmemker x).1 x.2).2.trans ((hmemker y).1 y.2).2.symm))
  -- an odd label `o`; `φ o` alone does not generate (else `o` would be central)
  obtain ⟨o, hoS, ho⟩ := exists_odd_of_connected S hconn
  have ho1 : o ≠ 1 := fun h => zeta_ne_one (by rw [← ho, h]; rfl)
  have hclS : Subgroup.closure (φ '' S) = ⊤ := by
    rw [← MonoidHom.map_closure, (connected_iff_closure_eq_top S).1 hconn,
      ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.2 hφ
  have hono : Subgroup.closure (φ '' ({o} : Set (P × C2))) ≠ ⊤ := by
    intro h
    obtain ⟨g, hg⟩ := exists_not_commute_of_residual hres hoS ho1
    apply hg
    refine commute_of_forall_mem_zpowers φ hker o (fun g => ?_) g
    rw [Subgroup.zpowers_eq_closure, ← Set.image_singleton, h]
    exact Subgroup.mem_top _
  -- a maximal set `T ⊆ S` containing `o` whose image does not generate
  let good : Finset (P × C2) → Prop := fun T =>
    (↑T : Set (P × C2)) ⊆ S ∧ o ∈ T ∧ Subgroup.closure (φ '' (↑T : Set (P × C2))) ≠ ⊤
  have hgood0 : good {o} := by
    refine ⟨?_, Finset.mem_singleton_self o, ?_⟩
    · rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact hoS
    · rw [Finset.coe_singleton]; exact hono
  obtain ⟨T, hT, hTmax⟩ := Finset.exists_max_image (Finset.univ.filter good) Finset.card
    ⟨{o}, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgood0⟩⟩
  obtain ⟨hTS, hoT, hTne⟩ := (Finset.mem_filter.1 hT).2
  set K := Subgroup.closure (φ '' (↑T : Set (P × C2))) with hKdef
  obtain ⟨c, hcS, hcK⟩ : ∃ c ∈ S, φ c ∉ K := by
    by_contra h
    push Not at h
    apply hTne
    rw [eq_top_iff, ← hclS, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  have hcT : c ∉ T := fun h => hcK (Subgroup.subset_closure ⟨c, h, rfl⟩)
  have hfull : Subgroup.zpowers (φ c) ⊔ K = ⊤ := by
    by_contra hne
    have hmem : insert c T ∈ Finset.univ.filter good := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, Finset.mem_insert_of_mem hoT, ?_⟩
      · rw [Finset.coe_insert]; exact Set.insert_subset hcS hTS
      · rwa [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, Subgroup.closure_union,
          ← Subgroup.zpowers_eq_closure]
    have := hTmax _ hmem
    rw [Finset.card_insert_of_notMem hcT] at this
    omega
  -- `Q / K` is cyclic, generated by the image of `φ c`
  set q : (Abelianization P × C2) ⧸ K := ((φ c : Abelianization P × C2) : _ ⧸ K) with hqdef
  have hzq : Subgroup.zpowers q = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup.1 (hfull ▸ Subgroup.mem_top x)
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff z).2 hz, mul_one, QuotientGroup.mk_zpow]
    exact Subgroup.zpow_mem_zpowers q n
  have hR : Nat.card ((Abelianization P × C2) ⧸ K) = orderOf q := by
    rw [← Nat.card_zpowers, hzq, Subgroup.card_top]
  have hq1 : q ≠ 1 := fun h => hcK ((QuotientGroup.eq_one_iff _).1 h)
  have hR2 : 2 ≤ orderOf q := by
    have h0 : 0 < orderOf q := orderOf_pos q
    have h1 : orderOf q ≠ 1 := fun h => hq1 (orderOf_eq_one_iff.1 h)
    omega
  have hcpow : ∀ e, 0 < e → e < orderOf q → φ c ^ e ∉ K := by
    intro e he heR hmem
    have hqe : q ^ e = 1 := by
      rw [hqdef, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact hmem
    have := Nat.le_of_dvd he (orderOf_dvd_of_pow_eq_one hqe)
    omega
  have hQK : Nat.card (Abelianization P × C2) = Nat.card K * orderOf q := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K, hR, mul_comm]
  -- `K ≅ K₁ × ℤ₂`
  have hoK : φ o ∈ K := Subgroup.subset_closure ⟨o, hoT, rfl⟩
  have hφo : φ o = (Abelianization.of o.1, zeta) := Prod.ext rfl ho
  have hAodd : Odd (Fintype.card (Abelianization P)) := by
    obtain ⟨m, hm⟩ := hA.exists_card_eq
    rw [← Nat.card_eq_fintype_card, hm]
    exact (hp.odd_of_ne_two hp2).pow
  have hzK : ((1 : Abelianization P), zeta) ∈ K := by
    have h := K.pow_mem hoK (Fintype.card (Abelianization P))
    rwa [hφo, Prod.pow_mk, pow_card_eq_one, zeta_pow_odd hAodd] at h
  let K₁ : Subgroup (Abelianization P) := K.comap (MonoidHom.inl (Abelianization P) C2)
  let _instK : Fintype K₁ := Fintype.ofFinite _
  have hK₁p : IsPGroup p K₁ := hA.to_subgroup K₁
  let ι : K₁ × C2 →* Abelianization P × C2 := K₁.subtype.prodMap (MonoidHom.id C2)
  have hιinj : Function.Injective ι := fun x y h => by
    have h1 : (x.1 : Abelianization P) = y.1 := congrArg Prod.fst h
    have h2 : (ι x).2 = (ι y).2 := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext h1) h2
  have hεK : ∀ ε : C2, ((1 : Abelianization P), ε) ∈ K := fun ε => by
    rcases C2_eq_one_or_zeta ε with rfl | rfl
    · exact K.one_mem
    · exact hzK
  have hιK : ∀ y, ι y ∈ K := fun y => by
    have h1 : ((y.1 : Abelianization P), (1 : C2)) ∈ K := y.1.2
    have h2 : ι y = ((y.1 : Abelianization P), (1 : C2)) * ((1 : Abelianization P), y.2) :=
      Prod.ext (mul_one _).symm (one_mul _).symm
    rw [h2]
    exact K.mul_mem h1 (hεK _)
  have hKι : ∀ x ∈ K, ∃ y, ι y = x := fun x hx => by
    have h1 : (x.1, (1 : C2)) ∈ K := by
      have h2 : (x.1, (1 : C2)) = x * ((1 : Abelianization P), x.2)⁻¹ :=
        Prod.ext (by simp) (by simp)
      rw [h2]
      exact K.mul_mem hx (K.inv_mem (hεK _))
    exact ⟨(⟨x.1, h1⟩, x.2), rfl⟩
  have hrange : ι.range = K := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact hιK y
    · intro hx
      obtain ⟨y, hy⟩ := hKι x hx
      exact ⟨y, hy⟩
  set k := Fintype.card K₁ with hkdef
  have hKcard : Nat.card K = 2 * k := by
    rw [hkdef, ← card_prod_C2, ← Nat.card_eq_fintype_card]
    refine (Nat.card_congr (Equiv.ofBijective (fun y => (⟨ι y, hιK y⟩ : K))
      ⟨fun y y' h => hιinj (congrArg Subtype.val h), fun x => ?_⟩)).symm
    obtain ⟨y, hy⟩ := hKι x x.2
    exact ⟨y, Subtype.ext hy⟩
  -- `K₁` is nontrivial: it contains `(of o.1)²`
  have hoA : Abelianization.of o.1 ≠ 1 := by
    intro h
    have hmem : o.1 ∈ commutator P := by
      rw [← Abelianization.ker_of]
      exact h
    exact ho1 (hres o hoS (hPZ hmem))
  have hsq : Abelianization.of o.1 ^ 2 ≠ 1 := by
    intro h
    rcases (Nat.dvd_prime Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one h) with h1 | h1
    · exact hoA (orderOf_eq_one_iff.1 h1)
    · have h2 := Nat.odd_iff.1 (odd_orderOf_of_isPGroup hp hp2 hA (Abelianization.of o.1))
      omega
  have hsqK : (Abelianization.of o.1 ^ 2, (1 : C2)) ∈ K := by
    have h := K.pow_mem hoK 2
    have hz2 : zeta ^ 2 = 1 := by rw [pow_two, zeta_mul_zeta]
    rwa [hφo, Prod.pow_mk, hz2] at h
  have hk2 : 2 ≤ k := Fintype.one_lt_card_iff.2
    ⟨1, ⟨_, hsqK⟩, fun h => hsq (congrArg Subtype.val h).symm⟩
  -- the Hamiltonian cycle of `K` (commutative case of the proof)
  set S₁ : Set (K₁ × C2) := ι ⁻¹' (φ '' (↑T : Set (P × C2))) with hS₁
  have hS₁conn : (mulCayley S₁).Connected := by
    rw [connected_iff_closure_eq_top]
    apply Subgroup.map_injective hιinj
    rw [MonoidHom.map_closure, Set.image_preimage_eq_of_subset, ← MonoidHom.range_eq_map, hrange]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := hKι _ (Subgroup.subset_closure ⟨x, hx, rfl⟩)
    exact ⟨y, hy⟩
  have hcardu : Fintype.card (K₁ × C2) = 2 * k := card_prod_C2 _
  have h3K : 3 ≤ Fintype.card (K₁ × C2) := by rw [hcardu]; omega
  obtain ⟨u, hu⟩ := exists_isHamWord_of_hasHamiltonianCycle
    (hamiltonian_of_commGroup p hp hp2 K₁ hK₁p h3K S₁ hS₁conn)
  -- lifted labels
  have hlift : ∀ j, ∃ g : P × C2, j < 2 * k → (g ∈ S ∨ g⁻¹ ∈ S) ∧ φ g = ι (u j) := by
    intro j
    by_cases hj : j < 2 * k
    · rcases hu.mem j (by rwa [hcardu]) with h | h
      · obtain ⟨g, hgT, hg⟩ := h
        exact ⟨g, fun _ => ⟨Or.inl (hTS hgT), hg⟩⟩
      · obtain ⟨g, hgT, hg⟩ := h
        refine ⟨g⁻¹, fun _ => ⟨Or.inr (by rw [inv_inv]; exact hTS hgT), ?_⟩⟩
        rw [map_inv, hg, map_inv, inv_inv]
    · exact ⟨1, fun h => absurd h hj⟩
  choose l hl using hlift
  have hk0 : 0 < 2 * k := by omega
  set t : ℕ → P × C2 := fun j => l (j % (2 * k)) with htdef
  have htφ : ∀ j, φ (t j) = ι (u (j % (2 * k))) := fun j => (hl _ (Nat.mod_lt _ hk0)).2
  have hprod : ∀ n, n ≤ 2 * k → φ (walkProd t n) = ι (walkProd u n) := by
    intro n hn
    rw [map_walkProd, map_walkProd]
    exact walkProd_congr fun j hj => by rw [htφ, Nat.mod_eq_of_lt (by omega)]
  have hc1 : c ≠ 1 := fun h => hcK (by rw [h, map_one]; exact K.one_mem)
  have h3 : 3 ≤ Fintype.card (P × C2) := by
    have h1 := Subgroup.card_le_card_group (commutator P)
    rw [hcard, Nat.card_eq_fintype_card] at h1
    have h2 := hp.two_le
    rw [card_prod_C2]
    omega
  refine hasHamiltonianCycle_of_prism φ hφ hker hp hp2 hcardker S hcS K (k := k)
    (r := orderOf q - 2) (by omega) t (fun j => (hl _ (Nat.mod_lt _ hk0)).1)
    (fun j => by simp only [htdef, Nat.add_mod_right]) (fun j => by rw [htφ]; exact hιK _)
    hKcard (by rw [hprod _ le_rfl, ← hcardu, hu.close, map_one]) ?_
    (fun e he he' => hcpow e he (by omega)) ?_ (exists_not_commute_of_residual hres hcS hc1) h3
  · intro j j' hj hj' h
    rw [hprod j hj.le, hprod j' hj'.le] at h
    exact hu.inj j j' (by rwa [hcardu]) (by rwa [hcardu]) (hιinj h)
  · rw [← Nat.card_eq_fintype_card, hQK, hKcard, Nat.sub_add_cancel hR2]

end CayleyPGroupTimesTwo
