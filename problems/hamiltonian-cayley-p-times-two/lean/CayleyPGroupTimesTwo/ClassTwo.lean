import CayleyPGroupTimesTwo.BandLayer
import CayleyPGroupTimesTwo.Centralizing
import BurnsideBasis.Frattini

set_option autoImplicit false

/-!
# The case `P' ≅ C_p × C_p` in class two

`hasHamiltonianCycle_of_class_two`: for an odd prime `p` and a finite `p`-group `P` with
`P' = [P, P] ≤ Z(P)`, `|P'| = p²` and `P'` of exponent `p` (so `P' ≅ C_p × C_p`, class two), every
connected Cayley graph on `P × ℤ₂` has a Hamiltonian cycle, given the strong-induction hypothesis
of `ResidualStatement` (every connected Cayley graph with at least three vertices on `Q × ℤ₂`,
`Q` a smaller `p`-group, is Hamiltonian).

Proof:

* central labels: (`hasHamiltonianCycle_of_central_odd`) and
  (`hasHamiltonianCycle_of_central_even`);
* a minimal generating set `S₀ ⊆ S` (well-founded `<` on the finite lattice of subsets), an odd
  `o ∈ S₀`, a further `c ∈ S₀`, `T = S₀ \ {c}`; Burnside's basis theorem
  (`eq_top_of_map_commutator`: a subgroup containing `(1, ζ)` whose image generates
  `(P / P') × ℤ₂` is everything) gives `φ₂ c ∉ ⟨φ₂ T⟩`;
* the twists `[c, x]`, `x ∈ T`, lie in `P'`; if they lie in one line `N` (order `p`):
  (`hasHamiltonianCycle_of_centralizing`);
* otherwise two labels `b, b' ∈ T` with independent twists (`b ≠ o` after a swap): the cycle of
  `K' = ⟨φ₂ (T \ {b})⟩` (induction hypothesis, `exists_cycle_word`), the prism over it with layer
  label `b` (`exists_mixed_prism`, `R' = [K : K']` odd `≥ 3`), and the band layer
  (`hasHamiltonianCycle_of_band_layer`, `R = [Q : K] ≥ 3`). The indices come from
  `exists_index` (`K ⟨y⟩` for `y` commuting with `K`).

Uniform in `p` and `P`; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section Index

variable {M : Type} [Group M]

/-- The elements `x y ^ z` (`x ∈ K`, `z ∈ ℤ`) for `y` commuting with `K` form a subgroup. -/
def supZpowers (K : Subgroup M) (y : M) (hy : ∀ x ∈ K, y * x = x * y) : Subgroup M where
  carrier := {g | ∃ x ∈ K, ∃ z : ℤ, g = x * y ^ z}
  one_mem' := ⟨1, K.one_mem, 0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, z, rfl⟩ ⟨x', hx', z', rfl⟩
    refine ⟨x * x', K.mul_mem hx hx', z + z', ?_⟩
    have h : y ^ z * x' = x' * y ^ z := (Commute.zpow_left (hy x' hx') z).eq
    calc x * y ^ z * (x' * y ^ z') = x * (y ^ z * x') * y ^ z' := by simp only [mul_assoc]
      _ = x * (x' * y ^ z) * y ^ z' := by rw [h]
      _ = x * x' * y ^ (z + z') := by rw [zpow_add]; simp only [mul_assoc]
  inv_mem' := by
    rintro _ ⟨x, hx, z, rfl⟩
    refine ⟨x⁻¹, K.inv_mem hx, -z, ?_⟩
    have h : y ^ (-z) * x⁻¹ = x⁻¹ * y ^ (-z) :=
      (Commute.zpow_left (Commute.inv_right (hy x hx)) (-z)).eq
    rw [mul_inv_rev, ← zpow_neg, h]

/-- **The index of `K` in `K ⟨y⟩`.** For `y` commuting with `K` there is `R > 0` with
`y ^ e ∉ K` for `0 < e < R`, `y ^ R ∈ K`, `R ∣ n` whenever `y ^ n ∈ K`, and
`|K ⟨y⟩| = |K| R`. -/
theorem exists_index [Finite M] (K H : Subgroup M) (y : M) (hy : ∀ x ∈ K, y * x = x * y)
    (hH : K ⊔ Subgroup.zpowers y = H) :
    ∃ R, 0 < R ∧ (∀ e, 0 < e → e < R → y ^ e ∉ K) ∧ y ^ R ∈ K ∧ (∀ n, y ^ n ∈ K → R ∣ n) ∧
      Nat.card H = Nat.card K * R := by
  classical
  have hex : ∃ e, 0 < e ∧ y ^ e ∈ K :=
    ⟨orderOf y, orderOf_pos y, by rw [pow_orderOf_eq_one]; exact K.one_mem⟩
  set R := Nat.find hex with hRdef
  obtain ⟨hR0, hRK⟩ := Nat.find_spec hex
  have hmin : ∀ e, 0 < e → e < R → y ^ e ∉ K := fun e he heR hK =>
    Nat.find_min hex heR ⟨he, hK⟩
  have hdvd : ∀ n, y ^ n ∈ K → R ∣ n := by
    intro n hn
    by_contra hnd
    have hmod : 0 < n % R := Nat.pos_of_ne_zero fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    apply hmin (n % R) hmod (Nat.mod_lt _ hR0)
    have h1 : y ^ n = (y ^ R) ^ (n / R) * y ^ (n % R) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    have h2 : y ^ (n % R) = ((y ^ R) ^ (n / R))⁻¹ * y ^ n := by rw [h1, inv_mul_cancel_left]
    rw [h2]
    exact K.mul_mem (K.inv_mem (K.pow_mem hRK _)) hn
  refine ⟨R, hR0, hmin, hRK, hdvd, ?_⟩
  have hKH : K ≤ H := hH ▸ le_sup_left
  have hyH : y ∈ H := hH ▸ (le_sup_right : Subgroup.zpowers y ≤ K ⊔ Subgroup.zpowers y)
    (Subgroup.mem_zpowers y)
  let f : K × Fin R → H := fun x =>
    ⟨x.1 * y ^ (x.2 : ℕ), H.mul_mem (hKH x.1.2) (H.pow_mem hyH _)⟩
  have key : ∀ (a a' : K) (m m' : ℕ), m ≤ m' → m' < R →
      (a : M) * y ^ m = a' * y ^ m' → m = m' := by
    intro a a' m m' hle hlt h
    by_contra hne
    apply hmin (m' - m) (by omega) (by omega)
    have h3 : (a' : M) * y ^ (m' - m) * y ^ m = a * y ^ m := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, h]
    rw [← inv_mul_cancel_left (a' : M) (y ^ (m' - m)), mul_right_cancel h3]
    exact K.mul_mem (K.inv_mem a'.2) a.2
  have hfinj : Function.Injective f := by
    rintro ⟨x, e⟩ ⟨x', e'⟩ h
    have h1 : (x : M) * y ^ (e : ℕ) = x' * y ^ (e' : ℕ) := congrArg Subtype.val h
    have hee : (e : ℕ) = e' := by
      rcases le_total (e : ℕ) e' with hle | hle
      · exact key x x' _ _ hle e'.2 h1
      · exact (key x' x _ _ hle e.2 h1.symm).symm
    rw [hee] at h1
    rw [Subtype.ext (mul_right_cancel h1), Fin.ext hee]
  have hfsurj : Function.Surjective f := by
    rintro ⟨g, hg⟩
    have hle : K ⊔ Subgroup.zpowers y ≤ supZpowers K y hy :=
      sup_le (fun x hx => ⟨x, hx, 0, by simp⟩)
        ((Subgroup.zpowers_le).2 ⟨1, K.one_mem, 1, by simp⟩)
    obtain ⟨x, hx, z, rfl⟩ := hle (by rw [hH]; exact hg)
    have hR' : (0 : ℤ) < R := by exact_mod_cast hR0
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = z % R :=
      ⟨(z % R).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hR'.ne')⟩
    have hmR : m < R := by
      have := Int.emod_lt_of_pos z hR'
      omega
    have hz : y ^ z = (y ^ R) ^ (z / R) * y ^ m := by
      rw [← zpow_natCast y R, ← zpow_natCast y m, ← zpow_mul, ← zpow_add, hm,
        Int.mul_ediv_add_emod]
    refine ⟨(⟨x * (y ^ R) ^ (z / R), K.mul_mem hx (K.zpow_mem hRK _)⟩, ⟨m, hmR⟩),
      Subtype.ext ?_⟩
    change x * (y ^ R) ^ (z / R) * y ^ m = x * y ^ z
    rw [hz, mul_assoc]
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hfinj, hfsurj⟩), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Fin R), Fintype.card_fin]

end Index

/-- **Burnside's basis theorem on `P × ℤ₂`.** For a finite `p`-group `P`, a subgroup of `P × ℤ₂`
containing `(1, ζ)` whose image generates `(P / P') × ℤ₂` is everything. -/
theorem eq_top_of_map_commutator {p : ℕ} (hp : p.Prime) {P : Type} [Group P] [Finite P]
    (hP : IsPGroup p P) {H : Subgroup (P × C2)} (hz : ((1 : P), zeta) ∈ H)
    (hmap : H.map (MonoidHom.prodMap (QuotientGroup.mk' (commutator P)) (MonoidHom.id C2)) = ⊤) :
    H = ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  have hH' : H.map (MonoidHom.fst P C2) = ⊤ := by
    apply frattini_nongenerating
    rw [eq_top_iff]
    intro x _
    have hx : ((x : P ⧸ commutator P), (1 : C2)) ∈
        H.map (MonoidHom.prodMap (QuotientGroup.mk' (commutator P)) (MonoidHom.id C2)) := by
      rw [hmap]
      exact Subgroup.mem_top _
    obtain ⟨h, hh, hhx⟩ := Subgroup.mem_map.1 hx
    have h1 : (h.1 : P ⧸ commutator P) = x := congrArg Prod.fst hhx
    have h2 : h.1⁻¹ * x ∈ commutator P := QuotientGroup.eq.1 h1
    have h3 : x = h.1 * (h.1⁻¹ * x) := by group
    rw [h3]
    exact Subgroup.mul_mem_sup (Subgroup.mem_map_of_mem _ hh)
      (BurnsideBasis.commutator_le_frattini hP h2)
  rw [eq_top_iff]
  rintro ⟨x, ε⟩ -
  have hx : x ∈ H.map (MonoidHom.fst P C2) := by
    rw [hH']
    exact Subgroup.mem_top _
  obtain ⟨h, hh, hhx⟩ := Subgroup.mem_map.1 hx
  have hhx' : h.1 = x := hhx
  have hε : ((1 : P), h.2⁻¹ * ε) ∈ H := by
    rcases C2_eq_one_or_zeta (h.2⁻¹ * ε) with h' | h'
    · rw [h']
      exact H.one_mem
    · rw [h']
      exact hz
  have hmul := H.mul_mem hh hε
  have heq : h * ((1 : P), h.2⁻¹ * ε) = (x, ε) :=
    Prod.ext (by simp [hhx']) (by simp)
  rwa [heq] at hmul

/-- **A Hamiltonian cycle word of `⟨φ T⟩` from the cycle of `K₁ × ℤ₂`.** For `φ : G →* A × ℤ₂`
and `K = ⟨φ T⟩ ∋ (1, ζ)`, `K ≅ K₁ × ℤ₂`; a Hamiltonian cycle of `K₁ × ℤ₂` (the subject of the
implication; order two is handled directly) lifts to a `2k`-periodic word `t` of labels in
`T ∪ T⁻¹` whose prefix products are the `2k = |K|` points of `K` and close. -/
theorem exists_cycle_word {G A : Type} [Group G] [Group A] [Finite A] [DecidableEq A]
    (φ : G →* A × C2) (T : Set G)
    (hzK : ((1 : A), zeta) ∈ Subgroup.closure (φ '' T))
    (hcyc : 3 ≤ Nat.card ((Subgroup.closure (φ '' T)).comap (MonoidHom.inl A C2) × C2) →
      AllCayleyHamiltonian ((Subgroup.closure (φ '' T)).comap (MonoidHom.inl A C2) × C2)) :
    ∃ k : ℕ, 1 ≤ k ∧ Nat.card (Subgroup.closure (φ '' T)) = 2 * k ∧ ∃ t : ℕ → G,
      (∀ j, t j ∈ T ∨ (t j)⁻¹ ∈ T) ∧ (∀ j, t (j + 2 * k) = t j) ∧
      (∀ j, φ (t j) ∈ Subgroup.closure (φ '' T)) ∧ φ (walkProd t (2 * k)) = 1 ∧
      (∀ j j', j < 2 * k → j' < 2 * k → φ (walkProd t j) = φ (walkProd t j') → j = j') := by
  let _instA : Fintype A := Fintype.ofFinite _
  set K := Subgroup.closure (φ '' T) with hKdef
  let K₁ : Subgroup A := K.comap (MonoidHom.inl A C2)
  let _instK : Fintype K₁ := Fintype.ofFinite _
  let ι : K₁ × C2 →* A × C2 := K₁.subtype.prodMap (MonoidHom.id C2)
  have hιinj : Function.Injective ι := fun x y h => by
    have h1 : (x.1 : A) = y.1 := congrArg Prod.fst h
    have h2 : (ι x).2 = (ι y).2 := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext h1) h2
  have hεK : ∀ ε : C2, ((1 : A), ε) ∈ K := fun ε => by
    rcases C2_eq_one_or_zeta ε with rfl | rfl
    · exact K.one_mem
    · exact hzK
  have hιK : ∀ y, ι y ∈ K := fun y => by
    have h1 : ((y.1 : A), (1 : C2)) ∈ K := y.1.2
    have h2 : ι y = ((y.1 : A), (1 : C2)) * ((1 : A), y.2) :=
      Prod.ext (mul_one _).symm (one_mul _).symm
    rw [h2]
    exact K.mul_mem h1 (hεK _)
  have hKι : ∀ x ∈ K, ∃ y, ι y = x := fun x hx => by
    have h1 : (x.1, (1 : C2)) ∈ K := by
      have h2 : (x.1, (1 : C2)) = x * ((1 : A), x.2)⁻¹ := Prod.ext (by simp) (by simp)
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
  have hk1 : 1 ≤ k := Fintype.card_pos
  set S₁ : Set (K₁ × C2) := ι ⁻¹' (φ '' T) with hS₁
  have hS₁cl : Subgroup.closure S₁ = ⊤ := by
    apply Subgroup.map_injective hιinj
    rw [MonoidHom.map_closure, Set.image_preimage_eq_of_subset, ← MonoidHom.range_eq_map, hrange]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := hKι _ (Subgroup.subset_closure ⟨x, hx, rfl⟩)
    exact ⟨y, hy⟩
  have hcardu : Fintype.card (K₁ × C2) = 2 * k := card_prod_C2 _
  obtain ⟨u, hu⟩ : ∃ u : ℕ → K₁ × C2, IsHamWord S₁ u := by
    by_cases h3K : 3 ≤ Fintype.card (K₁ × C2)
    · exact exists_isHamWord_of_hasHamiltonianCycle
        (hcyc (by rwa [Nat.card_eq_fintype_card]) S₁ ((connected_iff_closure_eq_top _).2 hS₁cl))
    · exact exists_isHamWord_of_card_two (by omega) hS₁cl
  have hlift : ∀ j, ∃ g : G, j < 2 * k → (g ∈ T ∨ g⁻¹ ∈ T) ∧ φ g = ι (u j) := by
    intro j
    by_cases hj : j < 2 * k
    · rcases hu.mem j (by rwa [hcardu]) with h | h
      · obtain ⟨g, hgT, hg⟩ := h
        exact ⟨g, fun _ => ⟨Or.inl hgT, hg⟩⟩
      · obtain ⟨g, hgT, hg⟩ := h
        refine ⟨g⁻¹, fun _ => ⟨Or.inr (by rw [inv_inv]; exact hgT), ?_⟩⟩
        rw [map_inv, hg, map_inv, inv_inv]
    · exact ⟨1, fun h => absurd h hj⟩
  choose l hl using hlift
  have hk0 : 0 < 2 * k := by omega
  set t : ℕ → G := fun j => l (j % (2 * k)) with htdef
  have htφ : ∀ j, φ (t j) = ι (u (j % (2 * k))) := fun j => (hl _ (Nat.mod_lt _ hk0)).2
  have hprod : ∀ n, n ≤ 2 * k → φ (walkProd t n) = ι (walkProd u n) := by
    intro n hn
    rw [map_walkProd, map_walkProd]
    exact walkProd_congr fun j hj => by rw [htφ, Nat.mod_eq_of_lt (by omega)]
  refine ⟨k, hk1, hKcard, t, fun j => (hl _ (Nat.mod_lt _ hk0)).1,
    fun j => by simp only [htdef, Nat.add_mod_right], fun j => by rw [htφ]; exact hιK _,
    by rw [hprod _ le_rfl, ← hcardu, hu.close, map_one], ?_⟩
  intro j j' hj hj' h
  rw [hprod j hj.le, hprod j' hj'.le] at h
  exact hu.inj j j' (by rwa [hcardu]) (by rwa [hcardu]) (hιinj h)

/-- **The case `P' ≅ C_p × C_p`, class two.** Let `p` be an odd prime and `P` a finite `p`-group
with `P' ≤ Z(P)`, `|P'| = p²` and `x ^ p = 1` on `P'`, such that `Q × ℤ₂` satisfies the conclusion
of `Statement` for every smaller `p`-group `Q` (the strong-induction hypothesis of
`ResidualStatement`). Then every connected Cayley graph on `P × ℤ₂` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_class_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Fintype P] [DecidableEq P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
        AllCayleyHamiltonian (Q × C2))
    (hcen : commutator P ≤ Subgroup.center P) (hcard : Nat.card (commutator P) = p ^ 2)
    (hexp : ∀ x ∈ commutator P, x ^ p = 1) : AllCayleyHamiltonian (P × C2) := by
  classical
  intro S hconn
  have : Fact p.Prime := ⟨hp⟩
  have h3p : 3 ≤ p := by have := hp.two_le; omega
  have hPcard : Nat.card P = Nat.card (P ⧸ commutator P) * p ^ 2 := by
    rw [← hcard, Subgroup.card_eq_card_quotient_mul_card_subgroup]
  have hQpos : 0 < Nat.card (P ⧸ commutator P) := Nat.card_pos
  have h3 : 3 ≤ Fintype.card (P × C2) := by
    rw [card_prod_C2, ← Nat.card_eq_fintype_card, hPcard]
    have : 9 ≤ p ^ 2 := by nlinarith
    nlinarith
  -- central labels:
  by_cases hc : ∃ x ∈ S, x.1 ∈ Subgroup.center P ∧ x ≠ 1
  · obtain ⟨⟨t, ε⟩, hx, ht, hne⟩ := hc
    rcases C2_eq_one_or_zeta ε with rfl | rfl
    · exact hasHamiltonianCycle_of_central_even hP hIH S hconn ht
        (fun h => hne (Prod.ext h rfl)) hx
    · exact hasHamiltonianCycle_of_central_odd hp hp2 hP h3 S hconn ht hx
  push Not at hc
  -- the quotient `Q = (P / P') × ℤ₂` is commutative; the twists lie in the central `P' × 1`
  set φ₂ : P × C2 →* (P ⧸ commutator P) × C2 :=
    MonoidHom.prodMap (QuotientGroup.mk' (commutator P)) (MonoidHom.id C2) with hφ₂def
  have hφ₂ : Function.Surjective φ₂ := fun q => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective q.1
    exact ⟨(y, q.2), Prod.ext hy rfl⟩
  have hmem₂ : ∀ x : P × C2, φ₂ x = 1 ↔ x.1 ∈ commutator P ∧ x.2 = 1 := by
    intro x
    rw [Prod.ext_iff]
    exact and_congr (QuotientGroup.eq_one_iff _) Iff.rfl
  have htw : ∀ a x : P × C2, φ₂ (a⁻¹ * x⁻¹ * a * x) = 1 := by
    intro a x
    rw [hmem₂]
    refine ⟨?_, ?_⟩
    · change a.1⁻¹ * x.1⁻¹ * a.1 * x.1 ∈ commutator P
      have h := Subgroup.commutator_mem_commutator (Subgroup.mem_top a.1⁻¹)
        (Subgroup.mem_top x.1⁻¹)
      rw [← commutator_def, commutatorElement_def, inv_inv, inv_inv] at h
      exact h
    · simp only [Prod.snd_mul, Prod.snd_inv]
      rw [mul_comm a.2⁻¹ x.2⁻¹, mul_assoc, mul_assoc, inv_mul_cancel_left, inv_mul_cancel]
  have hQcomm : ∀ a b : (P ⧸ commutator P) × C2, a * b = b * a := by
    intro a b
    obtain ⟨x, rfl⟩ := hφ₂ a
    obtain ⟨y, rfl⟩ := hφ₂ b
    apply mul_comm_of_commutator_eq_one
    have h := htw x y
    simpa only [map_mul, map_inv] using h
  have hcenG : ∀ x, φ₂ x = 1 → ∀ g : P × C2, g * x = x * g := by
    intro x hx g
    rw [hmem₂] at hx
    exact Prod.ext (Subgroup.mem_center_iff.1 (hcen hx.1) g.1) (mul_comm _ _)
  have hexpG : ∀ x, φ₂ x = 1 → x ^ p = 1 := by
    intro x hx
    rw [hmem₂] at hx
    exact Prod.ext (by rw [Prod.pow_fst]; exact hexp _ hx.1)
      (by rw [Prod.pow_snd, hx.2, one_pow]; rfl)
  -- a minimal generating set `S₀ ⊆ S`
  have hgen : Subgroup.closure S = ⊤ := (connected_iff_closure_eq_top S).1 hconn
  obtain ⟨S₀, ⟨hS₀S, hS₀gen⟩, hmin⟩ := (wellFounded_lt (α := Set (P × C2))).has_min
    {A | A ⊆ S ∧ Subgroup.closure A = ⊤} ⟨S, subset_rfl, hgen⟩
  have hmin' : ∀ A, A ⊆ S₀ → Subgroup.closure A = ⊤ → A = S₀ := by
    intro A hA hAgen
    by_contra hne
    exact hmin A ⟨hA.trans hS₀S, hAgen⟩ (lt_of_le_of_ne hA hne)
  obtain ⟨o, hoS₀, ho⟩ :=
    exists_odd_of_connected S₀ ((connected_iff_closure_eq_top S₀).2 hS₀gen)
  -- a second element `c ∈ S₀` (else `P × ℤ₂` is cyclic and `P' = 1`)
  obtain ⟨c, hcS₀, hco⟩ : ∃ c ∈ S₀, c ≠ o := by
    by_contra h
    push Not at h
    have hle : Subgroup.closure S₀ ≤ Subgroup.zpowers o := by
      rw [Subgroup.closure_le]
      intro x hx
      rw [h x hx]
      exact Subgroup.mem_zpowers o
    have hall : ∀ g : P × C2, g ∈ Subgroup.zpowers o := fun g =>
      hle (by rw [hS₀gen]; exact Subgroup.mem_top g)
    have hbot : commutator P = ⊥ := by
      rw [commutator_def, eq_bot_iff, Subgroup.commutator_le]
      intro a _ b _
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hall (a, 1))
      obtain ⟨m', hm'⟩ := Subgroup.mem_zpowers_iff.1 (hall (b, 1))
      have hab : (a, (1 : C2)) * (b, 1) = (b, 1) * (a, 1) := by
        rw [← hm, ← hm']
        exact (Commute.zpow_zpow_self o m m').eq
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact congrArg Prod.fst hab
    rw [hbot, Subgroup.card_bot] at hcard
    have : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.one_lt
    omega
  set T := S₀ \ {c} with hTdef
  have hTS₀ : T ⊆ S₀ := Set.sdiff_subset
  have hTS : T ⊆ S := hTS₀.trans hS₀S
  have hoT : o ∈ T := ⟨hoS₀, fun h => hco (Set.mem_singleton_iff.1 h).symm⟩
  have hcS : c ∈ S := hS₀S hcS₀
  have hinsert : insert c T = S₀ := Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hcS₀)
  -- `(1, ζ)` and Burnside's basis theorem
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
  have hgenQ : ∀ A : Set (P × C2), o ∈ A → Subgroup.closure (φ₂ '' A) = ⊤ →
      Subgroup.closure A = ⊤ := by
    intro A hoA hA
    apply eq_top_of_map_commutator hp hP (hzeta A hoA)
    rw [MonoidHom.map_closure]
    exact hA
  have hQgen : Subgroup.closure (φ₂ '' S₀) = ⊤ := by
    rw [← MonoidHom.map_closure, hS₀gen, Subgroup.map_top_of_surjective _ hφ₂]
  have hcK : φ₂ c ∉ Subgroup.closure (φ₂ '' T) := by
    intro hc'
    have hT : Subgroup.closure T = ⊤ := by
      apply hgenQ T hoT
      rw [eq_top_iff, ← hQgen, Subgroup.closure_le, ← hinsert, Set.image_insert_eq,
        Set.insert_subset_iff]
      exact ⟨hc', Subgroup.subset_closure⟩
    have hcT : c ∈ T := (hmin' T hTS₀ hT) ▸ hcS₀
    exact hcT.2 rfl
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact hcK (by rw [map_one]; exact Subgroup.one_mem _)
  have hnc : c.1 ∉ Subgroup.center P := fun h => hc1 (hc c hcS h)
  -- the twists `[c, x]`, `x ∈ T`: one line or two
  by_cases hNB : ∃ b ∈ T, ∃ b' ∈ T, c⁻¹ * b⁻¹ * c * b ≠ 1 ∧
      c⁻¹ * b'⁻¹ * c * b' ∉ Subgroup.zpowers (c⁻¹ * b⁻¹ * c * b)
  swap
  · push Not at hNB
    obtain ⟨N, hNc, hNP', hNp, hNT⟩ : ∃ N : Subgroup P, N ≤ Subgroup.center P ∧
        N ≤ commutator P ∧ Nat.card N = p ∧ ∀ x ∈ T, c.1⁻¹ * x.1⁻¹ * c.1 * x.1 ∈ N := by
      by_cases hb : ∃ b ∈ T, c⁻¹ * b⁻¹ * c * b ≠ 1
      · obtain ⟨b, hbT, hb1⟩ := hb
        have hd := (hmem₂ _).1 (htw c b)
        have hd1 : (c⁻¹ * b⁻¹ * c * b).1 ≠ 1 := fun h => hb1 (Prod.ext h hd.2)
        refine ⟨Subgroup.zpowers (c⁻¹ * b⁻¹ * c * b).1, ((Subgroup.zpowers_le).2 hd.1).trans hcen,
          (Subgroup.zpowers_le).2 hd.1, by
            rw [Nat.card_zpowers, orderOf_eq_prime (hexp _ hd.1) hd1], ?_⟩
        intro x hx
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hNB b hbT x hx hb1)
        exact Subgroup.mem_zpowers_iff.2 ⟨m, congrArg Prod.fst hm⟩
      · push Not at hb
        obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := commutator P) p
          (by rw [hcard]; exact dvd_pow_self p two_ne_zero)
        refine ⟨Subgroup.zpowers (g : P), ((Subgroup.zpowers_le).2 g.2).trans hcen,
          (Subgroup.zpowers_le).2 g.2, by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hg], ?_⟩
        intro x hx
        have h1 : (c⁻¹ * x⁻¹ * c * x).1 = 1 := congrArg Prod.fst (hb x hx)
        change (c⁻¹ * x⁻¹ * c * x).1 ∈ Subgroup.zpowers (g : P)
        rw [h1]
        exact Subgroup.one_mem _
    have : N.Normal := normal_of_le_center hNc
    refine hasHamiltonianCycle_of_centralizing hp hp2 hP hIH N hNc hNp S T hTS hoT ho hcS hnc
      hNT ?_ ?_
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
  -- : two labels with independent twists, `b ≠ o`
  obtain ⟨b, b', hbT, hb'T, hbo, hb1, hb'⟩ : ∃ b b', b ∈ T ∧ b' ∈ T ∧ b ≠ o ∧
      c⁻¹ * b⁻¹ * c * b ≠ 1 ∧ c⁻¹ * b'⁻¹ * c * b' ∉ Subgroup.zpowers (c⁻¹ * b⁻¹ * c * b) := by
    obtain ⟨b, hbT, b', hb'T, hb1, hb'⟩ := hNB
    by_cases hbo : b = o
    · refine ⟨b', b, hb'T, hbT, ?_, ?_, ?_⟩
      · intro h
        apply hb'
        rw [h, ← hbo]
        exact Subgroup.mem_zpowers _
      · intro h
        apply hb'
        rw [h]
        exact Subgroup.one_mem _
      · intro h
        exact hb' (mem_zpowers_symm hp (hexpG _ (htw c b)) (hexpG _ (htw c b')) hb1 h)
    · exact ⟨b, b', hbT, hb'T, hbo, hb1, hb'⟩
  set T' := T \ {b} with hT'def
  have hT'T : T' ⊆ T := Set.sdiff_subset
  have hoT' : o ∈ T' := ⟨hoT, fun h => hbo (Set.mem_singleton_iff.1 h).symm⟩
  have hb'T' : b' ∈ T' := ⟨hb'T, fun h => hb' (by
    rw [Set.mem_singleton_iff.1 h]
    exact Subgroup.mem_zpowers _)⟩
  set K' := Subgroup.closure (φ₂ '' T') with hK'def
  set K := Subgroup.closure (φ₂ '' T) with hKdef
  have hφz : φ₂ ((1 : P), zeta) = ((1 : P ⧸ commutator P), zeta) :=
    Prod.ext (map_one (QuotientGroup.mk' (commutator P))) rfl
  have hzK' : ((1 : P ⧸ commutator P), zeta) ∈ K' := by
    have h := Subgroup.mem_map_of_mem φ₂ (hzeta T' hoT')
    rwa [MonoidHom.map_closure, hφz] at h
  have hK'K : K' ⊔ Subgroup.zpowers (φ₂ b) = K := by
    rw [Subgroup.zpowers_eq_closure, ← Subgroup.closure_union,
      ← Set.image_singleton (f := φ₂) (a := b), ← Set.image_union, Set.sdiff_union_self,
      Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.2 hbT)]
  have hKtop : K ⊔ Subgroup.zpowers (φ₂ c) = ⊤ := by
    rw [Subgroup.zpowers_eq_closure, ← Subgroup.closure_union,
      ← Set.image_singleton (f := φ₂) (a := c), ← Set.image_union, Set.union_singleton,
      hinsert, hQgen]
  have hK'leK : K' ≤ K := hK'K ▸ le_sup_left
  have hzK : ((1 : P ⧸ commutator P), zeta) ∈ K := hK'leK hzK'
  have hbK : φ₂ b ∈ K := Subgroup.subset_closure ⟨b, hbT, rfl⟩
  -- the cycle of `K'` (induction hypothesis)
  obtain ⟨k', hk', hK'card, t, ht, htper, htK, htclose, htinj⟩ :=
    exists_cycle_word φ₂ T' hzK' (fun h3K => by
      set K₁ := K'.comap (MonoidHom.inl (P ⧸ commutator P) C2)
      let _instK : Fintype K₁ := Fintype.ofFinite _
      have hK₁p : IsPGroup p K₁ := (hP.to_quotient (commutator P)).to_subgroup K₁
      have hlt : Fintype.card K₁ < Fintype.card P := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hPcard]
        have h1 := Subgroup.card_le_card_group K₁
        have : 9 ≤ p ^ 2 := by nlinarith
        nlinarith
      exact hIH K₁ hK₁p hlt (by rwa [← Nat.card_eq_fintype_card]))
  -- the indices `R' = [K : K']` and `R = [Q : K]`
  obtain ⟨R', hR'0, hR'K, hR'pow, hR'dvd, hKcard⟩ :=
    exists_index K' K (φ₂ b) (fun _ _ => hQcomm _ _) hK'K
  obtain ⟨R, hR0, hRK, hRpow, hRdvd, hQcard⟩ :=
    exists_index K ⊤ (φ₂ c) (fun _ _ => hQcomm _ _) hKtop
  have hpowH : ∀ H : Subgroup ((P ⧸ commutator P) × C2),
      ((1 : P ⧸ commutator P), zeta) ∈ H → ∀ g : P × C2, φ₂ g ^ Nat.card P ∈ H := by
    intro H hzH g
    rw [← map_pow]
    have hg : g ^ Nat.card P = ((1 : P), g.2 ^ Nat.card P) :=
      Prod.ext (by rw [Prod.pow_fst]; exact pow_card_eq_one') (by rw [Prod.pow_snd])
    rw [hg]
    rcases C2_eq_one_or_zeta (g.2 ^ Nat.card P) with h | h
    · rw [h, show ((1 : P), (1 : C2)) = 1 from rfl, map_one]
      exact H.one_mem
    · rw [h, hφz]
      exact hzH
  have hindex : ∀ n : ℕ, n ∣ Nat.card P → n ≠ 1 → 3 ≤ n ∧ n % 2 = 1 := by
    intro n hdvd hn1
    obtain ⟨m, hm⟩ := hP.exists_card_eq
    rw [hm] at hdvd
    obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hdvd
    have hi : i ≠ 0 := by
      rintro rfl
      exact hn1 (pow_zero p)
    exact ⟨le_trans h3p (le_self_pow hp.one_lt.le hi),
      Nat.odd_iff.1 ((hp.odd_of_ne_two hp2).pow)⟩
  -- `φ₂ b ∉ K'` (minimality of `S₀`), so `R' ≥ 3` is odd
  have hbK' : φ₂ b ∉ K' := by
    intro hb'
    have hS₀b : Subgroup.closure (S₀ \ {b}) = ⊤ := by
      apply hgenQ (S₀ \ {b}) ⟨hoS₀, fun h => hbo (Set.mem_singleton_iff.1 h).symm⟩
      rw [eq_top_iff, ← hQgen, Subgroup.closure_le]
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxb : x = b
      · rw [hxb]
        refine Subgroup.closure_mono (Set.image_mono ?_) hb'
        exact Set.sdiff_subset_sdiff_left hTS₀
      · exact Subgroup.subset_closure ⟨x, ⟨hx, hxb⟩, rfl⟩
    have hE := hmin' _ Set.sdiff_subset hS₀b
    have hbS₀ : b ∈ S₀ \ {b} := by
      rw [hE]
      exact hTS₀ hbT
    exact hbS₀.2 rfl
  obtain ⟨hR'3, hR'odd⟩ := hindex R' (hR'dvd _ (hpowH K' hzK' b))
    (fun h => hbK' (by rw [h, pow_one] at hR'pow; exact hR'pow))
  obtain ⟨hR3, -⟩ := hindex R (hRdvd _ (hpowH K hzK c))
    (fun h => hcK (by rw [h, pow_one] at hRpow; exact hRpow))
  -- the prism over the cycle of `K'` (Missing 2a)
  set r := R' - 2 with hrdef
  have hR'r : R' = r + 2 := by omega
  have hrodd : r % 2 = 1 := by omega
  have hb'K' : φ₂ b' ∈ K' := Subgroup.subset_closure ⟨b', hb'T', rfl⟩
  obtain ⟨q, -, hpar1, hpar2, hlt1, hlt2, hlab1, hlab0, hlab2, htq1, hnot0, hnot2⟩ :=
    exists_mixed_prism φ₂ hcenG hp hexpG (c := c) (b := b) (b' := b') K' hk' hK'card t htK
      (fun _ => hQcomm _ _) (hQcomm _ _) htinj hrodd hb1 hb'K' hb'
  have hper : 2 * (k' * R') = 2 * k' * (r + 2) := by rw [hR'r]; ring
  -- the band layer (Missing 1)
  refine hasHamiltonianCycle_of_band_layer hp hp2 (commutator P) hcen hcard hexp S hcS K
    (k := k' * R') (R := R) (by nlinarith) (prismWord t b r k') ?_ ?_ ?_ (fun _ => hQcomm _ _)
    ?_ ?_ hRK ?_ hR3 (j₁ := (r + 1) * (q + 1)) (j₀ := 0) (j₂ := (r + 1) * (2 * k'))
    (by rw [hper]; exact hlt1) (by rw [hper]; positivity) (by rw [hper]; exact hlt2)
    (by rw [hpar1]) (by rw [hpar1, hpar2]) (by positivity) ?_ ?_ ?_
  · exact prismWord_mem S (fun j => (ht j).imp (fun h => hTS (hT'T h)) (fun h => hTS (hT'T h)))
      (hTS hbT) r k'
  · intro j
    rw [hper]
    exact prismWord_periodic t b r k' j
  · intro j
    rcases prismWord_mem {x | φ₂ x ∈ K} (fun i => Or.inl (hK'leK (htK i))) hbK r k' j with h | h
    · exact h
    · have h' : φ₂ (prismWord t b r k' j)⁻¹ ∈ K := h
      rw [map_inv] at h'
      have h'' := K.inv_mem h'
      rwa [inv_inv] at h''
  · rw [hper]
    exact prism_closes φ₂ t b hk' (fun _ => hQcomm _ _)
  · intro n n' hn hn' h
    rw [hper] at hn hn'
    exact prism_inj φ₂ t b hk' (fun _ => hQcomm _ _) K' htK htinj (fun e he heR => hR'K e he
      (by omega)) n n' hn hn' h
  · rw [← Subgroup.card_top, hQcard, hKcard, hK'card]
    ring
  · rw [twist, hlab1]
    exact htq1
  · rw [twist, twist, hlab0, hlab1]
    exact hnot0
  · rw [twist, twist, hlab2, hlab1]
    exact hnot2

end CayleyPGroupTimesTwo
