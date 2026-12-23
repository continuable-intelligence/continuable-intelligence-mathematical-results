import CayleyPGroupTimesTwo.VoltageCochain

set_option autoImplicit false

/-!
# The stratum `StratumCp2`: the equivariant section and the fibre law

* **`ec2_exists_equivariantSection`** (F1): for `φ : G →* Q` surjective and `k : G` with
  `orderOf k ∣ orderOf (φ k)` (in the form `φ k ^ n = 1 → k ^ n = 1`) there is a section `s` of
  `φ` with `s (φ k * q) = k * s q`.
* **`ec2_cVolt_translate`**, **`ec2_voltCochain_translate`** (F2): with such a section the edge
  voltage and the voltage cochain `y_c` are invariant under `q ↦ φ k * q`.
* **`ec2_factorVolt_of_invariant`** (F3): if moreover `φ k` is central and `ker φ` has exponent
  `p = orderOf (φ k)`, every labelling invariant under `q ↦ φ k * q` (a one-cycle or a 2-factor)
  has voltage `1`.
* **`ec2_stratum_data`**, **`ec2_exists_outside`**, **`ec2_flat_of_invariant_stratum`**: on the
  stratum, for `k ∈ K \ N` and `c = quotMap N (k, 1)`, the hypotheses of (F1)-(F3) hold at the level
  `N × 1`; so the voltage cochain descends to `Q / ⟨c⟩` and every `c`-invariant labelling of
  `(P ⧸ N) × C2` is flat (the Factor Group step through `K / N` is void at `N`).
* **`ec2_stratumCp2_witness`**: the stratum is not empty (`p = 3`, `P = C_3 × C_3`).

Uniform in the groups, sections, labellings and steps; no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

open scoped commutatorElement

open scoped IsMulCommutative

/-- **The stratum**: `N ≤ Z(P)` of order `p` inside `K` of order `p²` and exponent `p` with
`⁅K, P⁆ ≤ N`. -/
def ec2_StratumCp2 (p : ℕ) (P : Type) [Group P] : Prop :=
  ∃ N K : Subgroup P, N ≤ Subgroup.center P ∧ Nat.card N = p ∧ N ≤ K ∧ Nat.card K = p ^ 2 ∧
    (∀ k ∈ K, ∀ g : P, ⁅k, g⁆ ∈ N) ∧ ∀ k ∈ K, k ^ p = 1

section Fibre

variable {G Q : Type} [Group G] [Group Q]

/-- The orbits of left multiplication by the powers of `c`. -/
def ec2_orbSetoid (c : Q) : Setoid Q where
  r a b := ∃ n : ℤ, c ^ n * a = b
  iseqv := by
    refine ⟨fun a => ⟨0, by simp⟩, ?_, ?_⟩
    · rintro a b ⟨n, rfl⟩
      exact ⟨-n, by rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]⟩
    · rintro a b d ⟨n, rfl⟩ ⟨m, rfl⟩
      exact ⟨m + n, by rw [← mul_assoc, ← zpow_add]⟩

/-- **(F1) The equivariant section.** -/
theorem ec2_exists_equivariantSection (φ : G →* Q) (hφ : Function.Surjective φ) (k : G)
    (hk : ∀ n : ℤ, φ k ^ n = 1 → k ^ n = 1) :
    ∃ s : Q → G, (∀ q, φ (s q) = q) ∧ ∀ q, s (φ k * q) = k * s q := by
  classical
  let r := ec2_orbSetoid (φ k)
  let σ : Q → Q := fun q => (Quotient.mk r q).out
  have hσ : ∀ q, ∃ n : ℤ, φ k ^ n * σ q = q := fun q => Quotient.mk_out (s := r) q
  have hσk : ∀ q, σ (φ k * q) = σ q := fun q => by
    have h : Quotient.mk r (φ k * q) = Quotient.mk r q :=
      Quotient.sound ⟨-1, by rw [← mul_assoc, ← zpow_add_one, neg_add_cancel, zpow_zero, one_mul]⟩
    simp only [σ, h]
  let e : Q → ℤ := fun q => Classical.choose (hσ q)
  have he : ∀ q, φ k ^ e q * σ q = q := fun q => Classical.choose_spec (hσ q)
  let s0 : Q → G := Function.surjInv hφ
  have hs0 : ∀ q, φ (s0 q) = q := Function.surjInv_eq hφ
  refine ⟨fun q => k ^ e q * s0 (σ q), fun q => ?_, fun q => ?_⟩
  · rw [map_mul, map_zpow, hs0, he]
  · have h1 : φ k ^ e (φ k * q) = φ k ^ (e q + 1) := by
      have h2 := he (φ k * q)
      rw [hσk] at h2
      have h2' : φ k ^ (e q + 1) * σ q = φ k * q := by
        rw [add_comm, zpow_one_add, mul_assoc, he]
      exact mul_right_cancel (h2.trans h2'.symm)
    have h3 : k ^ e (φ k * q) = k ^ (e q + 1) := by
      have h4 : φ k ^ (e (φ k * q) - (e q + 1)) = 1 := by
        rw [zpow_sub, h1, mul_inv_cancel]
      have h5 := hk _ h4
      rw [zpow_sub, mul_inv_eq_one] at h5
      exact h5
    simp only
    rw [h3, hσk, add_comm, zpow_one_add, mul_assoc]

/-- **(F2) The edge voltage is invariant under translation by `φ k`.** -/
theorem ec2_cVolt_translate (φ : G →* Q) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (hker : φ.ker ≤ Subgroup.center G) (k : G) (hsk : ∀ q, s (φ k * q) = k * s q) (q : Q)
    (x : G) : cVolt φ s hs hker (φ k * q) x = cVolt φ s hs hker q x := by
  apply Subtype.ext
  rw [cVolt_coe, cVolt_coe, hsk, mul_assoc (φ k), hsk]
  have hc := (cVolt φ s hs hker q x).2
  rw [cVolt_coe] at hc
  calc k * s q * x * (k * s (q * φ x))⁻¹ = k * (s q * x * (s (q * φ x))⁻¹) * k⁻¹ := by group
    _ = s q * x * (s (q * φ x))⁻¹ := conj_central hc

/-- **(F2) for the voltage cochain `y_c`**: it descends to the orbits of `φ k`. -/
theorem ec2_voltCochain_translate [Fintype Q] {n : ℕ} (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G)
    (θ : Subgroup.center G →* Multiplicative (ZMod n)) (k : G)
    (hsk : ∀ q, s (φ k * q) = k * s q) (q : Q) (x : G) :
    voltCochain φ s hs hker θ (φ k * q) x = voltCochain φ s hs hker θ q x := by
  simp only [voltCochain, ec2_cVolt_translate φ s hs hker k hsk q x]

/-- A function invariant under `q ↦ c * q` is invariant under every power of `c`. -/
theorem ec2_invariant_zpow {α : Type} (c : Q) (f : Q → α) (hf : ∀ q, f (c * q) = f q) :
    ∀ (n : ℤ) (q : Q), f (c ^ n * q) = f q := by
  intro n
  induction n using Int.induction_on with
  | zero => intro q; rw [zpow_zero, one_mul]
  | succ i ih => intro q; rw [zpow_add_one, mul_assoc, ih, hf]
  | pred i ih =>
      intro q
      have h := hf (c ^ (-(i : ℤ) - 1) * q)
      rw [← mul_assoc, ← zpow_one_add, show 1 + (-(i : ℤ) - 1) = -(i : ℤ) by ring, ih] at h
      exact h.symm

/-- **(F3) An invariant labelling is flat.** If `φ k` is central, `ker φ` has exponent
`orderOf (φ k)` and `s` is equivariant, every labelling invariant under `q ↦ φ k * q` has
voltage `1`. -/
theorem ec2_factorVolt_of_invariant [Fintype Q] (φ : G →* Q) (s : Q → G)
    (hs : ∀ q, φ (s q) = q) (hker : φ.ker ≤ Subgroup.center G) (k : G)
    (hsk : ∀ q, s (φ k * q) = k * s q) (hcent : ∀ q, φ k * q = q * φ k)
    (hexp : ∀ g : G, φ g = 1 → g ^ orderOf (φ k) = 1) (lab : Q → G)
    (hlab : ∀ q, lab (φ k * q) = lab q) : factorVolt φ s hs hker lab = 1 := by
  classical
  let H : Subgroup Q := Subgroup.zpowers (φ k)
  let f : Q → Subgroup.center G := fun q => cVolt φ s hs hker q (lab q)
  have hf : ∀ q, f (φ k * q) = f q := fun q => by
    simp only [f, hlab q]
    exact ec2_cVolt_translate φ s hs hker k hsk q (lab q)
  have hfz := ec2_invariant_zpow (φ k) f hf
  have hfH : ∀ q (h : H), f (q * h) = f q := by
    rintro q ⟨h, hh⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh
    have hcomm : q * φ k ^ n = φ k ^ n * q :=
      ((show Commute (φ k) q from hcent q).zpow_left n).eq.symm
    simp only
    rw [hcomm, hfz]
  have hpow : ∀ q, f q ^ orderOf (φ k) = 1 := fun q => by
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    apply hexp
    simp only [f, cVolt_coe, map_mul, map_inv, hs, mul_inv_cancel]
  let e : Q ≃ (Q ⧸ H) × H := Subgroup.groupEquivQuotientProdSubgroup
  have he1 : ∀ q, (e q).1 = (q : Q ⧸ H) := fun q => rfl
  have hfe : ∀ q, f q = f (Quotient.out (e q).1) := fun q => by
    rw [he1]
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H q
    rw [hh, hfH]
  change ∏ q, f q = 1
  rw [Fintype.prod_congr _ _ hfe,
    Fintype.prod_equiv e (fun q => f (Quotient.out (e q).1)) (fun x => f (Quotient.out x.1))
      (fun _ => rfl), Fintype.prod_prod_type]
  refine Finset.prod_eq_one (fun L _ => ?_)
  change ∏ _y : H, f (Quotient.out L) = 1
  rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_zpowers, hpow]

end Fibre

section Stratum

variable {P : Type} [Group P]

/-- **What the stratum gives at the level `N × 1`**: for `k ∈ K \ N`, the image
`c = quotMap N (k, 1)` is central, `orderOf (k, 1)` divides `orderOf c = p`, and `ker (quotMap N)`
has exponent `p`. -/
theorem ec2_stratum_data {p : ℕ} (hp : p.Prime) [Finite P] (N K : Subgroup P) [N.Normal]
    (hNp : Nat.card N = p) (hcomm : ∀ k ∈ K, ∀ g : P, ⁅k, g⁆ ∈ N) (hexpK : ∀ k ∈ K, k ^ p = 1)
    (k : P) (hk : k ∈ K) (hkN : k ∉ N) :
    orderOf (quotMap N ((k, 1) : P × C2)) = p ∧
      (∀ n : ℤ, quotMap N ((k, 1) : P × C2) ^ n = 1 → ((k, 1) : P × C2) ^ n = 1) ∧
      (∀ q, quotMap N ((k, 1) : P × C2) * q = q * quotMap N ((k, 1) : P × C2)) ∧
      ∀ g : P × C2, quotMap N g = 1 → g ^ p = 1 := by
  have hkp : ((k, 1) : P × C2) ^ p = 1 := by
    rw [Prod.pow_mk, hexpK k hk, one_pow]; rfl
  have hc1 : quotMap N ((k, 1) : P × C2) ≠ 1 := fun h =>
    hkN ((mem_ker_quotMap N _).1 (MonoidHom.mem_ker.2 h)).1
  have hord : orderOf (quotMap N ((k, 1) : P × C2)) = p := by
    have := Fact.mk hp
    exact orderOf_eq_prime (by rw [← map_pow, hkp, map_one]) hc1
  refine ⟨hord, fun n hn => ?_, fun q => ?_, fun g hg => ?_⟩
  · rw [← orderOf_dvd_iff_zpow_eq_one, hord] at hn
    exact orderOf_dvd_iff_zpow_eq_one.1
      (Int.natCast_dvd_natCast.2 (orderOf_dvd_of_pow_eq_one hkp) |>.trans hn)
  · obtain ⟨a, b⟩ := q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    refine Prod.ext ?_ (mul_comm _ _)
    change ((k : P) : P ⧸ N) * (g : P ⧸ N) = (g : P ⧸ N) * (k : P ⧸ N)
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have h := hcomm k hk g⁻¹
    have h2 : (k * g)⁻¹ * (g * k) = k⁻¹ * ⁅k, g⁻¹⁆ * k⁻¹⁻¹ := by
      rw [commutatorElement_def]; group
    rw [h2]
    exact (inferInstance : N.Normal).conj_mem _ h k⁻¹
  · obtain ⟨h1, h2⟩ := (mem_ker_quotMap N g).1 (MonoidHom.mem_ker.2 hg)
    have h3 : (⟨g.1, h1⟩ : N) ^ Nat.card N = 1 := pow_card_eq_one'
    rw [hNp] at h3
    refine Prod.ext ?_ ?_
    · simpa using congrArg Subtype.val h3
    · rw [Prod.pow_snd, h2, one_pow]; rfl

/-- On the stratum some `k ∈ K` lies outside `N`. -/
theorem ec2_exists_outside {p : ℕ} (hp : p.Prime) [Finite P] (N K : Subgroup P)
    (hNp : Nat.card N = p) (hKp : Nat.card K = p ^ 2) : ∃ k ∈ K, k ∉ N := by
  by_contra h
  push Not at h
  have hle : K ≤ N := fun k hk => h k hk
  have h1 := Subgroup.card_le_of_le hle
  rw [hNp, hKp] at h1
  have := hp.two_le
  nlinarith

/-- **(F1)-(F3) on the stratum.** For `k ∈ K \ N` there is a section of `quotMap N` equivariant
under `c = quotMap N (k, 1)`; for it the voltage cochain is `c`-invariant and every `c`-invariant
labelling of `(P ⧸ N) × C2` has voltage `1`. -/
theorem ec2_flat_of_invariant_stratum {p : ℕ} (hp : p.Prime) [Finite P] (N K : Subgroup P)
    [N.Normal] [Fintype (P ⧸ N)] (hNc : N ≤ Subgroup.center P) (hNp : Nat.card N = p)
    (hcomm : ∀ k ∈ K, ∀ g : P, ⁅k, g⁆ ∈ N) (hexpK : ∀ k ∈ K, k ^ p = 1) (k : P) (hk : k ∈ K)
    (hkN : k ∉ N) :
    ∃ (s : (P ⧸ N) × C2 → P × C2) (hs : ∀ q, quotMap N (s q) = q),
      (∀ q, s (quotMap N ((k, 1) : P × C2) * q) = ((k, 1) : P × C2) * s q) ∧
      (∀ q x, cVolt (quotMap N) s hs (ker_quotMap_le_center N hNc)
          (quotMap N ((k, 1) : P × C2) * q) x =
        cVolt (quotMap N) s hs (ker_quotMap_le_center N hNc) q x) ∧
      ∀ lab : (P ⧸ N) × C2 → P × C2,
        (∀ q, lab (quotMap N ((k, 1) : P × C2) * q) = lab q) →
          factorVolt (quotMap N) s hs (ker_quotMap_le_center N hNc) lab = 1 := by
  obtain ⟨hord, hdiv, hcent, hexp⟩ := ec2_stratum_data hp N K hNp hcomm hexpK k hk hkN
  obtain ⟨s, hs, hsk⟩ :=
    ec2_exists_equivariantSection (quotMap N) (quotMap_surjective N) ((k, 1) : P × C2) hdiv
  refine ⟨s, hs, hsk, fun q x => ec2_cVolt_translate _ s hs _ _ hsk q x, fun lab hlab => ?_⟩
  exact ec2_factorVolt_of_invariant _ s hs _ _ hsk hcent (by rw [hord]; exact hexp) lab hlab

end Stratum

section Witness

/-- **The stratum is not empty**: `p = 3`, `P = C_3 × C_3`, `N = ⟨(a, 1)⟩`, `K = P`. -/
theorem ec2_stratumCp2_witness :
    ec2_StratumCp2 3 (Multiplicative (ZMod 3) × Multiplicative (ZMod 3)) := by
  have h3 : Fintype.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have hexp : ∀ a : Multiplicative (ZMod 3), a ^ 3 = 1 := fun a => by
    have h := pow_card_eq_one (x := a)
    rwa [h3] at h
  have : Fact (1 < 3) := ⟨by norm_num⟩
  let x : Multiplicative (ZMod 3) × Multiplicative (ZMod 3) := (Multiplicative.ofAdd 1, 1)
  have hx1 : x ≠ 1 := fun h => by
    have h' := congrArg (fun y => Multiplicative.toAdd y.1) h
    simp [x] at h'
  have hx3 : x ^ 3 = 1 := Prod.ext (hexp _) (hexp _)
  have hord : orderOf x = 3 := by
    have := Fact.mk Nat.prime_three
    exact orderOf_eq_prime hx3 hx1
  refine ⟨Subgroup.zpowers x, ⊤, fun g _ => Subgroup.mem_center_iff.2 (fun h => mul_comm _ _),
    by rw [Nat.card_zpowers, hord], le_top, ?_, fun k _ g => ?_, fun k _ => ?_⟩
  · rw [Subgroup.card_top, Nat.card_prod, Nat.card_eq_fintype_card, h3, sq]
  · rw [(commutatorElement_eq_one_iff_mul_comm).2 (mul_comm _ _)]
    exact one_mem _
  · exact Prod.ext (hexp _) (hexp _)

end Witness

end CayleyPGroupTimesTwo
