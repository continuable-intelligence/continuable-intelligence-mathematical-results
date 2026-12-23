import CayleyPGroupTimesTwo.AltSnake
import CayleyPGroupTimesTwo.ConjugatePrism

set_option autoImplicit false

/-!
# Two labels in class three with `y^n ∉ ⟨x⟩`: the alternating snake

Setting at the case `P' ≅ C_p × C_p`: `|P'| = p²`, `P'` of exponent `p`, `P'` not
central, `P = ⟨x, y⟩`, `x ∈ C_P(P')` and `γ₃ = ⁅P', P⁆ ⊄ ⟨x⟩`. Then `M = ⟨x⟩ P'` with
`⟨x⟩ ∩ P' = 1`, `n = |P: M|`,
`y^n = a e` with `a ∈ ⟨x⟩`, `e ∈ P'`.

* `commutator_le_of_commutatorElement_mem`: two generators commuting modulo a normal `N` force
  `P' ≤ N`.
* `commute_of_conj_mem_zpowers`: if `z c z⁻¹ ∈ ⟨c⟩`, `c^p = 1` and `z c z⁻¹ c⁻¹` is central, then
  `z` and `c` commute.
* `not_mem_center_of_card_commutator`: `c = x⁻¹ y⁻¹ x y` of order dividing `p` is not central
  when `|P'| = p²`.
* `eq_one_of_mem_zpowers_of_mem_commutator`: `⟨x⟩ ∩ P' = 1`.
* `altSnake_inj_of_decomp`: the injectivity hypothesis of `hasHamiltonianCycle_of_alt_snake` for
  `K = p`, `L = n p`, from `z^n = a e` with `e ∉ ⟨c⟩` (the risky joint (A), (B)).
* `hasHamiltonianCycle_of_alt_snake_decomp`: the alternating snake for one orientation `z`.
* `hasHamiltonianCycle_of_two_labels_snake`: with `y^d ∈ M \ ⟨x⟩` for some `d`
  is Hamiltonian; the orientation `y` is used when `e ∉ ⟨c⟩`, the orientation `y⁻¹` otherwise
  (`c' = x⁻¹ y x y⁻¹ ∉ ⟨c⟩`, as `c` is not central).

Uniform in `p`, `P` and `n`; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

open scoped commutatorElement

/-- **Two generators commuting modulo `N`.** If `P = ⟨x, y⟩` and `⁅x, y⁆ ∈ N` for a normal
subgroup `N`, then `P' ≤ N`. -/
theorem commutator_le_of_commutatorElement_mem {P : Type} [Group P] (N : Subgroup P) [N.Normal]
    {x y : P} (hgen : Subgroup.closure {x, y} = ⊤) (hxy : ⁅x, y⁆ ∈ N) :
    commutator P ≤ N := by
  set Z : P → Subgroup P := fun b =>
    (Subgroup.centralizer ({(b : P ⧸ N)} : Set (P ⧸ N))).comap (QuotientGroup.mk' N) with hZdef
  have hmemZ : ∀ a b, a ∈ Z b ↔ ⁅a, b⁆ ∈ N := fun a b => mem_comap_centralizer_iff N a b
  have hswap : ∀ a b, ⁅a, b⁆ ∈ N ↔ ⁅b, a⁆ ∈ N := fun a b => by
    rw [← commutatorElement_inv, inv_mem_iff]
  have hself : ∀ a, ⁅a, a⁆ ∈ N := fun a => by rw [commutatorElement_self]; exact N.one_mem
  have hZtop : ∀ b, ⁅b, x⁆ ∈ N → ⁅b, y⁆ ∈ N → Z b = ⊤ := by
    intro b hbx hby
    rw [eq_top_iff, ← hgen, Subgroup.closure_le, Set.insert_subset_iff,
      Set.singleton_subset_iff, SetLike.mem_coe, SetLike.mem_coe, hmemZ, hmemZ, hswap,
      hswap y]
    exact ⟨hbx, hby⟩
  have hZx : Z x = ⊤ := hZtop x (hself x) hxy
  have hax : ∀ a, ⁅a, x⁆ ∈ N := fun a => (hmemZ a x).1 (hZx ▸ Subgroup.mem_top a)
  have hZy : Z y = ⊤ := hZtop y (hax y) (hself y)
  have hay : ∀ a, ⁅a, y⁆ ∈ N := fun a => (hmemZ a y).1 (hZy ▸ Subgroup.mem_top a)
  rw [_root_.commutator_def, Subgroup.commutator_le]
  intro a _ b _
  exact (hmemZ a b).1 (hZtop b (hax b) (hay b) ▸ Subgroup.mem_top a)

/-- **A conjugate inside `⟨c⟩` with a central quotient commutes.** If `c^p = 1`,
`z c z⁻¹ ∈ ⟨c⟩` and `z c z⁻¹ c⁻¹` is central, then `z` and `c` commute. -/
theorem commute_of_conj_mem_zpowers {p : ℕ} (hp : p.Prime) {P : Type} [Group P] [Finite P]
    {c z : P}
    (hc : c ^ p = 1) (hzc : z * c * z⁻¹ * c⁻¹ ∈ Subgroup.center P)
    (hmem : z * c * z⁻¹ ∈ Subgroup.zpowers c) : Commute z c := by
  have : Fact p.Prime := ⟨hp⟩
  set w := z * c * z⁻¹ * c⁻¹ with hw
  by_cases hw1 : w = 1
  · have h1 : z * c * z⁻¹ = c := by rw [← mul_inv_eq_one]; exact hw1
    have h2 : z * c = c * z :=
      calc z * c = z * c * z⁻¹ * z := by group
        _ = c * z := by rw [h1]
    exact h2
  · have hwc : w ∈ Subgroup.zpowers c :=
      Subgroup.mul_mem _ hmem (Subgroup.inv_mem _ (Subgroup.mem_zpowers c))
    have hwp : w ^ p = 1 := by
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hwc
      rw [← hj, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hc, one_zpow]
    have hordw : orderOf w = p := orderOf_eq_prime hwp hw1
    have hordc : orderOf c ∣ p := orderOf_dvd_of_pow_eq_one hc
    have hle : Subgroup.zpowers w ≤ Subgroup.zpowers c := Subgroup.zpowers_le.2 hwc
    have heq : Subgroup.zpowers w = Subgroup.zpowers c :=
      Subgroup.eq_of_le_of_card_ge hle (by
        rw [Nat.card_zpowers, Nat.card_zpowers, hordw]
        exact Nat.le_of_dvd hp.pos hordc)
    have hcw : c ∈ Subgroup.zpowers w := heq ▸ Subgroup.mem_zpowers c
    have hcZ : c ∈ Subgroup.center P := Subgroup.zpowers_le.2 hzc hcw
    exact Subgroup.mem_center_iff.1 hcZ z

/-- **The commutator `x⁻¹ y⁻¹ x y` is not central** when `P = ⟨x, y⟩`, `|P'| = p²` and the
commutator has order dividing `p`. -/
theorem not_mem_center_of_card_commutator {p : ℕ} (hp : p.Prime) {P : Type} [Group P]
    [Finite P] (hcard : Nat.card (commutator P) = p ^ 2) {x y : P}
    (hgen : Subgroup.closure {x, y} = ⊤) (hc : (x⁻¹ * y⁻¹ * x * y) ^ p = 1) :
    x⁻¹ * y⁻¹ * x * y ∉ Subgroup.center P := by
  intro hZ
  set c := x⁻¹ * y⁻¹ * x * y with hcdef
  have hxy : ⁅x, y⁆ = c := by
    rw [commutatorElement_def]
    have h1 : x * y = y * x * c := by rw [hcdef]; group
    rw [h1]
    calc y * x * c * x⁻¹ * y⁻¹ = (y * x * c) * (y * x)⁻¹ := by group
      _ = c := by rw [Subgroup.mem_center_iff.1 hZ (y * x)]; group
  have hN : (Subgroup.zpowers c).Normal := normal_of_le_center (Subgroup.zpowers_le.2 hZ)
  have hle : commutator P ≤ Subgroup.zpowers c :=
    commutator_le_of_commutatorElement_mem _ hgen (hxy ▸ Subgroup.mem_zpowers c)
  have h1 := Subgroup.card_le_of_le hle
  rw [hcard, Nat.card_zpowers] at h1
  have h2 : orderOf c ≤ p := Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one hc)
  have h3 := hp.two_le
  nlinarith

/-- **`⟨x⟩ ∩ P' = 1`.** Let `P` be a finite `p`-group with `|P'| = p²`, `P'` of
exponent `p` and not central, `P = ⟨x, y⟩`, `x ∈ C_P(P')` and `γ₃ ⊄ ⟨x⟩`. Then every element of
`⟨x⟩ ∩ P'` is `1`. Proof: `x^p` is central (`y⁻¹ x y = x c` with `c ∈ P'` commuting with `x`,
`c^p = 1`); a power `x^k ∈ P'` with `p ∤ k` would put `x` in `P' ≤ Φ(P)`, so `P = ⟨y⟩`; a
power `x^(p m)` is central, hence in `γ₃` (`Z(P) ∩ P' = γ₃`), and a nontrivial one would
generate `γ₃ ≤ ⟨x⟩`. -/
theorem eq_one_of_mem_zpowers_of_mem_commutator {p : ℕ} (hp : p.Prime) {P : Type} [Group P]
    [Finite P] (hP : IsPGroup p P) (hcard : Nat.card (commutator P) = p ^ 2)
    (hexp : ∀ e ∈ commutator P, e ^ p = 1) (hnc : ¬ commutator P ≤ Subgroup.center P)
    {x y : P} (hgen : Subgroup.closure {x, y} = ⊤)
    (hxC : x ∈ Subgroup.centralizer (commutator P : Set P))
    (hγx : ¬ ⁅commutator P, (⊤ : Subgroup P)⁆ ≤ Subgroup.zpowers x)
    {e : P} (hex : e ∈ Subgroup.zpowers x) (heP : e ∈ commutator P) : e = 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hγc, hγP', hγp⟩ := gamma_three_central hp hP hcard hnc
  set γ := ⁅commutator P, (⊤ : Subgroup P)⁆ with hγdef
  set c := x⁻¹ * y⁻¹ * x * y with hcdef
  have hcP : c ∈ commutator P := by
    have heq : c = ⁅x⁻¹, y⁻¹⁆ := by rw [commutatorElement_def, hcdef]; group
    rw [heq, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hcx : Commute c x := Subgroup.mem_centralizer_iff.1 hxC c hcP
  -- `x^p` is central
  have hconj : y⁻¹ * x ^ p * y = x ^ p := by
    have h1 : y⁻¹ * x * y = x * c := by rw [hcdef]; group
    have h2 : (y⁻¹ * x * y) ^ p = y⁻¹ * x ^ p * y := by
      have := conj_pow (i := p) (a := y⁻¹) (b := x)
      simpa using this
    rw [← h2, h1, hcx.symm.mul_pow, hexp c hcP, mul_one]
  have hxpZ : x ^ p ∈ Subgroup.center P := by
    have hcen : Subgroup.centralizer ({x ^ p} : Set P) = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le, Set.insert_subset_iff,
        Set.singleton_subset_iff, SetLike.mem_coe, SetLike.mem_coe,
        Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
      refine ⟨fun h hh => ?_, fun h hh => ?_⟩
      · rw [Set.mem_singleton_iff.1 hh]
        exact ((Commute.refl x).pow_left p).eq
      · rw [Set.mem_singleton_iff.1 hh]
        calc x ^ p * y = y * (y⁻¹ * x ^ p * y) := by group
          _ = y * x ^ p := by rw [hconj]
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : g ∈ Subgroup.centralizer ({x ^ p} : Set P) := hcen ▸ Subgroup.mem_top g
    exact (Subgroup.mem_centralizer_iff.1 hg (x ^ p) rfl).symm
  -- the power `e = x^k`
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (mem_zpowers_iff_mem_range_orderOf.1 hex)
  by_cases hpk : p ∣ k
  · obtain ⟨m, rfl⟩ := hpk
    have heZ : x ^ (p * m) ∈ Subgroup.center P := by
      rw [pow_mul]
      exact Subgroup.pow_mem _ hxpZ m
    have heγ : x ^ (p * m) ∈ γ := by
      by_contra hne
      have hJ := eq_of_card_prime_sq hp (le_inf hγc hγP') inf_le_right hγp hcard
        (Subgroup.mem_inf.2 ⟨heZ, heP⟩) hne
      apply hnc
      rw [← hJ]
      exact inf_le_left
    by_contra he1
    have hord : orderOf (x ^ (p * m)) = p := orderOf_eq_prime (hexp _ heP) he1
    have hle : Subgroup.zpowers (x ^ (p * m)) ≤ γ := Subgroup.zpowers_le.2 heγ
    have heq : Subgroup.zpowers (x ^ (p * m)) = γ :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, hord, hγp])
    apply hγx
    rw [← heq]
    exact Subgroup.zpowers_le.2 hex
  · exfalso
    obtain ⟨j, hj⟩ := (IsPGroup.iff_orderOf.1 hP) x
    have hcop : k.Coprime (orderOf x) := by
      rw [hj]
      exact Nat.Coprime.pow_right j ((Nat.Prime.coprime_iff_not_dvd hp).2 hpk).symm
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
    have hxP : x ∈ commutator P := by
      rw [← hm]
      exact Subgroup.pow_mem _ heP m
    have hxΦ : x ∈ frattini P := BurnsideBasis.commutator_le_frattini hP hxP
    have hfr : Subgroup.closure {y} ⊔ frattini P = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      exact ⟨Subgroup.mem_sup_right hxΦ, Subgroup.mem_sup_left (Subgroup.subset_closure rfl)⟩
    have hytop := frattini_nongenerating hfr
    apply hnc
    intro g _
    rw [Subgroup.mem_center_iff]
    intro d
    have hmem : ∀ f : P, f ∈ Subgroup.zpowers y := fun f => by
      rw [Subgroup.zpowers_eq_closure, hytop]
      exact Subgroup.mem_top f
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hmem g)
    obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hmem d)
    exact (Commute.zpow_zpow_self y b a).eq

/-- One side (`r' ≤ r`) of `altSnake_inj_of_decomp`. -/
theorem altSnake_inj_of_decomp_le {p : ℕ} (hp : p.Prime) {P : Type} [Group P]
    {A : Subgroup P} {x z c a e : P} {n : ℕ}
    (hAx : ∀ g ∈ A, Commute g x)
    (hdisj : ∀ g ∈ Subgroup.zpowers x, g ∈ A → g = 1)
    (hcA : c ∈ A) (hcp : c ^ p = 1) (hc1 : c ≠ 1)
    (hn : ∀ d : ℕ, z ^ d ∈ Subgroup.zpowers x ⊔ A → n ∣ d)
    (ha : a ∈ Subgroup.zpowers x) (heA : e ∈ A) (hep : e ^ p = 1) (hzn : z ^ n = a * e)
    (hec : e ∉ Subgroup.zpowers c) (i i' r r' : ℕ) (hr : r < n * p) (hle : r' ≤ r)
    (hmem : c ^ i * z ^ r * (c ^ i' * z ^ r')⁻¹ ∈ Subgroup.zpowers x) :
    i % p = i' % p ∧ r = r' := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
  have hcomm : ∀ g ∈ A, ∀ q : ℕ, Commute ((x ^ k) ^ q) g := fun g hg q =>
    (((hAx g hg).zpow_right k).pow_right q).symm
  set d := r - r' with hd
  have hzd : z ^ r * (z ^ r')⁻¹ = z ^ d := (pow_sub z hle).symm
  have hmem' : c ^ i * z ^ d * (c ^ i')⁻¹ ∈ Subgroup.zpowers x := by
    rw [← hzd]
    have heq : c ^ i * (z ^ r * (z ^ r')⁻¹) * (c ^ i')⁻¹ =
        c ^ i * z ^ r * (c ^ i' * z ^ r')⁻¹ := by group
    rw [heq]
    exact hmem
  -- `z^d ∈ ⟨x⟩ A`, so `n ∣ d`
  have hzdM : z ^ d ∈ Subgroup.zpowers x ⊔ A := by
    have heq : z ^ d = (c ^ i)⁻¹ * (c ^ i * z ^ d * (c ^ i')⁻¹) * c ^ i' := by group
    rw [heq]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ (Subgroup.mem_sup_left hmem'))
      (Subgroup.mem_sup_right (Subgroup.pow_mem _ hcA _))
    exact Subgroup.inv_mem _ (Subgroup.mem_sup_right (Subgroup.pow_mem _ hcA _))
  obtain ⟨q, hq⟩ := hn d hzdM
  have hzq : z ^ d = (x ^ k) ^ q * e ^ q := by
    rw [hq, pow_mul, hzn, (((hAx e heA).zpow_right k).symm).mul_pow]
  -- the `A`-part `u = c^i e^q c^-i'` lies in `⟨x⟩ ∩ A`
  set u := c ^ i * e ^ q * (c ^ i')⁻¹ with hu
  have huA : u ∈ A :=
    A.mul_mem (A.mul_mem (A.pow_mem hcA i) (A.pow_mem heA q)) (A.inv_mem (A.pow_mem hcA i'))
  have hsplit : c ^ i * z ^ d * (c ^ i')⁻¹ = (x ^ k) ^ q * u := by
    rw [hzq, hu, ← mul_assoc, ← (hcomm (c ^ i) (A.pow_mem hcA i) q).eq]
    simp only [mul_assoc]
  have huX : u ∈ Subgroup.zpowers x := by
    have heq : u = ((x ^ k) ^ q)⁻¹ * (c ^ i * z ^ d * (c ^ i')⁻¹) := by rw [hsplit]; group
    rw [heq]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _
      (Subgroup.zpow_mem_zpowers x k) q)) hmem'
  have hu1 : u = 1 := hdisj u huX huA
  -- `e^q ∈ ⟨c⟩`, so `q = 0` or `p ∣ q`
  have heq : e ^ q = (c ^ i)⁻¹ * c ^ i' := by
    calc e ^ q = (c ^ i)⁻¹ * u * c ^ i' := by rw [hu]; group
      _ = (c ^ i)⁻¹ * c ^ i' := by rw [hu1, mul_one]
  have hd0 : d = 0 := by
    by_contra hd0
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact hd0 (by rw [hq, mul_zero])
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hd0 (by rw [hq, zero_mul])
    have hqp : q < p := by
      have h1 : n * q < n * p := by omega
      exact Nat.lt_of_mul_lt_mul_left h1
    have hcop : q.Coprime (orderOf e) :=
      Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hep)
        ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt
          (Nat.pos_of_ne_zero hq0) hqp)).symm
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
    apply hec
    rw [← hm, heq]
    exact Subgroup.pow_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _
      (Subgroup.npow_mem_zpowers c i)) (Subgroup.npow_mem_zpowers c i')) m
  have hrr : r = r' := by omega
  refine ⟨?_, hrr⟩
  -- `c^i = c^i'`
  have hcc : c ^ i * (c ^ i')⁻¹ = 1 := by
    apply hdisj
    · have heq : c ^ i * (c ^ i')⁻¹ = c ^ i * z ^ r * (c ^ i' * z ^ r')⁻¹ := by
        rw [hrr]; group
      rw [heq]
      exact hmem
    · exact A.mul_mem (A.pow_mem hcA i) (A.inv_mem (A.pow_mem hcA i'))
  have hci : c ^ i = c ^ i' := mul_inv_eq_one.1 hcc
  rw [pow_eq_pow_iff_modEq, orderOf_eq_prime hcp hc1] at hci
  exact hci

/-- **Injectivity of the alternating snake (joints (A) and (B).** Let `A` be a
subgroup centralized by `x` with `⟨x⟩ ∩ A = 1`, `c ∈ A` of order `p`, `n ∣ d` whenever
`z^d ∈ ⟨x⟩ A`, and `z^n = a e` with `a ∈ ⟨x⟩`, `e ∈ A \ ⟨c⟩`, `e^p = 1`. Then for
`r, r' < n p`, `c^i z^r (c^i' z^r')⁻¹ ∈ ⟨x⟩` forces `i ≡ i' (mod p)` and `r = r'`. -/
theorem altSnake_inj_of_decomp {p : ℕ} (hp : p.Prime) {P : Type} [Group P]
    {A : Subgroup P} {x z c a e : P} {n : ℕ}
    (hAx : ∀ g ∈ A, Commute g x)
    (hdisj : ∀ g ∈ Subgroup.zpowers x, g ∈ A → g = 1)
    (hcA : c ∈ A) (hcp : c ^ p = 1) (hc1 : c ≠ 1)
    (hn : ∀ d : ℕ, z ^ d ∈ Subgroup.zpowers x ⊔ A → n ∣ d)
    (ha : a ∈ Subgroup.zpowers x) (heA : e ∈ A) (hep : e ^ p = 1) (hzn : z ^ n = a * e)
    (hec : e ∉ Subgroup.zpowers c) :
    ∀ i i' r r' : ℕ, r < n * p → r' < n * p →
      c ^ i * z ^ r * (c ^ i' * z ^ r')⁻¹ ∈ Subgroup.zpowers x → i % p = i' % p ∧ r = r' := by
  intro i i' r r' hr hr' hmem
  rcases le_total r' r with hle | hle
  · exact altSnake_inj_of_decomp_le hp hAx hdisj hcA hcp hc1 hn ha heA hep hzn hec i i' r r'
      hr hle hmem
  · have hmem' : c ^ i' * z ^ r' * (c ^ i * z ^ r)⁻¹ ∈ Subgroup.zpowers x := by
      have heq : c ^ i' * z ^ r' * (c ^ i * z ^ r)⁻¹ = (c ^ i * z ^ r * (c ^ i' * z ^ r')⁻¹)⁻¹ := by
        group
      rw [heq]
      exact Subgroup.inv_mem _ hmem
    obtain ⟨h1, h2⟩ := altSnake_inj_of_decomp_le hp hAx hdisj hcA hcp hc1 hn ha heA hep hzn hec
      i' i r' r hr' hle hmem'
    exact ⟨h1.symm, h2.symm⟩

/-- **The alternating snake over `⟨x⟩ A`, one orientation.** Let `p` be an odd prime, `P` a finite
`p`-group, `(x, ζ) ∈ S`, `(z, 1) ∈ S ∪ S⁻¹`, `A` a normal subgroup of order `p²` and exponent `p`
centralized by `x` with `⟨x⟩ ∩ A = 1`, `c = x⁻¹ z⁻¹ x z ∈ A \ {1}`, `n ≥ 1` with `n ∣ d` whenever
`z^d ∈ ⟨x⟩ A`, `z^n = a e` with `a ∈ ⟨x⟩`, `e ∈ A \ ⟨c⟩`, and `|P| = n |⟨x⟩ A|`. Then
`mulCayley S` has a Hamiltonian cycle (`hasHamiltonianCycle_of_alt_snake` with `K = p`,
`L = n p`). -/
theorem hasHamiltonianCycle_of_alt_snake_decomp {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
    [Group P] [Fintype P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2))
    (A : Subgroup P) [A.Normal] (x z a e : P) {n : ℕ}
    (hx : ((x, zeta) : P × C2) ∈ S) (hz : ((z, 1) : P × C2) ∈ S ∨ ((z, 1) : P × C2)⁻¹ ∈ S)
    (h3 : 3 ≤ Fintype.card (P × C2))
    (hAx : ∀ g ∈ A, Commute g x) (hdisj : ∀ g ∈ Subgroup.zpowers x, g ∈ A → g = 1)
    (hAp : ∀ g ∈ A, g ^ p = 1) (hcardA : Nat.card A = p ^ 2)
    (hcA : x⁻¹ * z⁻¹ * x * z ∈ A) (hc1 : x⁻¹ * z⁻¹ * x * z ≠ 1)
    (hn1 : 1 ≤ n) (hn : ∀ d : ℕ, z ^ d ∈ Subgroup.zpowers x ⊔ A → n ∣ d)
    (ha : a ∈ Subgroup.zpowers x) (heA : e ∈ A) (hzn : z ^ n = a * e)
    (hec : e ∉ Subgroup.zpowers (x⁻¹ * z⁻¹ * x * z))
    (hcard : Nat.card P = n * Nat.card (Subgroup.zpowers x ⊔ A : Subgroup P)) :
    HasHamiltonianCycle (mulCayley S) := by
  have hp := (Fact.out : p.Prime)
  set c := x⁻¹ * z⁻¹ * x * z with hcdef
  have hK : 1 ≤ p := hp.one_lt.le
  have hL : 1 ≤ n * p := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) hp.ne_zero)
  have hcx : Commute c x := hAx c hcA
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
  have hae : Commute (x ^ k) e := ((hAx e heA).zpow_right k).symm
  -- `z^(n p) ∈ ⟨x⟩`
  have hzL : z ^ (n * p) ∈ Subgroup.zpowers x := by
    rw [pow_mul, hzn, hae.mul_pow, hAp e heA, mul_one]
    exact Subgroup.pow_mem _ (Subgroup.zpow_mem_zpowers x k) p
  obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 hzL
  have hw : Commute (z ^ (n * p)) x := by
    rw [← hl]
    exact (Commute.refl x).zpow_left l
  obtain ⟨L', hL'⟩ : ∃ L', n * p = L' + 1 := ⟨n * p - 1, by omega⟩
  have hyx : z ^ (n * p - 1) * x = x * c * z ^ (n * p - 1) := by
    have hxc : x * c = z⁻¹ * x * z := by rw [hcdef]; group
    rw [hxc, show n * p - 1 = L' by omega]
    rw [hL'] at hw
    calc z ^ L' * x = z⁻¹ * (z ^ (L' + 1) * x) := by group
      _ = z⁻¹ * (x * z ^ (L' + 1)) := by rw [hw.eq]
      _ = z⁻¹ * x * z * z ^ L' := by group
  have hcK : c ^ p ∈ Subgroup.zpowers x := by
    rw [hAp c hcA]
    exact Subgroup.one_mem _
  have hinj := altSnake_inj_of_decomp hp hAx hdisj hcA (hAp c hcA) hc1 hn
    (Subgroup.zpow_mem_zpowers x k) heA (hAp e heA) hzn hec
  -- the count `|P| = p · n p · |⟨x⟩|`
  have hcardM : Nat.card (Subgroup.zpowers x ⊔ A : Subgroup P) =
      p ^ 2 * Nat.card (Subgroup.zpowers x) := by
    have h1 := Subgroup.relIndex_mul_relIndex (H := (⊥ : Subgroup P)) (K := A)
      (L := Subgroup.zpowers x ⊔ A) bot_le le_sup_right
    rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, Subgroup.relIndex_sup_right,
      ← Subgroup.inf_relIndex_right, hcardA] at h1
    have hbot : A ⊓ Subgroup.zpowers x = ⊥ := by
      rw [eq_bot_iff]
      intro g hg
      exact (Subgroup.mem_bot).2 (hdisj g (Subgroup.mem_inf.1 hg).2 (Subgroup.mem_inf.1 hg).1)
    rw [hbot, Subgroup.relIndex_bot_left] at h1
    exact h1.symm
  have hcard' : Nat.card P = p * (n * p) * Nat.card (Subgroup.zpowers x) := by
    rw [hcard, hcardM]
    ring
  exact hasHamiltonianCycle_of_alt_snake hp2 hP S x z c hx hz h3 hK hL hcx hyx hcK hinj hcard'

/-- **Lemma: two labels with `y^d ∈ ⟨x⟩ P' \ ⟨x⟩`.** Let `p` be an odd prime and
`P` a finite `p`-group with `|P'| = p²`, `P'` of exponent `p` and not central. Let `S` contain an
odd label `(x, ζ)` and an even label `(y, 1)` with `P = ⟨x, y⟩`, `x ∈ C_P(P')`,
`γ₃ = ⁅P', P⁆ ⊄ ⟨x⟩`, and some power `y^d` in `⟨x⟩ P'` but not in `⟨x⟩`. Then `mulCayley S` has a
Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_two_labels_snake {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {P : Type} [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P)
    (hcard : Nat.card (commutator P) = p ^ 2) (hexp : ∀ e ∈ commutator P, e ^ p = 1)
    (hnc : ¬ commutator P ≤ Subgroup.center P)
    (S : Set (P × C2)) (x y : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (hy : ((y, 1) : P × C2) ∈ S)
    (hgen : Subgroup.closure {x, y} = ⊤)
    (hxC : x ∈ Subgroup.centralizer (commutator P : Set P))
    (hγx : ¬ ⁅commutator P, (⊤ : Subgroup P)⁆ ≤ Subgroup.zpowers x)
    (hd : ∃ d : ℕ, y ^ d ∈ Subgroup.zpowers x ⊔ commutator P ∧ y ^ d ∉ Subgroup.zpowers x) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hγc, -, -⟩ := gamma_three_central hp hP hcard hnc
  set A := commutator P with hAdef
  set M := Subgroup.zpowers x ⊔ A with hMdef
  have hMn : M.Normal := normal_of_commutator_le le_sup_right
  have hAx : ∀ g ∈ A, Commute g x := fun g hg => Subgroup.mem_centralizer_iff.1 hxC g hg
  have hdisj : ∀ g ∈ Subgroup.zpowers x, g ∈ A → g = 1 := fun g hgx hgA =>
    eq_one_of_mem_zpowers_of_mem_commutator hp hP hcard hexp hnc hgen hxC hγx hgx hgA
  have hcomm : ∀ a b : P, ⁅a, b⁆ ∈ A := fun a b => by
    rw [hAdef, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  -- `c = x⁻¹ y⁻¹ x y`
  set c := x⁻¹ * y⁻¹ * x * y with hcdef
  have hcA : c ∈ A := by
    have heq : c = ⁅x⁻¹, y⁻¹⁆ := by rw [commutatorElement_def, hcdef]; group
    rw [heq]
    exact hcomm _ _
  have hcZ : c ∉ Subgroup.center P :=
    not_mem_center_of_card_commutator hp hcard hgen (hexp c hcA)
  have hc1 : c ≠ 1 := fun h => hcZ (h ▸ Subgroup.one_mem _)
  -- the quotient `P / M`, generated by the image of `y`
  set q : P →* P ⧸ M := QuotientGroup.mk' M with hqdef
  have hxM : x ∈ M := Subgroup.mem_sup_left (Subgroup.mem_zpowers x)
  have hqx : q x = 1 := (QuotientGroup.eq_one_iff x).2 hxM
  have hzp : ∀ r : P ⧸ M, r ∈ Subgroup.zpowers (q y) := by
    intro r
    have h1 : Subgroup.map q (Subgroup.closure {x, y}) = ⊤ := by
      rw [hgen]
      exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)
    rw [MonoidHom.map_closure, Set.image_pair, hqx, Subgroup.closure_insert_one] at h1
    rw [Subgroup.zpowers_eq_closure, h1]
    exact Subgroup.mem_top r
  set n := orderOf (q y) with hndef
  have hcardQ : Nat.card (P ⧸ M) = n := (orderOf_eq_card_of_forall_mem_zpowers hzp).symm
  have hcardP : Nat.card P = n * Nat.card M := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup M, hcardQ]
  have hn1 : 1 ≤ n := orderOf_pos (q y)
  have hny : ∀ d : ℕ, y ^ d ∈ M → n ∣ d := by
    intro d hdM
    apply orderOf_dvd_of_pow_eq_one
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 hdM
  have hynM : y ^ n ∈ M := by
    apply (QuotientGroup.eq_one_iff _).1
    change q (y ^ n) = 1
    rw [map_pow, hndef, pow_orderOf_eq_one]
  obtain ⟨a, ha, e, heA, hae⟩ := Subgroup.mem_sup_of_normal_right.1 hynM
  -- `e ≠ 1`
  have he1 : e ≠ 1 := by
    rintro rfl
    rw [mul_one] at hae
    obtain ⟨d, hdM, hdX⟩ := hd
    obtain ⟨m, rfl⟩ := hny d hdM
    apply hdX
    rw [pow_mul, ← hae]
    exact Subgroup.pow_mem _ ha m
  have h3 : 3 ≤ Fintype.card (P × C2) := by
    have h1 := Subgroup.card_le_card_group (commutator P)
    rw [hcard, Nat.card_eq_fintype_card] at h1
    rw [Fintype.card_prod, show Fintype.card C2 = 2 from rfl]
    have h2 := hp.two_le
    nlinarith
  by_cases hec : e ∈ Subgroup.zpowers c
  · -- orientation `y⁻¹`: `c' = x⁻¹ y x y⁻¹ = (y c y⁻¹)⁻¹`
    have hc' : x⁻¹ * y⁻¹⁻¹ * x * y⁻¹ = (y * c * y⁻¹)⁻¹ := by rw [hcdef]; group
    have hc'A : x⁻¹ * y⁻¹⁻¹ * x * y⁻¹ ∈ A := by
      rw [hc']
      exact A.inv_mem ((inferInstance : A.Normal).conj_mem c hcA y)
    have hc'1 : x⁻¹ * y⁻¹⁻¹ * x * y⁻¹ ≠ 1 := by
      rw [hc', inv_ne_one]
      intro h
      apply hc1
      calc c = y⁻¹ * (y * c * y⁻¹) * y := by group
        _ = 1 := by rw [h]; group
    have hec' : e⁻¹ ∉ Subgroup.zpowers (x⁻¹ * y⁻¹⁻¹ * x * y⁻¹) := by
      intro he'
      rw [hc', Subgroup.zpowers_inv, inv_mem_iff] at he'
      -- `⟨e⟩ = ⟨c⟩`, so `c ∈ ⟨y c y⁻¹⟩`, so `y⁻¹ c y ∈ ⟨c⟩`
      have hord : orderOf e = p := orderOf_eq_prime (hexp e heA) he1
      have heqz : Subgroup.zpowers e = Subgroup.zpowers c :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hec) (by
          rw [Nat.card_zpowers, Nat.card_zpowers, hord]
          exact Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one (hexp c hcA)))
      have hcy : c ∈ Subgroup.zpowers (y * c * y⁻¹) :=
        Subgroup.zpowers_le.2 he' (heqz ▸ Subgroup.mem_zpowers c)
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hcy
      have hmem : y⁻¹ * c * y⁻¹⁻¹ ∈ Subgroup.zpowers c := by
        have heq : y⁻¹ * c * y⁻¹⁻¹ = c ^ j :=
          calc y⁻¹ * c * y⁻¹⁻¹ = y⁻¹ * (y * c * y⁻¹) ^ j * y := by rw [hj, inv_inv]
            _ = c ^ j := by rw [conj_zpow]; group
        rw [heq]
        exact Subgroup.zpow_mem_zpowers c j
      have hcen : y⁻¹ * c * y⁻¹⁻¹ * c⁻¹ ∈ Subgroup.center P := by
        apply hγc
        have heq : y⁻¹ * c * y⁻¹⁻¹ * c⁻¹ = ⁅c, y⁻¹⁆⁻¹ := by rw [commutatorElement_def]; group
        rw [heq]
        exact Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator hcA (Subgroup.mem_top _))
      have hyc : Commute y⁻¹ c := commute_of_conj_mem_zpowers hp (hexp c hcA) hcen hmem
      apply hcZ
      rw [Subgroup.mem_center_iff]
      intro g
      have hcen' : Subgroup.centralizer ({c} : Set P) = ⊤ := by
        rw [eq_top_iff, ← hgen, Subgroup.closure_le, Set.insert_subset_iff,
          Set.singleton_subset_iff, SetLike.mem_coe, SetLike.mem_coe,
          Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
        refine ⟨fun h hh => ?_, fun h hh => ?_⟩
        · rw [Set.mem_singleton_iff.1 hh]
          exact (hAx c hcA).eq
        · rw [Set.mem_singleton_iff.1 hh]
          exact (Commute.inv_left_iff.1 hyc).symm.eq
      have hg : g ∈ Subgroup.centralizer ({c} : Set P) := hcen' ▸ Subgroup.mem_top g
      exact (Subgroup.mem_centralizer_iff.1 hg c rfl).symm
    have hny' : ∀ d : ℕ, y⁻¹ ^ d ∈ Subgroup.zpowers x ⊔ A → n ∣ d := by
      intro d hdM
      apply hny d
      rw [inv_pow, inv_mem_iff] at hdM
      exact hdM
    have hzn : y⁻¹ ^ n = a⁻¹ * e⁻¹ := by
      rw [inv_pow, ← hae, mul_inv_rev]
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
      exact (((hAx e heA).zpow_right k).inv_inv).eq
    have hy' : ((y⁻¹, 1) : P × C2) ∈ S ∨ ((y⁻¹, 1) : P × C2)⁻¹ ∈ S :=
      Or.inr (by simpa using hy)
    exact hasHamiltonianCycle_of_alt_snake_decomp hp2 hP S A x y⁻¹ a⁻¹ e⁻¹ hx hy' h3 hAx hdisj
      hexp hcard hc'A hc'1 hn1 hny' (Subgroup.inv_mem _ ha) (A.inv_mem heA) hzn hec' hcardP
  · exact hasHamiltonianCycle_of_alt_snake_decomp hp2 hP S A x y a e hx (Or.inl hy) h3 hAx hdisj
      hexp hcard hcA hc1 hn1 hny ha heA hae.symm hec hcardP

end CayleyPGroupTimesTwo
