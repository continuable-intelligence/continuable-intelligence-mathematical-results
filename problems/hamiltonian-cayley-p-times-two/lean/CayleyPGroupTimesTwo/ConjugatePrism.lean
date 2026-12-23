import CayleyPGroupTimesTwo.ClassThree
import CayleyPGroupTimesTwo.PrismRung

set_option autoImplicit false

/-!
# Two labels in class three: the conjugate generates

Setting at the case `P' ≅ C_p × C_p` in class three: `|P'| = p²`, `P'` not central,
`γ₃ = ⁅P', P⁆` central of order `p` (`gamma_three_central`).

* `commutator_le_closure_conj_of_or`: for `P = ⟨x, y⟩`, `g y ∈ ⟨x⟩ P'` and
  either `x ∉ C_P(P')` or `γ₃ ≤ ⟨x⟩`, the subgroup `⟨x, g x g⁻¹⟩` contains `⟨x⟩ P'`. The element
  `u = x⁻¹ (g x g⁻¹) ∈ P'` lies outside `γ₃` (otherwise `x` and `y` commute modulo `γ₃` and
  `P' ≤ γ₃`); `γ₃ ≤ ⟨x, u⟩` (`x ∉ C_P(P')` the centralizer of `x` in `P'` is `γ₃`, so `⁅u, x⁆`
  generates `γ₃`); then `⟨u⟩ γ₃ = P'`. No class-two commutator calculus is needed: the argument
  passes through the centralizers of `P / γ₃` only. `commutator_le_closure_conj` is the case
  `x ∉ C_P(P')`.
* `hasHamiltonianCycle_of_two_labels`: an odd label `(x, ζ)` and an even label `(y, 1)` in `S` with
  `P = ⟨x, y⟩` and (`x ∉ C_P(P')` or `γ₃ ≤ ⟨x⟩`) give a Hamiltonian cycle of `mulCayley S`, through
  the prism case (`hasHamiltonianCycle_of_prism_rung`) over `M = ⟨x⟩ P'` with `n = |P: M|`;
  `hasHamiltonianCycle_of_two_labels_not_centralizing` is the case `x ∉ C_P(P')`.

Uniform in `p`, `P` and `n`; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

open scoped commutatorElement

/-- A subgroup containing the commutator subgroup is normal. -/
theorem normal_of_commutator_le {P : Type} [Group P] {M : Subgroup P}
    (h : commutator P ≤ M) : M.Normal := by
  refine ⟨fun m hm g => ?_⟩
  have hc : ⁅g, m⁆ ∈ M := h (by
    rw [_root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top m))
  have heq : g * m * g⁻¹ = ⁅g, m⁆ * m := by rw [commutatorElement_def]; group
  rw [heq]
  exact M.mul_mem hc hm

/-- Commuting modulo a normal subgroup: `a` lies in the pullback of the centralizer of the image
of `b` iff `⁅a, b⁆ ∈ N`. -/
theorem mem_comap_centralizer_iff {P : Type} [Group P] (N : Subgroup P) [N.Normal] (a b : P) :
    a ∈ (Subgroup.centralizer ({(b : P ⧸ N)} : Set (P ⧸ N))).comap (QuotientGroup.mk' N) ↔
      ⁅a, b⁆ ∈ N := by
  rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff, ← QuotientGroup.eq_one_iff,
    show ((⁅a, b⁆ : P) : P ⧸ N) = ⁅(a : P ⧸ N), (b : P ⧸ N)⁆ from
      map_commutatorElement (QuotientGroup.mk' N) a b,
    commutatorElement_eq_one_iff_mul_comm]
  simp only [Set.mem_singleton_iff, forall_eq, QuotientGroup.mk'_apply]
  exact eq_comm

/-- Between a subgroup `N` of order `p` and a subgroup `K` of order `p²`: a subgroup `J` with
`N ≤ J ≤ K` and an element outside `N` is `K`. -/
theorem eq_of_card_prime_sq {p : ℕ} (hp : p.Prime) {P : Type} [Group P] [Finite P]
    {N J K : Subgroup P} (hNJ : N ≤ J) (hJK : J ≤ K) (hN : Nat.card N = p)
    (hK : Nat.card K = p ^ 2) {u : P} (huJ : u ∈ J) (huN : u ∉ N) : J = K := by
  have hdvd : Nat.card J ∣ p ^ 2 := hK ▸ Subgroup.card_dvd_of_le hJK
  obtain ⟨i, hi2, hi⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hpJ : p ∣ Nat.card J := hN ▸ Subgroup.card_dvd_of_le hNJ
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [hi, pow_zero] at hpJ
    exact hp.one_lt.ne' (Nat.dvd_one.1 hpJ)
  have hi1 : i ≠ 1 := by
    rintro rfl
    have hNJ' : N = J := Subgroup.eq_of_le_of_card_ge hNJ (by rw [hi, hN, pow_one])
    rw [← hNJ'] at huJ
    exact huN huJ
  have hi2' : i = 2 := by omega
  exact Subgroup.eq_of_le_of_card_ge hJK (by rw [hi, hi2', hK])

/-- **Lemma (the conjugate generates), general form.** Let `P` be a finite `p`-group of
class three with `|P'| = p²` (`P'` not central), `P = ⟨x, y⟩`, `g ∈ P` with `g y ∈ ⟨x⟩ P'`, and
either `x ∉ C_P(P')` or `γ₃ = ⁅P', P⁆ ≤ ⟨x⟩`. Then `⟨x⟩ P' ≤ ⟨x, g x g⁻¹⟩`.

Proof: `γ₃` is central of order `p` (`gamma_three_central`). The element
`u = x⁻¹ (g x g⁻¹) = ⁅x⁻¹, g⁆ ∈ P'` lies outside `γ₃`: otherwise `g`, `x`, `P'`, hence
`⟨x⟩ P' ∋ g y` and `y`, commute with `x` modulo `γ₃`, so `x` and `y` commute modulo `γ₃`, every
commutator lies in `γ₃`, and `P' ≤ γ₃` contradicts `|P'| = p² > p`. Next `γ₃ ≤ ⟨x, g x g⁻¹⟩`:
directly when `γ₃ ≤ ⟨x⟩`; when `x ∉ C_P(P')`, the centralizer of `x` in `P'` is `γ₃`, so
`⁅u, x⁆ ≠ 1`, and it generates `γ₃`. Finally `⟨u⟩ γ₃ = P'`. -/
theorem commutator_le_closure_conj_of_or {p : ℕ} (hp : p.Prime) {P : Type} [Group P] [Finite P]
    (hP : IsPGroup p P) (hcard : Nat.card (commutator P) = p ^ 2)
    (hnc : ¬ commutator P ≤ Subgroup.center P) {x y g : P}
    (hgen : Subgroup.closure {x, y} = ⊤)
    (hx : x ∉ Subgroup.centralizer (commutator P : Set P) ∨
      ⁅commutator P, (⊤ : Subgroup P)⁆ ≤ Subgroup.zpowers x)
    (hgy : g * y ∈ Subgroup.closure {x} ⊔ commutator P) :
    Subgroup.closure {x} ⊔ commutator P ≤ Subgroup.closure {x, g * x * g⁻¹} := by
  classical
  obtain ⟨hγc, hγP', hγp⟩ := gamma_three_central hp hP hcard hnc
  set P' := commutator P with hP'def
  set γ := ⁅P', (⊤ : Subgroup P)⁆ with hγdef
  have hγn : γ.Normal := normal_of_le_center hγc
  have hcP' : ∀ a b : P, ⁅a, b⁆ ∈ P' := fun a b => by
    rw [hP'def, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  set H := Subgroup.closure ({x, g * x * g⁻¹} : Set P) with hHdef
  have hxH : x ∈ H := Subgroup.subset_closure (by simp)
  have hzH : g * x * g⁻¹ ∈ H := Subgroup.subset_closure (by simp)
  set u := x⁻¹ * (g * x * g⁻¹) with hudef
  have huH : u ∈ H := H.mul_mem (H.inv_mem hxH) hzH
  have huP' : u ∈ P' := by
    have heq : u = ⁅x⁻¹, g⁆ := by rw [commutatorElement_def, hudef]; group
    rw [heq]
    exact hcP' _ _
  -- the pullbacks of the centralizers modulo `γ₃`
  set Z : P → Subgroup P := fun b =>
    (Subgroup.centralizer ({(b : P ⧸ γ)} : Set (P ⧸ γ))).comap (QuotientGroup.mk' γ) with hZdef
  have hmemZ : ∀ a b, a ∈ Z b ↔ ⁅a, b⁆ ∈ γ := fun a b => mem_comap_centralizer_iff γ a b
  have hswap : ∀ a b, ⁅a, b⁆ ∈ γ ↔ ⁅b, a⁆ ∈ γ := fun a b => by
    rw [← commutatorElement_inv, inv_mem_iff]
  have hself : ∀ a, ⁅a, a⁆ ∈ γ := fun a => by rw [commutatorElement_self]; exact γ.one_mem
  -- step 1: `u ∉ γ₃`
  have huγ : u ∉ γ := by
    intro huγ
    have hMZ : Subgroup.closure {x} ⊔ P' ≤ Z x := by
      refine sup_le ((Subgroup.closure_le _).2 ?_) ?_
      · intro a ha
        rw [Set.mem_singleton_iff.1 ha, SetLike.mem_coe, hmemZ]
        exact hself x
      · intro c hc
        rw [hmemZ]
        exact Subgroup.commutator_mem_commutator hc (Subgroup.mem_top x)
    have hgZ : g ∈ Z x := by
      rw [hmemZ]
      have heq : ⁅g, x⁆ = x * u * x⁻¹ := by rw [commutatorElement_def, hudef]; group
      rw [heq]
      exact hγn.conj_mem u huγ x
    have hyZ : y ∈ Z x := by
      have heq : y = g⁻¹ * (g * y) := by group
      rw [heq]
      exact (Z x).mul_mem ((Z x).inv_mem hgZ) (hMZ hgy)
    have hZx : Z x = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      exact ⟨hMZ (Subgroup.mem_sup_left (Subgroup.subset_closure rfl)), hyZ⟩
    have hall : ∀ a b : P, ⁅a, b⁆ ∈ γ := by
      have hZtop : ∀ b, ⁅b, x⁆ ∈ γ → ⁅b, y⁆ ∈ γ → Z b = ⊤ := by
        intro b hbx hby
        rw [eq_top_iff, ← hgen, Subgroup.closure_le, Set.insert_subset_iff,
          Set.singleton_subset_iff, SetLike.mem_coe, SetLike.mem_coe, hmemZ, hmemZ, hswap,
          hswap y]
        exact ⟨hbx, hby⟩
      have hax : ∀ a, ⁅a, x⁆ ∈ γ := fun a => (hmemZ a x).1 (hZx ▸ Subgroup.mem_top a)
      have hZy : Z y = ⊤ := hZtop y (hax y) (hself y)
      have hay : ∀ a, ⁅a, y⁆ ∈ γ := fun a => (hmemZ a y).1 (hZy ▸ Subgroup.mem_top a)
      intro a b
      exact (hmemZ a b).1 (hZtop b (hax b) (hay b) ▸ Subgroup.mem_top a)
    have hle : P' ≤ γ := by
      rw [hP'def, _root_.commutator_def, Subgroup.commutator_le]
      intro a _ b _
      exact hall a b
    have h1 := Subgroup.card_le_of_le hle
    rw [hcard, hγp] at h1
    have h2 := hp.two_le
    nlinarith
  -- steps 2 and 3: `γ₃ ≤ H`
  have hγH : γ ≤ H := by
    rcases hx with hxC | hγx
    swap
    · exact hγx.trans (Subgroup.zpowers_le.2 hxH)
    -- step 2: `⁅u, x⁆ ≠ 1` (the centralizer of `x` in `P'` is `γ₃`)
    set w := ⁅u, x⁆ with hwdef
    have hw1 : w ≠ 1 := by
      intro hw
      have hux : u ∈ Subgroup.centralizer ({x} : Set P) ⊓ P' := by
        refine Subgroup.mem_inf.2 ⟨?_, huP'⟩
        rw [Subgroup.mem_centralizer_iff]
        intro h hh
        rw [Set.mem_singleton_iff.1 hh]
        exact ((commutatorElement_eq_one_iff_mul_comm).1 hw).symm
      have hγC : γ ≤ Subgroup.centralizer ({x} : Set P) ⊓ P' := by
        refine le_inf ?_ hγP'
        intro c hc
        rw [Subgroup.mem_centralizer_iff]
        intro h hh
        rw [Set.mem_singleton_iff.1 hh]
        exact Subgroup.mem_center_iff.1 (hγc hc) x
      have hCP' := eq_of_card_prime_sq hp hγC inf_le_right hγp hcard hux huγ
      apply hxC
      rw [Subgroup.mem_centralizer_iff]
      intro c hc
      have hcC : c ∈ Subgroup.centralizer ({x} : Set P) ⊓ P' := by
        rw [hCP']
        exact hc
      exact ((Subgroup.mem_centralizer_iff.1 hcC.1) x rfl).symm
    -- step 3: `w` generates `γ₃`
    have hwH : w ∈ H := by
      rw [hwdef, commutatorElement_def]
      exact H.mul_mem (H.mul_mem (H.mul_mem huH hxH) (H.inv_mem huH)) (H.inv_mem hxH)
    have hwγ : w ∈ γ := Subgroup.commutator_mem_commutator huP' (Subgroup.mem_top x)
    have hle : Subgroup.zpowers w ≤ γ := Subgroup.zpowers_le.2 hwγ
    have hdvd : Nat.card (Subgroup.zpowers w) ∣ p := hγp ▸ Subgroup.card_dvd_of_le hle
    rw [Nat.card_zpowers] at hdvd
    have hord : orderOf w ≠ 1 := fun h => hw1 (orderOf_eq_one_iff.1 h)
    have hordp : orderOf w = p := ((Nat.dvd_prime hp).1 hdvd).resolve_left hord
    have heq : Subgroup.zpowers w = γ :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, hordp, hγp])
    rw [← heq]
    exact Subgroup.zpowers_le.2 hwH
  -- step 4: `P' ≤ H`
  have hP'H : P' ⊓ H = P' :=
    eq_of_card_prime_sq hp (le_inf hγP' hγH) inf_le_left hγp hcard ⟨huP', huH⟩ huγ
  refine sup_le ((Subgroup.closure_le _).2 ?_) (hP'H ▸ inf_le_right)
  intro a ha
  rw [Set.mem_singleton_iff.1 ha]
  exact hxH

/-- **Lemma for `x ∉ C_P(P')`.** `P` a finite `p`-group with `|P'| = p²`, `P = ⟨x, y⟩`,
`x ∉ C_P(P')`, `g y ∈ ⟨x⟩ P'` ⟹ `⟨x⟩ P' ≤ ⟨x, g x g⁻¹⟩` (`P'` is not central, as `x` would
centralize it). -/
theorem commutator_le_closure_conj {p : ℕ} (hp : p.Prime) {P : Type} [Group P] [Finite P]
    (hP : IsPGroup p P) (hcard : Nat.card (commutator P) = p ^ 2) {x y g : P}
    (hgen : Subgroup.closure {x, y} = ⊤)
    (hxC : x ∉ Subgroup.centralizer (commutator P : Set P))
    (hgy : g * y ∈ Subgroup.closure {x} ⊔ commutator P) :
    Subgroup.closure {x} ⊔ commutator P ≤ Subgroup.closure {x, g * x * g⁻¹} := by
  have hnc : ¬ commutator P ≤ Subgroup.center P := by
    intro h
    apply hxC
    rw [Subgroup.mem_centralizer_iff]
    intro c hc
    exact ((Subgroup.mem_center_iff.1 (h hc)) x).symm
  exact commutator_le_closure_conj_of_or hp hP hcard hnc hgen (Or.inl hxC) hgy

/-- **Two labels in class three (the kernel).** Let `p` be an odd prime, `P` a finite
`p`-group of class three with `|P'| = p²`, and let `S` contain an odd label `(x, ζ)` and an even
label `(y, 1)` with `P = ⟨x, y⟩`, and either `x ∉ C_P(P')` or `γ₃ = ⁅P', P⁆ ≤ ⟨x⟩`. Then
`mulCayley S` has a Hamiltonian cycle.

Proof: `M = ⟨x⟩ P'` is normal, `P / M` is cyclic, generated by the image of `y`, of order
`n = orderOf (y M) ≥ 2` (`y ∈ M` would give `⟨x⟩ Φ(P) = P`, so `P = ⟨x⟩` and `P'` central);
`commutator_le_closure_conj_of_or` with `g = y^(n-1)` (`g y = y^n ∈ M`) gives
`M ≤ ⟨x, y^(n-1) x y^-(n-1)⟩`, and the prism case `hasHamiltonianCycle_of_prism_rung` closes. -/
theorem hasHamiltonianCycle_of_two_labels {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {P : Type} [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P)
    (hcard : Nat.card (commutator P) = p ^ 2) (hnc : ¬ commutator P ≤ Subgroup.center P)
    (S : Set (P × C2)) (x y : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (hy : ((y, 1) : P × C2) ∈ S)
    (hgen : Subgroup.closure {x, y} = ⊤)
    (hxγ : x ∉ Subgroup.centralizer (commutator P : Set P) ∨
      ⁅commutator P, (⊤ : Subgroup P)⁆ ≤ Subgroup.zpowers x) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set M := Subgroup.closure {x} ⊔ commutator P with hMdef
  have hMn : M.Normal := normal_of_commutator_le le_sup_right
  have hxM : x ∈ M := Subgroup.mem_sup_left (Subgroup.subset_closure rfl)
  -- `y ∉ M`
  have hyM : y ∉ M := by
    intro hy'
    have hMtop : M = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      exact ⟨hxM, hy'⟩
    have hfr : Subgroup.closure {x} ⊔ frattini P = ⊤ := by
      rw [eq_top_iff, ← hMtop]
      exact sup_le_sup_left (BurnsideBasis.commutator_le_frattini hP) _
    have hxtop := frattini_nongenerating hfr
    apply hnc
    intro c _
    rw [Subgroup.mem_center_iff]
    intro d
    have hmem : ∀ e : P, e ∈ Subgroup.zpowers x := fun e => by
      rw [Subgroup.zpowers_eq_closure, hxtop]
      exact Subgroup.mem_top e
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hmem c)
    obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hmem d)
    exact (Commute.zpow_zpow_self x l k).eq
  -- the quotient `P / M` is generated by the image of `y`
  set q : P →* P ⧸ M := QuotientGroup.mk' M with hqdef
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
  have hcardM : Nat.card P = n * Nat.card M := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup M, hcardQ]
  have hn0 : 0 < n := orderOf_pos (q y)
  have hn1 : n ≠ 1 := by
    intro h
    apply hyM
    rw [hndef, orderOf_eq_one_iff] at h
    exact (QuotientGroup.eq_one_iff y).1 h
  have hn : 2 ≤ n := by omega
  have hyk : ∀ k : ℕ, 0 < k → k < n → y ^ k ∉ M := by
    intro k hk hkn hmem
    apply pow_ne_one_of_lt_orderOf hk.ne' hkn
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 hmem
  have hyn : y ^ (n - 1) * y ∈ M := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ n by omega)]
    apply (QuotientGroup.eq_one_iff _).1
    change q (y ^ n) = 1
    rw [map_pow, hndef, pow_orderOf_eq_one]
  have hgenM : M ≤ Subgroup.closure {x, y ^ (n - 1) * x * (y ^ (n - 1))⁻¹} :=
    commutator_le_closure_conj_of_or hp hP hcard hnc hgen hxγ hyn
  exact hasHamiltonianCycle_of_prism_rung hp2 hP S x y hx hy M hn hMn hxM hyk hcardM hgenM

/-- **Two labels, `x ∉ C_P(P')`.** Let `p` be an odd prime, `P` a
finite `p`-group with `|P'| = p²`, and let `S` contain an odd label `(x, ζ)` and an even label
`(y, 1)` with `P = ⟨x, y⟩` and `x ∉ C_P(P')`. Then `mulCayley S` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_two_labels_not_centralizing {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {P : Type} [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P)
    (hcard : Nat.card (commutator P) = p ^ 2) (S : Set (P × C2)) (x y : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (hy : ((y, 1) : P × C2) ∈ S)
    (hgen : Subgroup.closure {x, y} = ⊤)
    (hxC : x ∉ Subgroup.centralizer (commutator P : Set P)) :
    HasHamiltonianCycle (mulCayley S) := by
  have hnc : ¬ commutator P ≤ Subgroup.center P := by
    intro h
    apply hxC
    rw [Subgroup.mem_centralizer_iff]
    intro c hc
    exact ((Subgroup.mem_center_iff.1 (h hc)) x).symm
  exact hasHamiltonianCycle_of_two_labels hp hp2 hP hcard hnc S x y hx hy hgen (Or.inl hxC)

end CayleyPGroupTimesTwo
