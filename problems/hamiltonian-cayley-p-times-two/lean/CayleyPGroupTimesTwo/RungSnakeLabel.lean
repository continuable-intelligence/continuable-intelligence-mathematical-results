import CayleyPGroupTimesTwo.RungSnake
import CayleyPGroupTimesTwo.RungOddLabel

set_option autoImplicit false

/-!
# A snake along a label that commutes with `x` modulo `γ₃`

Let `p` be an odd prime and `P` a finite `p`-group of class three with `|P'| = p²`, so
`γ₃ = ⁅P', P⁆` is central of order `p` (`gamma_three_central`). Let `(x, ζ) ∈ S` with
`x ∈ C_P(P')` and `⁅h, x⁆ ∉ γ₃` for some `h`, and let `E ∈ S` be a label whose first
coordinate `e` satisfies `⁅e, x⁆ ∈ γ₃ \ 1` (a label in `K \ C_P(x)`,
`K = {g : ⁅g, x⁆ ∈ γ₃}`). Then `mulCayley S` has a Hamiltonian cycle
(`hasHamiltonianCycle_of_snake_label`).

Proof: `N`, the normal closure of `x` and `P'`, is commutative (`normalClosure_insert_comm`);
`e ∉ N`, `β` = the order of `e` modulo `N` is a power of `p` at least `p`; `M = ⟨e⟩ N` lies
in `K`; `exists_path_of_quotient` gives a path of `P / M` ending at `w ∉ K`; the snake along
`E` (`hasHamiltonianCycle_of_snake`) has case values `⁅u, x⁆ ∉ γ₃` and
`⁅u e^(β-1), x⁆ = ⁅e, x⁆^(β-1) ⁅u, x⁆` (`commutatorElement_mul_of_central`,
`commutatorElement_pow_of_central`) with `⁅e, x⁆^(β-1) ≠ 1` since `p ∣ β`; they generate
`P'`. Uniform in `p`, `P`, `S`; no rank hypothesis, no induction hypothesis, no `decide`, no
enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph
open scoped commutatorElement

/-- Commutators with a central factor: if `⁅g, x⁆` is central, `⁅u g, x⁆ = ⁅g, x⁆ ⁅u, x⁆`. -/
theorem commutatorElement_mul_of_central {P : Type} [Group P] (u g x : P)
    (hc : ⁅g, x⁆ ∈ Subgroup.center P) : ⁅u * g, x⁆ = ⁅g, x⁆ * ⁅u, x⁆ := by
  have hgx : g * x * g⁻¹ = ⁅g, x⁆ * x := by rw [commutatorElement_def]; group
  have hcu : u * ⁅g, x⁆ = ⁅g, x⁆ * u := Subgroup.mem_center_iff.1 hc u
  calc ⁅u * g, x⁆ = u * (g * x * g⁻¹) * u⁻¹ * x⁻¹ := by rw [commutatorElement_def]; group
    _ = (u * ⁅g, x⁆) * x * u⁻¹ * x⁻¹ := by rw [hgx, ← mul_assoc]
    _ = (⁅g, x⁆ * u) * x * u⁻¹ * x⁻¹ := by rw [hcu]
    _ = ⁅g, x⁆ * ⁅u, x⁆ := by rw [commutatorElement_def u x]; group

/-- Powers with a central commutator: `⁅e ^ k, x⁆ = ⁅e, x⁆ ^ k`. -/
theorem commutatorElement_pow_of_central {P : Type} [Group P] (e x : P)
    (hc : ⁅e, x⁆ ∈ Subgroup.center P) (k : ℕ) : ⁅e ^ k, x⁆ = ⁅e, x⁆ ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, commutatorElement_one_left]
  | succ k ih => rw [pow_succ, commutatorElement_mul_of_central _ _ _ hc, ih, pow_succ']

/-- The normal closure of `x` and `P'` is commutative when `x` centralizes `P'` and `P'` is
commutative. -/
theorem normalClosure_insert_comm {P : Type} [Group P] (x : P)
    (hxC : ∀ c ∈ commutator P, c * x = x * c)
    (hPc : ∀ a ∈ commutator P, ∀ b ∈ commutator P, a * b = b * a) :
    ∀ a ∈ Subgroup.normalClosure (insert x (commutator P : Set P)),
      ∀ b ∈ Subgroup.normalClosure (insert x (commutator P : Set P)), a * b = b * a := by
  have hcm : ∀ a b : P, ⁅a, b⁆ ∈ commutator P := fun a b => by
    rw [_root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  -- every generator is `c x` or `c` with `c ∈ P'`
  have hform : ∀ t ∈ Group.conjugatesOfSet (insert x (commutator P : Set P)),
      ∃ c ∈ commutator P, t = c * x ∨ t = c := by
    intro t ht
    obtain ⟨b, hb, hbt⟩ := Group.mem_conjugatesOfSet_iff.1 ht
    obtain ⟨g, rfl⟩ := isConj_iff.1 hbt
    have heq : g * b * g⁻¹ = ⁅g, b⁆ * b := by rw [commutatorElement_def]; group
    rcases hb with hb | hb
    · refine ⟨⁅g, x⁆, hcm g x, Or.inl ?_⟩
      rw [heq, hb]
    · exact ⟨⁅g, b⁆ * b, (commutator P).mul_mem (hcm g b) hb, Or.inr heq⟩
  have key : ∀ c ∈ commutator P, ∀ d ∈ commutator P,
      (c * x) * (d * x) = (d * x) * (c * x) ∧ (c * x) * d = d * (c * x) ∧
        c * (d * x) = (d * x) * c ∧ c * d = d * c := by
    intro c hc d hd
    have hcd := hPc c hc d hd
    have hxc : x * c = c * x := (hxC c hc).symm
    have hxd : x * d = d * x := (hxC d hd).symm
    refine ⟨?_, ?_, ?_, hcd⟩
    · calc (c * x) * (d * x) = c * (x * d) * x := by group
        _ = c * (d * x) * x := by rw [hxd]
        _ = (c * d) * x * x := by group
        _ = (d * c) * x * x := by rw [hcd]
        _ = d * (c * x) * x := by group
        _ = d * (x * c) * x := by rw [hxc]
        _ = (d * x) * (c * x) := by group
    · calc (c * x) * d = c * (x * d) := by group
        _ = c * (d * x) := by rw [hxd]
        _ = (c * d) * x := by group
        _ = (d * c) * x := by rw [hcd]
        _ = d * (c * x) := by group
    · calc c * (d * x) = (c * d) * x := by group
        _ = (d * c) * x := by rw [hcd]
        _ = d * (c * x) := by group
        _ = d * (x * c) := by rw [hxc]
        _ = (d * x) * c := by group
  have hTT : ∀ s ∈ Group.conjugatesOfSet (insert x (commutator P : Set P)),
      ∀ t ∈ Group.conjugatesOfSet (insert x (commutator P : Set P)), s * t = t * s := by
    intro s hs t ht
    obtain ⟨c, hc, hs'⟩ := hform s hs
    obtain ⟨d, hd, ht'⟩ := hform t ht
    obtain ⟨k1, k2, k3, k4⟩ := key c hc d hd
    rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl
    · exact k1
    · exact k2
    · exact k3
    · exact k4
  -- every generator commutes with the whole closure
  have hgen : ∀ s ∈ Group.conjugatesOfSet (insert x (commutator P : Set P)),
      ∀ b ∈ Subgroup.normalClosure (insert x (commutator P : Set P)), s * b = b * s := by
    intro s hs b hb
    have hle : Subgroup.normalClosure (insert x (commutator P : Set P)) ≤
        Subgroup.centralizer ({s} : Set P) := by
      refine (Subgroup.closure_le _).2 ?_
      intro t ht
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff] at hh
      rw [hh]
      exact hTT s hs t ht
    have := Subgroup.mem_centralizer_iff.1 (hle hb) s (Set.mem_singleton s)
    exact this
  intro a ha b hb
  have hle : Subgroup.normalClosure (insert x (commutator P : Set P)) ≤
      Subgroup.centralizer ({b} : Set P) := by
    refine (Subgroup.closure_le _).2 ?_
    intro t ht
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    rw [hh]
    exact (hgen t ht b hb).symm
  exact (Subgroup.mem_centralizer_iff.1 (hle ha) b (Set.mem_singleton b)).symm

/-- **Case E1.** Let `p` be an odd prime, `P` a finite `p`-group of class three with
`|P'| = p²`, `S` connected, `(x, ζ) ∈ S` with `x ∈ C_P(P')` and `⁅h, x⁆ ∉ γ₃` for some `h`.
If some label `E ∈ S` has `⁅E.1, x⁆ ∈ γ₃` and `⁅E.1, x⁆ ≠ 1`, then `mulCayley S` has a
Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_snake_label {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P)
    (hcard : Nat.card (commutator P) = p ^ 2) (hnc : ¬ commutator P ≤ Subgroup.center P)
    (S : Set (P × C2)) (hconn : (mulCayley S).Connected) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S)
    (hxC : x ∈ Subgroup.centralizer (commutator P : Set P))
    (hxW : ∃ h : P, ⁅h, x⁆ ∉ ⁅commutator P, (⊤ : Subgroup P)⁆)
    (E : P × C2) (hE : E ∈ S) (hEW : ⁅E.1, x⁆ ∈ ⁅commutator P, (⊤ : Subgroup P)⁆)
    (hE1 : ⁅E.1, x⁆ ≠ 1) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set W := ⁅commutator P, (⊤ : Subgroup P)⁆ with hWdef
  obtain ⟨hWZ, hWP', hWcard⟩ := gamma_three_central hp hP hcard hnc
  have hcP' : ∀ g h : P, ⁅g, h⁆ ∈ commutator P := by
    intro g h
    rw [_root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)
  have hPc : ∀ a ∈ commutator P, ∀ b ∈ commutator P, a * b = b * a := by
    intro a ha b hb
    have h := (IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard).is_comm.comm
      (⟨a, ha⟩ : commutator P) ⟨b, hb⟩
    exact congrArg Subtype.val h
  have hxC' : ∀ c ∈ commutator P, c * x = x * c := fun c hc =>
    Subgroup.mem_centralizer_iff.1 hxC c hc
  -- `N`: the normal closure of `x` and `P'`
  set N := Subgroup.normalClosure (insert x (commutator P : Set P)) with hNdef
  have hNc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := normalClosure_insert_comm x hxC' hPc
  have hxN : x ∈ N := Subgroup.subset_normalClosure (Set.mem_insert _ _)
  have hP'N : commutator P ≤ N := fun c hc =>
    Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ hc)
  have hNle : ∀ H : Subgroup P, x ∈ H → commutator P ≤ H → N ≤ H := by
    intro H hxH hP'H
    refine (Subgroup.closure_le H).2 ?_
    intro a ha
    obtain ⟨b, hb, hba⟩ := Group.mem_conjugatesOfSet_iff.1 ha
    obtain ⟨c, rfl⟩ := isConj_iff.1 hba
    have heq : c * b * c⁻¹ = ⁅c, b⁆ * b := by rw [commutatorElement_def]; group
    rw [SetLike.mem_coe, heq]
    have hbH : b ∈ H := by
      rcases hb with hb | hb
      · rw [hb]
        exact hxH
      · exact hP'H hb
    exact H.mul_mem (hP'H (hcP' c b)) hbH
  -- `K = {g : ⁅g, x⁆ ∈ γ₃}`
  set K := (Subgroup.centralizer ({(x : P ⧸ W)} : Set (P ⧸ W))).comap (QuotientGroup.mk' W)
    with hKdef
  have hmemK : ∀ g : P, g ∈ K ↔ ⁅g, x⁆ ∈ W := fun g => mem_comap_centralizer_iff W g x
  have hKtop : K ≠ ⊤ := by
    obtain ⟨h, hh⟩ := hxW
    intro hK
    exact hh ((hmemK h).1 (hK ▸ Subgroup.mem_top h))
  have hNK : N ≤ K := by
    refine hNle K ?_ ?_
    · rw [hmemK, commutatorElement_self]
      exact W.one_mem
    · intro c hc
      rw [hmemK, commutatorElement_eq_one_iff_mul_comm.2 (hxC' c hc)]
      exact W.one_mem
  have heK : E.1 ∈ K := (hmemK E.1).2 hEW
  have heN : E.1 ∉ N := fun h =>
    hE1 (commutatorElement_eq_one_iff_mul_comm.2 (hNc E.1 h x hxN))
  -- `β`: the order of `e` modulo `N`
  obtain ⟨a, ha⟩ : ∃ a : P ⧸ N, a = (E.1 : P ⧸ N) := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β : ℕ, β = orderOf a := ⟨_, rfl⟩
  have hQ : IsPGroup p (P ⧸ N) := hP.to_quotient N
  have hβ1 : β ≠ 1 := by
    intro h
    apply heN
    rw [← QuotientGroup.eq_one_iff, ← ha]
    exact orderOf_eq_one_iff.1 (hβdef ▸ h)
  have hβpos : 0 < β := hβdef ▸ orderOf_pos a
  have hpβ : p ∣ β := by
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 hQ) a
    rw [← hβdef] at hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hβ1 (by rw [hk, pow_zero])
    rw [hk]
    exact dvd_pow_self p hk0
  have hβ2 : 2 ≤ β := by
    have := Nat.le_of_dvd hβpos hpβ
    have := hp.two_le
    omega
  have hR : ∀ r r', r < β → r' < β → E.1 ^ r * (E.1 ^ r')⁻¹ ∈ N → r = r' := by
    intro r r' hr hr' h
    have h1 : a ^ r = a ^ r' := by
      have h0 := (QuotientGroup.eq_one_iff (E.1 ^ r * (E.1 ^ r')⁻¹)).2 h
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, QuotientGroup.mk_pow,
        mul_inv_eq_one, ← ha] at h0
      exact h0
    have h2 : r % β = r' % β := by
      rw [hβdef]
      exact pow_eq_pow_iff_modEq.1 h1
    rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at h2
  -- `M = ⟨e⟩ N`
  set M := (Subgroup.zpowers a).comap (QuotientGroup.mk' N) with hMdef
  have hmemM : ∀ g : P, g ∈ M ↔ (g : P ⧸ N) ∈ Subgroup.zpowers a := by
    intro g
    rw [hMdef, Subgroup.mem_comap, QuotientGroup.mk'_apply]
  have hNM : N ≤ M := by
    intro g hg
    rw [hmemM, (QuotientGroup.eq_one_iff g).2 hg]
    exact (Subgroup.zpowers a).one_mem
  have heM : E.1 ∈ M := by
    rw [hmemM, ← ha]
    exact Subgroup.mem_zpowers a
  have hMn : M.Normal := by
    constructor
    intro m hm g
    have heq : g * m * g⁻¹ = ⁅g, m⁆ * m := by rw [commutatorElement_def]; group
    rw [heq]
    exact M.mul_mem (hNM (hP'N (hcP' g m))) hm
  have hMK : M ≤ K := by
    intro m hm
    rw [hmemM] at hm
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hm
    have h1 : (E.1 ^ k)⁻¹ * m ∈ N := by
      rw [← QuotientGroup.eq, QuotientGroup.mk_zpow, ← ha]
      exact hk
    have h2 : m = E.1 ^ k * ((E.1 ^ k)⁻¹ * m) := by group
    rw [h2]
    exact K.mul_mem (K.zpow_mem heK k) (hNK h1)
  -- a path of `P / M` ending outside `K`
  set Es : Set P := Prod.fst '' S with hEsdef
  have hEs : Subgroup.closure Es ⊔ M = ⊤ := by
    rw [(connected_iff_closure_eq_top Es).1 (connected_fst S hconn), top_sup_eq]
  obtain ⟨α, hα, hcardα, y, hy, hdist, hend⟩ := exists_path_of_quotient hp2 hP M K hMK hKtop Es hEs
  have hlift : ∀ j, ∃ τ : P × C2, j + 1 < α → (τ ∈ S ∨ τ⁻¹ ∈ S) ∧ τ.1 = y j := by
    intro j
    by_cases hj : j + 1 < α
    · rcases hy j hj with h | h
      · obtain ⟨σ, hσ, hσ1⟩ := h
        exact ⟨σ, fun _ => ⟨Or.inl hσ, hσ1⟩⟩
      · obtain ⟨σ, hσ, hσ1⟩ := h
        refine ⟨σ⁻¹, fun _ => ⟨Or.inr (by rwa [inv_inv]), ?_⟩⟩
        rw [Prod.fst_inv, hσ1, inv_inv]
    · exact ⟨1, fun h => absurd h hj⟩
  choose t ht using hlift
  have hfst : ∀ i, i ≤ α - 1 → (walkProd t i).1 = walkProd y i := by
    intro i hi
    have h := map_walkProd (MonoidHom.fst P C2) t i
    rw [MonoidHom.coe_fst] at h
    rw [h]
    exact walkProd_congr (fun j hj => (ht j (by omega)).2)
  -- `|P| = α β |N|`
  have hcardP : Nat.card P = (α * β) * Nat.card N := by
    have i1 : M.index = (Subgroup.zpowers a).index :=
      Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)
    have i2 : (Subgroup.zpowers a).index * β = Nat.card (P ⧸ N) := by
      rw [hβdef, ← Nat.card_zpowers]
      exact Subgroup.index_mul_card _
    have i3 : N.index * Nat.card N = Nat.card P := Subgroup.index_mul_card N
    have i4 : M.index * Nat.card M = Nat.card P := Subgroup.index_mul_card M
    have hMpos : 0 < Nat.card M := Nat.card_pos
    have hαM : α = M.index := Nat.eq_of_mul_eq_mul_right hMpos (by rw [← hcardα, i4])
    calc Nat.card P = N.index * Nat.card N := i3.symm
      _ = ((Subgroup.zpowers a).index * β) * Nat.card N := by rw [i2]; rfl
      _ = (α * β) * Nat.card N := by rw [hαM, i1]
  refine hasHamiltonianCycle_of_snake hp2 hP S x hx N M hNc hxN hNM hP'N E (Or.inl hE) heM t
    hα hβ2 hcardP hR (fun j hj => (ht j hj).1) ?_ ?_
  · intro i j hi hj hmem
    rw [hfst i (by omega), hfst j (by omega)] at hmem
    exact hdist i j hi hj hmem
  · intro u hu
    rw [hfst (α - 1) le_rfl] at hu
    have huK : u ∉ K := by
      intro h
      apply hend
      have h1 := K.mul_mem (K.inv_mem (hMK hu)) h
      rwa [mul_inv_rev, inv_inv, inv_mul_cancel_right] at h1
    set H := Subgroup.closure ({x, (u * E.1 ^ (β - 1)) * x * (u * E.1 ^ (β - 1))⁻¹,
      u * x * u⁻¹} : Set P) with hHdef
    have hxH : x ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
    have hvH : (u * E.1 ^ (β - 1)) * x * (u * E.1 ^ (β - 1))⁻¹ ∈ H :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have huH : u * x * u⁻¹ ∈ H :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    have hcm : ∀ g : P, g * x * g⁻¹ ∈ H → ⁅g, x⁆ ∈ H := by
      intro g hg
      rw [commutatorElement_def]
      exact H.mul_mem hg (H.inv_mem hxH)
    have hcZ : ⁅E.1, x⁆ ∈ Subgroup.center P := hWZ hEW
    have hval : ⁅u * E.1 ^ (β - 1), x⁆ = ⁅E.1, x⁆ ^ (β - 1) * ⁅u, x⁆ := by
      have hcZ' : ⁅E.1 ^ (β - 1), x⁆ ∈ Subgroup.center P := by
        rw [commutatorElement_pow_of_central E.1 x hcZ]
        exact Subgroup.pow_mem _ hcZ _
      rw [commutatorElement_mul_of_central u _ x hcZ', commutatorElement_pow_of_central E.1 x hcZ]
    have hcpow : ⁅E.1, x⁆ ^ (β - 1) ∈ H := by
      have h1 := H.mul_mem (hcm _ hvH) (H.inv_mem (hcm _ huH))
      rwa [hval, mul_inv_cancel_right] at h1
    have hcpW : ⁅E.1, x⁆ ^ (β - 1) ∈ W := W.pow_mem hEW _
    have hcp1 : ⁅E.1, x⁆ ^ (β - 1) ≠ 1 := by
      intro h
      apply hE1
      have hcp : ⁅E.1, x⁆ ^ p = 1 := by
        have h3 := pow_card_eq_one' (G := W) (x := ⟨⁅E.1, x⁆, hEW⟩)
        rw [hWcard] at h3
        have h4 := congrArg Subtype.val h3
        simpa using h4
      obtain ⟨m, hm⟩ := hpβ
      have h2 : ⁅E.1, x⁆ ^ β = 1 := by rw [hm, pow_mul, hcp, one_pow]
      have hβeq : β = β - 1 + 1 := by omega
      rw [hβeq, pow_succ, h, one_mul] at h2
      exact h2
    have hWH : W ≤ H := by
      refine le_trans (le_of_eq (zpowers_eq_of_card_prime hp hWcard hcpW hcp1).symm) ?_
      exact (Subgroup.zpowers_le).2 hcpow
    have hP'H : commutator P ≤ H := by
      have hJ : commutator P ⊓ H = commutator P :=
        eq_of_card_prime_sq hp (N := W) (le_inf hWP' hWH) inf_le_left hWcard hcard
          (u := ⁅u, x⁆) (Subgroup.mem_inf.2 ⟨hcP' u x, hcm _ huH⟩)
          (fun h => huK ((hmemK u).2 h))
      rw [← hJ]
      exact inf_le_right
    exact hNle H hxH hP'H

end CayleyPGroupTimesTwo
