import CayleyPGroupTimesTwo.RungSnakeLabel
import CayleyPGroupTimesTwo.RungValues

set_option autoImplicit false

/-!
# A U-turn at any junction of the snake

`hasHamiltonianCycle_of_snake_rows` (file `RungSnake.lean`) takes its U-turn at the last junction
of the snake path of `P / N`. `hasHamiltonianCycle_of_snake_at` takes it at the junction after
any row `q` with `q + 2 ≤ α` whose next row is read by the inverse label: the four crossing edges of
`hasHamiltonianCycle_of_uturn` (file `RungUTurn.lean`) sit at `1`, at the end of the last row, at
the end of row `q` and at the entry of row `q + 1`.

`hasHamiltonianCycle_of_snake_centralizing`: at the case
`|P'| = p²`, `P'` not central (`x ∈ C_P(P')`, some `⁅h, x⁆ ∉ γ₃`), a label `E` with
`⁅E.1, x⁆ = 1` outside `N = ⟨{x} ∪ P'⟩^P` gives a Hamiltonian cycle. The rows are read by `E`
and `E⁻¹` alternately along a path of `P / M`, `M = ⟨E.1⟩ N ≤ C_P(x)`, that ends outside `C_P(x)`
(`exists_path_of_quotient`). The value `⁅g, x⁆` depends only on the vertex of `P / M` over
`g`; the last value `c_l` is not `1`. Either every value lies in `⟨c_l⟩`, and then
`P' = ⟨⁅g, x⁆: g⟩ ≤ ⟨c_l⟩` (`closure_commutatorElement_eq_of_rung`, file `RungValues.lean`), or
some vertex `q ≤ α - 2` has its value outside `⟨c_l⟩`; the U-turn after row `q` then puts two
independent values into the reach. In both cases the reach contains `x` and `P'`, hence `N`.
No hypothesis on a Hamiltonian path of `P / M` beyond its existence (the obstruction,
collinear values at the last edge, does not arise), no multi-U-turn cycle. Uniform in `p` and
`P`; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph
open scoped commutatorElement

/-- **Snake with a U-turn at the junction after row `q`.** The hypotheses of
`hasHamiltonianCycle_of_snake_rows`, with the rows `q` and `q + 1` (`q + 2 ≤ α`) read by mutually
inverse labels. If for all `u`, `v`, `w` over the vertices `q`, `q + 1`, `α - 1` of the path of
`P / M` the element `x` and its conjugates by `w (R (α - 1)).1 ^ (β - 1)`, `u (R q).1 ^ (β - 1)` and
`v` generate a subgroup containing `N`, then `mulCayley S` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_snake_at {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P) (S : Set (P × C2)) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (N M : Subgroup P) [hNn : N.Normal] [hMn : M.Normal]
    (hNc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (hxN : x ∈ N) (hNM : N ≤ M)
    (hP'N : commutator P ≤ N) (R F : ℕ → P × C2) {α β : ℕ} (hα : 2 ≤ α) (hβ : 2 ≤ β)
    (hcard : Nat.card P = (α * β) * Nat.card N)
    (hRS : ∀ q, R q ∈ S ∨ (R q)⁻¹ ∈ S) (hRM : ∀ q, (R q).1 ∈ M)
    (hR : ∀ q r r', r < β → r' < β → (R q).1 ^ r * ((R q).1 ^ r')⁻¹ ∈ N → r = r')
    {q : ℕ} (hq : q + 2 ≤ α) (hturn : R (q + 1) = (R q)⁻¹)
    (hF : ∀ j, j + 1 < α → F j ∈ S ∨ (F j)⁻¹ ∈ S)
    (hFd : ∀ i j, i < α → j < α → (walkProd F i).1 * ((walkProd F j).1)⁻¹ ∈ M → i = j)
    (hgen : ∀ u v w : P, u * ((walkProd F q).1)⁻¹ ∈ M →
      v * ((walkProd F (q + 1)).1)⁻¹ ∈ M → w * ((walkProd F (α - 1)).1)⁻¹ ∈ M →
      N ≤ Subgroup.closure {x,
        (w * (R (α - 1)).1 ^ (β - 1)) * x * (w * (R (α - 1)).1 ^ (β - 1))⁻¹,
        (u * (R q).1 ^ (β - 1)) * x * (u * (R q).1 ^ (β - 1))⁻¹, v * x * v⁻¹}) :
    HasHamiltonianCycle (mulCayley S) := by
  have hβ1 : 1 ≤ β := by omega
  have hcomm : ∀ A B : P × C2, (A * B * A⁻¹ * B⁻¹).1 ∈ N := by
    intro A B
    apply hP'N
    have h : (A * B * A⁻¹ * B⁻¹).1 = ⁅A.1, B.1⁆ := by
      simp only [Prod.fst_mul, Prod.fst_inv, commutatorElement_def]
    rw [h, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hqβ : (q + 1) * β = q * β + β := by ring
  have hαβ : (q + 2) * β ≤ α * β := Nat.mul_le_mul_right _ hq
  have hq2 : (q + 2) * β = q * β + β + β := by ring
  have hlast : α * β - 1 = (α - 1) * β + (β - 1) := by
    obtain ⟨c, rfl⟩ : ∃ c, α = c + 1 := ⟨α - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
    omega
  have hturn2 : q * β + (β - 2) + 2 = (q + 1) * β + 0 := by rw [hqβ]; omega
  have hturn1 : q * β + (β - 2) + 1 = q * β + (β - 1) := by omega
  refine hasHamiltonianCycle_of_uturn hp2 hP S x hx N hNn hNc hxN hcard (rowSnakeWord R F β)
    ?_ ?_ (i := q * β + (β - 2)) (by omega) ?_ (hcomm _ _) ?_
  · intro j hj
    have hβ0 : 0 < β := by omega
    obtain ⟨q', r, rfl, hr⟩ : ∃ q' r, j = q' * β + r ∧ r < β :=
      ⟨j / β, j % β, (Nat.div_add_mod' j β).symm, Nat.mod_lt _ hβ0⟩
    by_cases hrr : r + 1 < β
    · rw [rowSnakeWord_row R F hrr]
      exact hRS q'
    · have hr1 : r = β - 1 := by omega
      subst hr1
      rw [rowSnakeWord_join R F hβ1]
      apply hF
      have h1 : (q' + 1) * β < α * β := by
        have : (q' + 1) * β = q' * β + (β - 1) + 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
        omega
      exact Nat.lt_of_mul_lt_mul_right h1
  · intro i j hi hj hmem
    exact rowSnake_dist N M hNM R F hβ1 hRM hR hFd i j hi hj hmem
  · rw [hturn2, rowSnakeWord_row R F (q := q + 1) (show 0 + 1 < β by omega),
      rowSnakeWord_row R F (q := q) (show β - 2 + 1 < β by omega), hturn]
  · have hu := rowSnake_mem_coset M R F hβ1 hRM q
    have hv := rowSnake_mem_coset M R F hβ1 hRM (q + 1)
    have hw := rowSnake_mem_coset M R F hβ1 hRM (α - 1)
    refine (hgen _ _ _ hu hv hw).trans (Subgroup.closure_mono ?_)
    rw [hlast, hturn1, hturn2, Nat.add_zero,
      rowSnake_walkProd_row R F (α - 1) (β - 1) (by omega),
      rowSnake_walkProd_row R F q (β - 1) (by omega)]
    simp only [Prod.fst_mul, Prod.pow_fst]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    rcases hz with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- **Off-central label with a commuting label.** Let `p` be an odd prime and `P` a finite `p`-group
with `|P'| = p²`
and `P'` not central, `S` connected, `(x, ζ) ∈ S` with `x ∈ C_P(P')` and some `⁅h, x⁆ ∉ γ₃`.
If some label `E ∈ S` commutes with `x` and lies outside the normal closure `N` of
`{x} ∪ P'`, then `mulCayley S` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_snake_centralizing {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {P : Type} [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P)
    (hcard : Nat.card (commutator P) = p ^ 2) (hnc : ¬ commutator P ≤ Subgroup.center P)
    (S : Set (P × C2)) (hconn : (mulCayley S).Connected) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S)
    (hxC : x ∈ Subgroup.centralizer (commutator P : Set P))
    (hxW : ∃ h : P, ⁅h, x⁆ ∉ ⁅commutator P, (⊤ : Subgroup P)⁆)
    (E : P × C2) (hE : E ∈ S) (hEx : ⁅E.1, x⁆ = 1)
    (heN : E.1 ∉ Subgroup.normalClosure (insert x (commutator P : Set P))) :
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
  -- `K = C_P(x) = {g : ⁅g, x⁆ = 1}`
  set K := Subgroup.centralizer ({x} : Set P) with hKdef
  have hmemK : ∀ g : P, g ∈ K ↔ ⁅g, x⁆ = 1 := fun g => by
    rw [Subgroup.mem_centralizer_iff, commutatorElement_eq_one_iff_mul_comm]
    simp only [Set.mem_singleton_iff, forall_eq]
    exact eq_comm
  have hKtop : K ≠ ⊤ := by
    obtain ⟨h, hh⟩ := hxW
    intro hK
    apply hh
    rw [(hmemK h).1 (hK ▸ Subgroup.mem_top h)]
    exact W.one_mem
  have hNK : N ≤ K := by
    refine hNle K ?_ ?_
    · rw [hmemK, commutatorElement_self]
    · intro c hc
      rw [hmemK, commutatorElement_eq_one_iff_mul_comm.2 (hxC' c hc)]
  have heK : E.1 ∈ K := (hmemK E.1).2 hEx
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
  -- the rows: `E` and `E⁻¹` alternately
  set R : ℕ → P × C2 := fun q => if q % 2 = 0 then E else E⁻¹ with hRdef
  have hRS : ∀ q, R q ∈ S ∨ (R q)⁻¹ ∈ S := by
    intro q
    simp only [hRdef]
    split_ifs
    · exact Or.inl hE
    · exact Or.inr (by rwa [inv_inv])
  have hRM : ∀ q, (R q).1 ∈ M := by
    intro q
    simp only [hRdef]
    split_ifs
    · exact heM
    · rw [Prod.fst_inv]
      exact M.inv_mem heM
  have hRR : ∀ q r r', r < β → r' < β → (R q).1 ^ r * ((R q).1 ^ r')⁻¹ ∈ N → r = r' := by
    intro q r r' hr hr' h
    simp only [hRdef] at h
    split_ifs at h
    · exact hR r r' hr hr' h
    · rw [Prod.fst_inv, inv_pow, inv_pow, inv_inv] at h
      have hc : (E.1 ^ r)⁻¹ * E.1 ^ r' = E.1 ^ r' * (E.1 ^ r)⁻¹ :=
        ((Commute.refl E.1).pow_pow r r').inv_left.eq
      rw [hc] at h
      exact (hR r' r hr' hr h).symm
  have hturn : ∀ q, R (q + 1) = (R q)⁻¹ := by
    intro q
    change (if (q + 1) % 2 = 0 then E else E⁻¹) = (if q % 2 = 0 then E else E⁻¹)⁻¹
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · have h1 : (q + 1) % 2 = 1 := Nat.succ_mod_two_eq_one_iff.2 h
      rw [if_pos h, if_neg (by rw [h1]; exact Nat.one_ne_zero)]
    · have h1 : (q + 1) % 2 = 0 := Nat.succ_mod_two_eq_zero_iff.2 h
      rw [if_pos h1, if_neg (by rw [h]; exact Nat.one_ne_zero), inv_inv]
  -- the values `⁅g, x⁆` depend only on the vertex of the path of `P / M`
  have hcomm_mul : ∀ a b : P, ⁅a * b, x⁆ = a * ⁅b, x⁆ * a⁻¹ * ⁅a, x⁆ := by
    intro a b
    simp only [commutatorElement_def]
    group
  have hval : ∀ j g, g * (walkProd y j)⁻¹ ∈ M → ⁅g, x⁆ = ⁅walkProd y j, x⁆ := by
    intro j g hg
    have hm : (walkProd y j)⁻¹ * g ∈ M := by
      have h1 := hMn.conj_mem _ hg (walkProd y j)⁻¹
      rwa [show (walkProd y j)⁻¹ * (g * (walkProd y j)⁻¹) * (walkProd y j)⁻¹⁻¹ =
        (walkProd y j)⁻¹ * g by group] at h1
    have e : g = walkProd y j * ((walkProd y j)⁻¹ * g) := by group
    rw [e, hcomm_mul, (hmemK _).1 (hMK hm)]
    group
  have hrow : ∀ j g, g * (walkProd y j)⁻¹ ∈ M → ∀ m ∈ M, (g * m) * (walkProd y j)⁻¹ ∈ M := by
    intro j g hg m hm
    have e : (g * m) * (walkProd y j)⁻¹ =
        (g * m * g⁻¹) * (g * (walkProd y j)⁻¹) := by group
    rw [e]
    exact M.mul_mem (hMn.conj_mem _ hm _) hg
  -- every element lies over a vertex of the path of `P / M`
  have hαM : α = M.index := by
    have i4 : M.index * Nat.card M = Nat.card P := Subgroup.index_mul_card M
    have hMpos : 0 < Nat.card M := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_right hMpos (by rw [← hcardα, i4])
  have hcover : ∀ g : P, ∃ j, j < α ∧ g * (walkProd y j)⁻¹ ∈ M := by
    let f : Fin α → P ⧸ M := fun j => ((walkProd y j : P) : P ⧸ M)
    have hinj : Function.Injective f := by
      intro i j hij
      have h1 : (walkProd y i)⁻¹ * walkProd y j ∈ M := QuotientGroup.eq.1 hij
      have h2 : walkProd y i * (walkProd y j)⁻¹ ∈ M := by
        have h3 := M.inv_mem (hMn.conj_mem _ h1 (walkProd y i))
        rwa [show (walkProd y i * ((walkProd y i)⁻¹ * walkProd y j) * (walkProd y i)⁻¹)⁻¹ =
          walkProd y i * (walkProd y j)⁻¹ by group] at h3
      exact Fin.ext (hdist i j i.2 j.2 h2)
    have hbij : Function.Bijective f := by
      refine hinj.bijective_of_nat_card_le ?_
      have e : Nat.card (Fin α) = Nat.card (P ⧸ M) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fin, hαM]
        rfl
      exact e.ge
    intro g
    obtain ⟨j, hj⟩ := hbij.2 (g : P ⧸ M)
    refine ⟨j, j.2, ?_⟩
    have h1 : (walkProd y j)⁻¹ * g ∈ M := QuotientGroup.eq.1 hj
    have h3 := hMn.conj_mem _ h1 (walkProd y j)
    rwa [show walkProd y j * ((walkProd y j)⁻¹ * g) * (walkProd y j)⁻¹ =
      g * (walkProd y j)⁻¹ by group] at h3
  -- the last value is not trivial
  set cl : P := ⁅walkProd y (α - 1), x⁆ with hcldef
  have hcl1 : cl ≠ 1 := fun h => hend ((hmemK _).2 h)
  -- the junction of the U-turn
  obtain ⟨q, hq, hqv⟩ : ∃ q, q + 2 ≤ α ∧
      (Subgroup.closure (Set.range fun g : P => ⁅g, x⁆) ≤ Subgroup.zpowers cl ∨
        ⁅walkProd y q, x⁆ ∉ Subgroup.zpowers cl) := by
    by_cases hall : ∀ j, j < α → ⁅walkProd y j, x⁆ ∈ Subgroup.zpowers cl
    · refine ⟨0, by omega, Or.inl ((Subgroup.closure_le _).2 ?_)⟩
      rintro _ ⟨g, rfl⟩
      obtain ⟨j, hj, hgj⟩ := hcover g
      rw [SetLike.mem_coe]
      change ⁅g, x⁆ ∈ _
      rw [hval j g hgj]
      exact hall j hj
    · push Not at hall
      obtain ⟨j, hj, hjv⟩ := hall
      have hjl : j ≠ α - 1 := by
        rintro rfl
        exact hjv (Subgroup.mem_zpowers cl)
      exact ⟨j, by omega, Or.inr hjv⟩
  refine hasHamiltonianCycle_of_snake_at hp2 hP S x hx N M hNc hxN hNM hP'N R t hα hβ2 hcardP hRS
    hRM hRR hq (hturn q) (fun j hj => (ht j hj).1) ?_ ?_
  · intro i j hi hj hmem
    rw [hfst i (by omega), hfst j (by omega)] at hmem
    exact hdist i j hi hj hmem
  · intro u v w hu hv hw
    rw [hfst q (by omega)] at hu
    rw [hfst (α - 1) le_rfl] at hw
    set H := Subgroup.closure ({x,
        (w * (R (α - 1)).1 ^ (β - 1)) * x * (w * (R (α - 1)).1 ^ (β - 1))⁻¹,
        (u * (R q).1 ^ (β - 1)) * x * (u * (R q).1 ^ (β - 1))⁻¹, v * x * v⁻¹} : Set P)
      with hHdef
    have hxH : x ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
    have hwH : (w * (R (α - 1)).1 ^ (β - 1)) * x * (w * (R (α - 1)).1 ^ (β - 1))⁻¹ ∈ H :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have huH : (u * (R q).1 ^ (β - 1)) * x * (u * (R q).1 ^ (β - 1))⁻¹ ∈ H :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert _ _)))
    have hcm : ∀ g : P, g * x * g⁻¹ ∈ H → ⁅g, x⁆ ∈ H := by
      intro g hg
      rw [commutatorElement_def]
      exact H.mul_mem hg (H.inv_mem hxH)
    have hclH : cl ∈ H := by
      have h1 := hcm _ hwH
      rwa [hval (α - 1) _ (hrow _ _ hw _ (M.pow_mem (hRM _) _))] at h1
    have hcqH : ⁅walkProd y q, x⁆ ∈ H := by
      have h1 := hcm _ huH
      rwa [hval q _ (hrow _ _ hu _ (M.pow_mem (hRM _) _))] at h1
    have hP'H : commutator P ≤ H := by
      rcases hqv with hle | hnot
      · rw [← closure_commutatorElement_eq_of_rung hp hP hcard hnc x hxW]
        exact hle.trans ((Subgroup.zpowers_le).2 hclH)
      · have hJ : commutator P ⊓ H = commutator P := by
          rcases card_eq_one_or_prime_or_eq hp (inf_le_left : commutator P ⊓ H ≤ commutator P)
            hcard with h1 | h1 | h1
          · rw [Subgroup.card_eq_one] at h1
            exact absurd (Subgroup.mem_bot.1 (h1 ▸ Subgroup.mem_inf.2 ⟨hcP' _ x, hclH⟩)) hcl1
          · have hz := zpowers_eq_of_card_prime hp h1 (Subgroup.mem_inf.2 ⟨hcP' _ x, hclH⟩) hcl1
            exact absurd (hz ▸ Subgroup.mem_inf.2 ⟨hcP' _ x, hcqH⟩) hnot
          · exact h1
        rw [← hJ]
        exact inf_le_right
    exact hNle H hxH hP'H

end CayleyPGroupTimesTwo
