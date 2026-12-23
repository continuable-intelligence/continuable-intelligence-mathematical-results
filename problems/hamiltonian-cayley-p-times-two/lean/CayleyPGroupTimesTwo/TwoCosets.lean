import CayleyPGroupTimesTwo.Merge
import CayleyPGroupTimesTwo.MixedRotation

set_option autoImplicit false

/-!
# Two cosets of `P × ℤ₂` merged along one commuting label

Setting: `N ≤ Z(P)` of odd prime order `p`, the quotient map
`φ: P × ℤ₂ → (P / N) × ℤ₂`, an odd label `a = (a₁, ζ) ∈ S`, and a set `T` of first coordinates
of even labels (`(t, 1) ∈ S`) with `s₁ ∈ T`, `⟨T⟩N = P`, `⟨T \ {s₁}⟩N ≠ P` and
`[a₁, s₁] ∈ N \ {1}`.

Proof (the connected sums of Ghaderpour-Morris, arXiv:1111.6216v1 Lemma 5.2, in the form of
`Merge.lean`): Witte's theorem (`main_pgroup`) on `P / N` gives a Hamiltonian cycle of
`Cay(P / N; T)`; it leaves the proper subgroup `⟨T \ {s₁}⟩N / N`, so one of its labels is
`s₁^{±1}`; a rotation (and a reversal) gives a cycle `U` of `P / N` with first label `s₁`, and
the reversal `V` of its rotation by one has first label `s₁⁻¹`. Coset `0` carries `U`, coset `1`
carries `V`; the merges along the squares `(a, s)` and `(a⁻¹, s)` (`s = (s₁, 1)`) have the same
product `(Π U)(Π V)` and the square values `c = [a, s]` and `c⁻¹` (`square_value_inv`), so the
switch law `hasHamiltonianCycle_of_merge_pair` lifts one of them. No induction hypothesis is used.

* `IsQuotCycle F L t n`: an `n`-periodic word with labels in `L ∪ L⁻¹` whose prefix products
  are a Hamiltonian cycle of the image of `F` on one period; `IsQuotCycle.rot` (rotation),
  `revWord`, `walkProd_revWord`, `IsQuotCycle.rev` (reversal), `IsQuotCycle.revWord_rot_zero`
  (first label of the reversed rotation);
* `hasHamiltonianCycle_of_two_cosets`.

Uniform in all groups and lengths; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

open scoped commutatorElement

section QuotCycle

variable {G : Type} [Group G]

/-- An `n`-periodic label word (labels in `L ∪ L⁻¹`) whose prefix products, read through `F`,
are a Hamiltonian cycle of the image on one period. -/
structure IsQuotCycle {Q : Type} [Group Q] (F : G →* Q) (L : Set G) (t : ℕ → G) (n : ℕ) :
    Prop where
  pos : 0 < n
  per : ∀ j, t (j + n) = t j
  mem : ∀ j, t j ∈ L ∨ (t j)⁻¹ ∈ L
  close : F (walkProd t n) = 1
  inj : ∀ j j', j < n → j' < n → F (walkProd t j) = F (walkProd t j') → j = j'

/-- The reversed word: `revWord t n j = (t (n - 1 - j mod n))⁻¹`. -/
def revWord (t : ℕ → G) (n : ℕ) (j : ℕ) : G := (t (n - 1 - j % n))⁻¹

/-- Prefix products of the reversed word:
`(Π t) · walkProd (revWord t n) j = walkProd t (n - j)`. -/
theorem walkProd_revWord (t : ℕ → G) (n : ℕ) :
    ∀ j, j ≤ n → walkProd t n * walkProd (revWord t n) j = walkProd t (n - j) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [walkProd_succ, ← mul_assoc, ih (by omega)]
    unfold revWord
    rw [Nat.mod_eq_of_lt (by omega), show n - j = n - 1 - j + 1 by omega, walkProd_succ,
      mul_inv_cancel_right, show n - 1 - j = n - (j + 1) by omega]

namespace IsQuotCycle

variable {Q : Type} [Group Q] {F : G →* Q} {L : Set G} {t : ℕ → G} {n : ℕ}

/-- Rotation keeps a cycle of the quotient. -/
theorem rot (h : IsQuotCycle F L t n) (s : ℕ) : IsQuotCycle F L (fun j => t (j + s)) n where
  pos := h.pos
  per j := by
    show t (j + n + s) = t (j + s)
    rw [add_right_comm]
    exact h.per _
  mem j := h.mem _
  close := rot_close F t h.per h.close s
  inj := rot_inj F t h.per h.close h.inj s

/-- Reversal keeps a cycle of the quotient. -/
theorem rev (h : IsQuotCycle F L t n) : IsQuotCycle F L (revWord t n) n where
  pos := h.pos
  per j := by
    unfold revWord
    rw [Nat.add_mod_right]
  mem j := by
    unfold revWord
    rcases h.mem (n - 1 - j % n) with h1 | h1
    · exact Or.inr (by rwa [inv_inv])
    · exact Or.inl h1
  close := by
    have e := congrArg F (walkProd_revWord t n n le_rfl)
    rw [Nat.sub_self, walkProd_zero, map_mul, h.close, one_mul, map_one] at e
    exact e
  inj j j' hj hj' hjj := by
    have e := congrArg F (walkProd_revWord t n j hj.le)
    have e' := congrArg F (walkProd_revWord t n j' hj'.le)
    rw [map_mul, h.close, one_mul] at e e'
    rw [hjj, e'] at e
    rw [map_walkProd_mod F t h.per h.close (n - j'),
      map_walkProd_mod F t h.per h.close (n - j)] at e
    have hm := h.inj _ _ (Nat.mod_lt _ h.pos) (Nat.mod_lt _ h.pos) e
    have hmod : ∀ i, i < n → (n - i) % n = if i = 0 then 0 else n - i := by
      intro i hi
      split_ifs with h0
      · rw [h0, Nat.sub_zero, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hmod j hj, hmod j' hj'] at hm
    split_ifs at hm <;> omega

/-- The first label of the reversal of the rotation by `i + 1` is `(t i)⁻¹`. -/
theorem revWord_rot_zero (h : IsQuotCycle F L t n) (i : ℕ) :
    revWord (fun j => t (j + (i + 1))) n 0 = (t i)⁻¹ := by
  have hn := h.pos
  simp only [revWord, Nat.zero_mod, Nat.sub_zero]
  rw [show n - 1 + (i + 1) = i + n by omega, h.per]

end IsQuotCycle

end QuotCycle

/-- **(two cosets, one commuting label).** Let `p` be an odd prime, `P` a finite
`p`-group, `N ≤ Z(P)` of order `p`, `S ⊆ P × ℤ₂`, `(a₁, ζ) ∈ S`, `T` a set of first coordinates
of even labels (`(t, 1) ∈ S` for `t ∈ T`) with `s₁ ∈ T`, `⟨T⟩N = P`, `⟨T \ {s₁}⟩N ≠ P`, and
`[a₁, s₁] ∈ N \ {1}`. Then `mulCayley S` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_two_cosets {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P)
    (N : Subgroup P) (hNc : N ≤ Subgroup.center P) (hNp : Nat.card N = p)
    (S : Set (P × C2)) {a₁ s₁ : P} (ha : (a₁, zeta) ∈ S)
    (hcN : ⁅a₁, s₁⁆ ∈ N) (hc1 : ⁅a₁, s₁⁆ ≠ 1)
    (T : Set P) (hTS : ∀ t ∈ T, (t, (1 : C2)) ∈ S) (hs₁ : s₁ ∈ T)
    (hgen : Subgroup.closure T ⊔ N = ⊤) (hcut : Subgroup.closure (T \ {s₁}) ⊔ N ≠ ⊤) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  let _ : Fintype P := Fintype.ofFinite _
  have : Fact p.Prime := ⟨hp⟩
  have hNn : N.Normal := ⟨fun x hx g => by
    rw [Subgroup.mem_center_iff.1 (hNc hx) g, mul_inv_cancel_right]
    exact hx⟩
  let _ : Fintype (P ⧸ N) := Fintype.ofFinite _
  set k := Fintype.card (P ⧸ N) with hkdef
  have hFs : Function.Surjective (QuotientGroup.mk' N) := QuotientGroup.mk'_surjective N
  -- the image of `T` generates the quotient, the image of `T \ {s₁}` a proper subgroup
  have hgenA : Subgroup.closure ((QuotientGroup.mk' N) '' T) = ⊤ := by
    have h := congrArg (Subgroup.map (QuotientGroup.mk' N)) hgen
    rw [Subgroup.map_sup, MonoidHom.map_closure, QuotientGroup.map_mk'_self, sup_bot_eq,
      Subgroup.map_top_of_surjective _ hFs] at h
    exact h
  have hcutA : Subgroup.closure ((QuotientGroup.mk' N) '' (T \ {s₁})) ≠ ⊤ := by
    intro h
    apply hcut
    rw [← MonoidHom.map_closure] at h
    have h2 := congrArg (Subgroup.comap (QuotientGroup.mk' N)) h
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] at h2
    exact h2
  -- `|P / N| ≥ 3`: in a trivial quotient every subgroup is the whole group
  have hk3 : 3 ≤ k := by
    obtain ⟨m, hm⟩ := (hP.to_quotient N).exists_card_eq
    have hk : k = p ^ m := by rw [hkdef, ← Nat.card_eq_fintype_card, hm]
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · exfalso
      apply hcutA
      have hk1 : Fintype.card (P ⧸ N) ≤ 1 := by rw [← hkdef, hk, h0, pow_zero]
      have := Fintype.card_le_one_iff_subsingleton.1 hk1
      exact eq_top_iff.2 fun x _ => by rw [Subsingleton.elim x 1]; exact Subgroup.one_mem _
    · have h3 : 3 ≤ p := by have := hp.two_le; omega
      rw [hk]
      calc 3 ≤ p := h3
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hpos
  -- Witte's theorem on the quotient
  obtain ⟨w, hw⟩ : ∃ w : ℕ → P ⧸ N, IsHamWord ((QuotientGroup.mk' N) '' T) w :=
    exists_isHamWord_of_hasHamiltonianCycle (main_pgroup p hp (P ⧸ N) (hP.to_quotient N) hk3 _
      ((connected_iff_closure_eq_top _).2 hgenA))
  -- lifted labels in `T ∪ T⁻¹`
  have hlift : ∀ j, ∃ g : P, (g ∈ T ∨ g⁻¹ ∈ T) ∧ (j < k → QuotientGroup.mk' N g = w j) := by
    intro j
    by_cases hj : j < k
    · rcases hw.mem j hj with ⟨g, hg, he⟩ | ⟨g, hg, he⟩
      · exact ⟨g, Or.inl hg, fun _ => he⟩
      · exact ⟨g⁻¹, Or.inr (by rwa [inv_inv]), fun _ => by rw [map_inv, he, inv_inv]⟩
    · exact ⟨s₁, Or.inl hs₁, fun h => absurd h hj⟩
  choose l hlT hlw using hlift
  have hk0 : 0 < k := by omega
  set t : ℕ → P := fun j => l (j % k) with htdef
  have htw : ∀ j, j ≤ k → QuotientGroup.mk' N (walkProd t j) = walkProd w j := by
    intro j hj
    rw [map_walkProd]
    refine walkProd_congr fun i hi => ?_
    change QuotientGroup.mk' N (l (i % k)) = w i
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hlw i (by omega)
  have hcyc : IsQuotCycle (QuotientGroup.mk' N) T t k :=
    { pos := hk0
      per := fun j => by simp only [htdef, Nat.add_mod_right]
      mem := fun j => hlT _
      close := by rw [htw k le_rfl]; exact hw.close
      inj := fun j j' hj hj' h => hw.inj j j' hj hj' (by rwa [htw j hj.le, htw j' hj'.le] at h) }
  -- the cycle leaves `⟨T \ {s₁}⟩N / N`: one of its labels is `s₁^{±1}`
  have hcutpos : ∃ i, i < k ∧ (t i = s₁ ∨ t i = s₁⁻¹) := by
    by_contra hno
    push Not at hno
    apply hcutA
    have hK : ∀ j, j < k → t j ∈ Subgroup.closure (T \ {s₁}) := by
      intro j hj
      obtain ⟨h1, h2⟩ := hno j hj
      rcases hcyc.mem j with h | h
      · exact Subgroup.subset_closure ⟨h, h1⟩
      · have h3 : (t j)⁻¹ ∈ Subgroup.closure (T \ {s₁}) :=
          Subgroup.subset_closure ⟨h, fun he => h2 (inv_eq_iff_eq_inv.1 he)⟩
        exact inv_mem_iff.1 h3
    have hW : ∀ j, j ≤ k → walkProd t j ∈ Subgroup.closure (T \ {s₁}) := by
      intro j
      induction j with
      | zero => intro _; exact Subgroup.one_mem _
      | succ j ih =>
        intro hj
        rw [walkProd_succ]
        exact Subgroup.mul_mem _ (ih (by omega)) (hK j (by omega))
    rw [← MonoidHom.map_closure]
    apply Subgroup.eq_top_of_le_card
    have hinjf : Function.Injective (fun j : Fin k =>
        (⟨QuotientGroup.mk' N (walkProd t j), Subgroup.mem_map_of_mem _ (hW j j.2.le)⟩ :
          (Subgroup.closure (T \ {s₁})).map (QuotientGroup.mk' N))) := by
      intro j j' h
      exact Fin.ext (hcyc.inj j j' j.2 j'.2 (congrArg Subtype.val h))
    have hle := Nat.card_le_card_of_injective _ hinjf
    rw [Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin] at hle
    calc Nat.card (P ⧸ N) = k := Nat.card_eq_fintype_card
      _ ≤ _ := hle
  -- a cycle `U` with first label `s₁` and a cycle `V` with first label `s₁⁻¹`
  obtain ⟨i, -, hi⟩ := hcutpos
  obtain ⟨U, hU, hU0⟩ : ∃ U : ℕ → P, IsQuotCycle (QuotientGroup.mk' N) T U k ∧ U 0 = s₁ := by
    rcases hi with hi | hi
    · refine ⟨_, hcyc.rot i, ?_⟩
      show t (0 + i) = s₁
      rw [zero_add]
      exact hi
    · refine ⟨_, (hcyc.rot (i + 1)).rev, ?_⟩
      rw [hcyc.revWord_rot_zero i, hi, inv_inv]
  set V := revWord (fun j => U (j + (0 + 1))) k with hVdef
  have hV : IsQuotCycle (QuotientGroup.mk' N) T V k := (hU.rot (0 + 1)).rev
  have hV0 : V 0 = s₁⁻¹ := by rw [hVdef, hU.revWord_rot_zero 0, hU0]
  -- the quotient map of `P × ℤ₂`
  set φ : P × C2 →* (P ⧸ N) × C2 := MonoidHom.prodMap (QuotientGroup.mk' N) (MonoidHom.id C2)
    with hφdef
  have hφapp : ∀ x : P × C2, φ x = ((x.1 : P ⧸ N), x.2) := fun x => rfl
  have hφ : Function.Surjective φ := fun q => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective q.1
    exact ⟨(y, q.2), Prod.ext hy rfl⟩
  have hmemker : ∀ x : P × C2, x ∈ φ.ker ↔ x.1 ∈ N ∧ x.2 = 1 := by
    intro x
    rw [MonoidHom.mem_ker, Prod.ext_iff]
    exact and_congr (QuotientGroup.eq_one_iff _) Iff.rfl
  have hker : φ.ker ≤ Subgroup.center (P × C2) := by
    intro x hx
    obtain ⟨hx1, -⟩ := (hmemker x).1 hx
    rw [Subgroup.mem_center_iff]
    intro g
    exact Prod.ext (Subgroup.mem_center_iff.1 (hNc hx1) g.1) (mul_comm _ _)
  have hcardker : Nat.card φ.ker = p := by
    rw [← hNp]
    refine Nat.card_congr (Equiv.ofBijective (fun x => (⟨x.1.1, ((hmemker x).1 x.2).1⟩ : N))
      ⟨fun x y hxy => ?_, fun y => ⟨⟨(y.1, 1), (hmemker _).2 ⟨y.2, rfl⟩⟩, rfl⟩⟩)
    have h1 := congrArg Subtype.val hxy
    exact Subtype.ext (Prod.ext h1 (((hmemker x).1 x.2).2.trans ((hmemker y).1 y.2).2.symm))
  -- words in the coset `1`
  have hpair : ∀ (X : ℕ → P) (j : ℕ),
      walkProd (fun i => (X i, (1 : C2))) j = (walkProd X j, (1 : C2)) := by
    intro X j
    induction j with
    | zero => rfl
    | succ j ih => rw [walkProd_succ, ih, walkProd_succ, Prod.mk_mul_mk, mul_one]
  have hvs : ((V 0, (1 : C2)))⁻¹ = ((s₁, (1 : C2)) : P × C2) := by
    rw [hV0, Prod.inv_mk, inv_inv, inv_one]
  have hus : ((U 0, (1 : C2)) : P × C2) = (s₁, (1 : C2)) := by rw [hU0]
  -- the square value `c = [a, s]`
  set c : P × C2 := (a₁, zeta) * (s₁, (1 : C2)) * (a₁, zeta)⁻¹ * ((s₁, (1 : C2)))⁻¹ with hcdef
  have hcG : c = (⁅a₁, s₁⁆, (1 : C2)) := by
    rw [hcdef, commutatorElement_def]
    refine Prod.ext rfl ?_
    change zeta * 1 * zeta⁻¹ * (1 : C2)⁻¹ = 1
    rw [mul_one, inv_one, mul_one, mul_inv_cancel]
  have hcker : φ c = 1 := by
    rw [hcG, hφapp]
    exact Prod.ext ((QuotientGroup.eq_one_iff _).2 hcN) rfl
  have hccen : c ∈ Subgroup.center (P × C2) := hker (MonoidHom.mem_ker.2 hcker)
  have hc1G : c ≠ 1 := by
    rw [hcG]
    intro h
    exact hc1 (congrArg Prod.fst h)
  have hc' : (a₁, zeta)⁻¹ * (s₁, (1 : C2)) * (a₁, zeta) * ((s₁, (1 : C2)))⁻¹ = c⁻¹ :=
    square_value_inv (a := ((a₁, zeta) : P × C2)) (s := (s₁, (1 : C2))) hccen
  have hc'ker : φ ((a₁, zeta)⁻¹ * (s₁, (1 : C2)) * (a₁, zeta) * ((s₁, (1 : C2)))⁻¹) = 1 := by
    rw [hc', map_inv, hcker, inv_one]
  -- one connected sum for each label `a'` of the coset `1`
  have hmerge : ∀ a' b' : P × C2, (a' ∈ S ∨ a'⁻¹ ∈ S) → (b' ∈ S ∨ b'⁻¹ ∈ S) →
      a'.2 = zeta → φ (a' * (s₁, (1 : C2)) * b' * ((s₁, (1 : C2)))⁻¹) = 1 →
      IsMerge φ S (fun i => (U i, (1 : C2))) (fun i => (V i, (1 : C2))) k k a' b' := by
    intro a' b' ha' hb' ha'2 hsq
    have hlab : ∀ (X : ℕ → P), IsQuotCycle (QuotientGroup.mk' N) T X k →
        ∀ i, ((X i, (1 : C2)) : P × C2) ∈ S ∨ ((X i, (1 : C2)))⁻¹ ∈ S := by
      intro X hX i
      rcases hX.mem i with h | h
      · exact Or.inl (hTS _ h)
      · refine Or.inr ?_
        rw [Prod.inv_mk, inv_one]
        exact hTS _ h
    have hcl : ∀ (X : ℕ → P), IsQuotCycle (QuotientGroup.mk' N) T X k →
        φ (walkProd (fun i => (X i, (1 : C2))) k) = 1 := by
      intro X hX
      rw [hpair, hφapp]
      exact Prod.ext hX.close rfl
    have hin : ∀ (X : ℕ → P), IsQuotCycle (QuotientGroup.mk' N) T X k →
        ∀ i j, i < k → j < k → φ (walkProd (fun i => (X i, (1 : C2))) i) =
          φ (walkProd (fun i => (X i, (1 : C2))) j) → i = j := by
      intro X hX i j hi hj h
      rw [hpair, hpair, hφapp, hφapp] at h
      exact hX.inj i j hi hj (congrArg Prod.fst h)
    exact
      { hm := hk0
        hn := hk0
        umem := fun i _ => hlab U hU i
        vmem := fun i _ => hlab V hV i
        amem := ha'
        bmem := hb'
        uclose := hcl U hU
        vclose := hcl V hV
        uinj := hin U hU
        vinj := hin V hV
        disj := fun i j _ _ h => by
          have h2 := congrArg Prod.snd h
          rw [hpair, hpair, hφapp, hφapp] at h2
          change (1 : C2) = a'.2 * ((V 0, (1 : C2)))⁻¹.2 * 1 at h2
          rw [ha'2, Prod.snd_inv, inv_one, mul_one, mul_one] at h2
          exact zeta_ne_one h2.symm
        sq := by
          change φ (a' * ((V 0, (1 : C2)))⁻¹ * b' * ((U 0, (1 : C2)))⁻¹) = 1
          rw [hvs, hus]
          exact hsq }
  have hzinv : (((a₁, zeta) : P × C2)⁻¹).2 = zeta := by
    rw [Prod.snd_inv]
    exact inv_eq_of_mul_eq_one_right zeta_mul_zeta
  have hM := hmerge (a₁, zeta) (a₁, zeta)⁻¹ (Or.inl ha) (Or.inr (by rw [inv_inv]; exact ha)) rfl
    hcker
  have hM' := hmerge (a₁, zeta)⁻¹ (a₁, zeta) (Or.inr (by rw [inv_inv]; exact ha)) (Or.inl ha)
    hzinv hc'ker
  have hcardQ : Fintype.card ((P ⧸ N) × C2) = k + k := by rw [card_prod_C2]; omega
  have h3 : 3 ≤ Fintype.card (P × C2) := by
    have := Fintype.card_le_of_surjective _ hFs
    rw [card_prod_C2]
    omega
  refine hasHamiltonianCycle_of_merge_pair hφ hker (by rw [hcardker]; exact hp)
    (by rw [hcardker]; exact hp2) hM hM' hcardQ hcardQ rfl ?_ ?_ h3
  · change (a₁, zeta)⁻¹ * ((V 0, (1 : C2)))⁻¹ * (a₁, zeta) * ((U 0, (1 : C2)))⁻¹ =
      ((a₁, zeta) * ((V 0, (1 : C2)))⁻¹ * (a₁, zeta)⁻¹ * ((U 0, (1 : C2)))⁻¹)⁻¹
    rw [hvs, hus]
    exact hc'
  · change (a₁, zeta) * ((V 0, (1 : C2)))⁻¹ * (a₁, zeta)⁻¹ * ((U 0, (1 : C2)))⁻¹ ≠ 1
    rw [hvs, hus]
    exact hc1G

end CayleyPGroupTimesTwo
