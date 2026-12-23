import CayleyPGroupTimesTwo.TwoCosets

set_option autoImplicit false

/-!
# ⁺: two cosets of `P × ℤ₂` merged along a square with any two odd labels

Setting: `N ≤ Z(P)` of prime order `p`, the quotient map
`quotProd N : P × ℤ₂ → (P / N) × ℤ₂`, and a set `T` of first coordinates of even labels
(`(t, 1) ∈ S` for `t ∈ T`) with `⟨T⟩N = P`. A Hamiltonian cycle `U` of `Cay(P / N; T)` is laid
in the coset `0`, a Hamiltonian cycle `V` in the coset `1`, and the two are joined along a
square with two odd labels `a`, `b` (second coordinate `ζ`) and the first labels `U 0`,
`V 0`: the connected sum of Ghaderpour-Morris (arXiv:1111.6216v1, Lemma 5.2), in the form of
`Merge.lean`. The square value is `c = a₁ (V 0)⁻¹ b₁ (U 0)⁻¹ ∈ N` (first coordinates).

Two switch laws, both without a parity condition on `|N|`:

* `hasHamiltonianCycle_of_merge_ne`: two connected sums of the same pair of cycles with values
  `c ≠ c'` have voltages `π c`, `π c'`, so one is `≠ 1` and lifts;
* `hasHamiltonianCycle_of_merge_trivial`: when `(Π u)(Π v) = 1` one value `c ≠ 1` suffices.
  This is the case `V` = the reversal of a rotation of `U` (`IsQuotCycle.exists_rev_partner`:
  the product of the reversal is the inverse, a rotation keeps a central product).

Core theorems on two given cycles of the quotient:

* `hasHamiltonianCycle_of_quotCycle_pair` (values `c ≠ c'`, any `U`, `V`);
* `hasHamiltonianCycle_of_quotCycle_rev` (one value `c = a₁ (U j) b₁ (U 0)⁻¹ ≠ 1`, `V` the
  reversal of `U` rotated by `j + 1`).

Intrinsic forms (Witte's theorem `main_pgroup` on `P / N` gives `U`; a cut
`⟨T \ {σ}⟩N ≠ P` forces a label `σ^{±1}` on every Hamiltonian cycle of `P / N`,
`IsQuotCycle.exists_label_of_ne_top`):

* `hasHamiltonianCycle_of_cut_square`: one cut label `σ ∈ T` and odd labels `a`, `b` with
  `a₁ σ b₁ σ⁻¹ ∈ N \ {1}`;
* `hasHamiltonianCycle_of_two_cosets_plus` (⁺ of the proof): two cut labels
  `σ, τ ∈ T` and odd labels `a, b, a', b'` with `c = a₁ τ b₁ σ⁻¹ ∈ N`,
  `c' = a'₁ τ b'₁ σ⁻¹ ∈ N`, `c ≠ c'`.

No induction hypothesis is used. Uniform in all groups and lengths; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section Switch

variable {G : Type} [Group G]

/-- **Switch law with distinct values.** Two connected sums in `Q = G / ker φ` with the same
product `(Π u)(Π v)` of the merged cycles and distinct square values `c ≠ c'`, `ker φ` central
of prime order: the voltages `π c` and `π c'` are not both `1`, so one of the merged cycles
lifts to a Hamiltonian cycle of `mulCayley S` on `G`. -/
theorem hasHamiltonianCycle_of_merge_ne {Q : Type} [Group Q] [Fintype G] [Fintype Q]
    [DecidableEq G] {φ : G →* Q} (hφ : Function.Surjective φ)
    (hker : φ.ker ≤ Subgroup.center G) (hp : (Nat.card φ.ker).Prime) {S : Set G}
    {u v u' v' : ℕ → G} {m n m' n' : ℕ} {a b a' b' : G}
    (h : IsMerge φ S u v m n a b) (h' : IsMerge φ S u' v' m' n' a' b')
    (hcard : Fintype.card Q = n + m) (hcard' : Fintype.card Q = n' + m')
    (hπ : walkProd u' m' * walkProd v' n' = walkProd u m * walkProd v n)
    (hne : a' * (v' 0)⁻¹ * b' * (u' 0)⁻¹ ≠ a * (v 0)⁻¹ * b * (u 0)⁻¹)
    (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) := by
  by_cases hW : walkProd (mergeWord a b u v m n) (n + m) = 1
  · refine hasHamiltonianCycle_of_merge hφ h' hcard' hp ?_ h3
    rw [h'.voltage_central hker, hπ]
    rw [h.voltage_central hker] at hW
    intro hW'
    exact hne (mul_left_cancel (hW'.trans hW.symm))
  · exact hasHamiltonianCycle_of_merge hφ h hcard hp hW h3

/-- **Switch law with trivial product.** A connected sum whose merged cycles have product
`(Π u)(Π v) = 1` and whose square value is `c ≠ 1` has voltage `c` and lifts. -/
theorem hasHamiltonianCycle_of_merge_trivial {Q : Type} [Group Q] [Fintype G] [Fintype Q]
    [DecidableEq G] {φ : G →* Q} (hφ : Function.Surjective φ)
    (hker : φ.ker ≤ Subgroup.center G) (hp : (Nat.card φ.ker).Prime) {S : Set G}
    {u v : ℕ → G} {m n : ℕ} {a b : G} (h : IsMerge φ S u v m n a b)
    (hcard : Fintype.card Q = n + m) (hπ : walkProd u m * walkProd v n = 1)
    (hc : a * (v 0)⁻¹ * b * (u 0)⁻¹ ≠ 1) (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) := by
  refine hasHamiltonianCycle_of_merge hφ h hcard hp ?_ h3
  rw [h.voltage_central hker, hπ, one_mul]
  exact hc

end Switch

section QuotCycle

variable {G : Type} [Group G]

namespace IsQuotCycle

variable {Q : Type} [Group Q] {F : G →* Q} {L : Set G} {t : ℕ → G} {n : ℕ}

/-- A cycle whose label at `i` is `g` or `g⁻¹` has a rotation, or a reversed rotation, whose
first label is `g`. -/
theorem exists_first (h : IsQuotCycle F L t n) {g : G} {i : ℕ} (hi : t i = g ∨ t i = g⁻¹) :
    ∃ U : ℕ → G, IsQuotCycle F L U n ∧ U 0 = g := by
  rcases hi with hi | hi
  · refine ⟨_, h.rot i, ?_⟩
    rw [zero_add]
    exact hi
  · exact ⟨_, (h.rot (i + 1)).rev, by rw [h.revWord_rot_zero i, hi, inv_inv]⟩

/-- **The reversal partner.** If the product of a cycle `U` is central, the reversal `V` of its
rotation by `j + 1` is a cycle with first label `(U j)⁻¹` and `(Π U)(Π V) = 1`. -/
theorem exists_rev_partner (h : IsQuotCycle F L t n) (hc : walkProd t n ∈ Subgroup.center G)
    (j : ℕ) :
    ∃ V : ℕ → G, IsQuotCycle F L V n ∧ V 0 = (t j)⁻¹ ∧ walkProd t n * walkProd V n = 1 := by
  refine ⟨_, (h.rot (j + 1)).rev, h.revWord_rot_zero j, ?_⟩
  have e1 := walkProd_revWord (fun l => t (l + (j + 1))) n n le_rfl
  rw [Nat.sub_self, walkProd_zero] at e1
  have e2 : (fun l => t (l + (j + 1))) = fun l => t ((j + 1) + l) :=
    funext fun l => by rw [add_comm]
  rw [e2, walkProd_rot_of_central t h.per hc (j + 1)] at e1
  rw [e2]
  exact e1

/-- **A cut forces a label.** If the image of `⟨L \ {σ}⟩` is a proper subgroup of the finite
quotient and the cycle visits `|Q|` vertices, one of its labels is `σ` or `σ⁻¹`. -/
theorem exists_label_of_ne_top [Finite Q] (h : IsQuotCycle F L t n) (hn : Nat.card Q ≤ n)
    {σ : G} (hcut : (Subgroup.closure (L \ {σ})).map F ≠ ⊤) :
    ∃ i, i < n ∧ (t i = σ ∨ t i = σ⁻¹) := by
  by_contra hno
  push Not at hno
  apply hcut
  have hK : ∀ j, j < n → t j ∈ Subgroup.closure (L \ {σ}) := by
    intro j hj
    obtain ⟨h1, h2⟩ := hno j hj
    rcases h.mem j with h' | h'
    · exact Subgroup.subset_closure ⟨h', h1⟩
    · have h3 : (t j)⁻¹ ∈ Subgroup.closure (L \ {σ}) :=
        Subgroup.subset_closure ⟨h', fun he => h2 (inv_eq_iff_eq_inv.1 he)⟩
      exact inv_mem_iff.1 h3
  have hW : ∀ j, j ≤ n → walkProd t j ∈ Subgroup.closure (L \ {σ}) := by
    intro j
    induction j with
    | zero => intro _; exact Subgroup.one_mem _
    | succ j ih =>
      intro hj
      rw [walkProd_succ]
      exact Subgroup.mul_mem _ (ih (by omega)) (hK j (by omega))
  apply Subgroup.eq_top_of_le_card
  have hinjf : Function.Injective (fun j : Fin n =>
      (⟨F (walkProd t j), Subgroup.mem_map_of_mem _ (hW j j.2.le)⟩ :
        (Subgroup.closure (L \ {σ})).map F)) := by
    intro j j' hjj
    exact Fin.ext (h.inj j j' j.2 j'.2 (congrArg Subtype.val hjj))
  have hle := Nat.card_le_card_of_injective _ hinjf
  rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at hle
  exact hn.trans hle

end IsQuotCycle

end QuotCycle

section Lift

variable {P : Type} [Group P]

/-- The quotient map `P × ℤ₂ → (P / N) × ℤ₂`. -/
def quotProd (N : Subgroup P) [N.Normal] : P × C2 →* (P ⧸ N) × C2 :=
  MonoidHom.prodMap (QuotientGroup.mk' N) (MonoidHom.id C2)

theorem quotProd_apply (N : Subgroup P) [N.Normal] (x : P × C2) :
    quotProd N x = ((x.1 : P ⧸ N), x.2) := rfl

theorem quotProd_surjective (N : Subgroup P) [N.Normal] : Function.Surjective (quotProd N) :=
  fun q => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective q.1
    exact ⟨(y, q.2), Prod.ext hy rfl⟩

theorem mem_ker_quotProd (N : Subgroup P) [N.Normal] (x : P × C2) :
    x ∈ (quotProd N).ker ↔ x.1 ∈ N ∧ x.2 = 1 := by
  rw [MonoidHom.mem_ker, quotProd_apply, Prod.ext_iff]
  exact and_congr (QuotientGroup.eq_one_iff _) Iff.rfl

theorem ker_quotProd_le_center (N : Subgroup P) [N.Normal] (hNc : N ≤ Subgroup.center P) :
    (quotProd N).ker ≤ Subgroup.center (P × C2) := by
  intro x hx
  obtain ⟨hx1, -⟩ := (mem_ker_quotProd N x).1 hx
  rw [Subgroup.mem_center_iff]
  intro g
  exact Prod.ext (Subgroup.mem_center_iff.1 (hNc hx1) g.1) (mul_comm _ _)

theorem card_ker_quotProd (N : Subgroup P) [N.Normal] :
    Nat.card (quotProd N).ker = Nat.card N := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun x => (⟨x.1.1, ((mem_ker_quotProd N x).1 x.2).1⟩ : N))
    ⟨fun x y hxy => ?_, fun y => ⟨⟨(y.1, 1), (mem_ker_quotProd N _).2 ⟨y.2, rfl⟩⟩, rfl⟩⟩)
  have h1 := congrArg Subtype.val hxy
  exact Subtype.ext (Prod.ext h1
    (((mem_ker_quotProd N x).1 x.2).2.trans ((mem_ker_quotProd N y).1 y.2).2.symm))

/-- Prefix products of a word of the coset `1`. -/
theorem walkProd_lift (X : ℕ → P) (j : ℕ) :
    walkProd (fun i => (X i, (1 : C2))) j = (walkProd X j, (1 : C2)) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [walkProd_succ, ih, walkProd_succ, Prod.mk_mul_mk, mul_one]

/-- The square of two odd labels and two even labels, in first coordinates. -/
theorem odd_square_eq (a b : P × C2) (ha2 : a.2 = zeta) (hb2 : b.2 = zeta) (x y : P) :
    a * ((x, (1 : C2)))⁻¹ * b * ((y, (1 : C2)))⁻¹ = (a.1 * x⁻¹ * b.1 * y⁻¹, (1 : C2)) := by
  refine Prod.ext rfl ?_
  change a.2 * (1 : C2)⁻¹ * b.2 * (1 : C2)⁻¹ = 1
  rw [ha2, hb2, inv_one, mul_one, mul_one, zeta_mul_zeta]

/-- **One connected sum of two cosets.** Two Hamiltonian cycles `U`, `V` of `P / N` with labels
in `T` (first coordinates of even labels), laid in the cosets `0` and `1`, and two odd labels
`a`, `b` whose square value `a₁ (V 0)⁻¹ b₁ (U 0)⁻¹` lies in `N`: the data of `IsMerge`. -/
theorem isMerge_lift (N : Subgroup P) [N.Normal] (S : Set (P × C2)) (T : Set P)
    (hTS : ∀ t ∈ T, (t, (1 : C2)) ∈ S) {k : ℕ} {U V : ℕ → P}
    (hU : IsQuotCycle (QuotientGroup.mk' N) T U k) (hV : IsQuotCycle (QuotientGroup.mk' N) T V k)
    {a b : P × C2} (ha : a ∈ S ∨ a⁻¹ ∈ S) (hb : b ∈ S ∨ b⁻¹ ∈ S) (ha2 : a.2 = zeta)
    (hb2 : b.2 = zeta) (hsq : a.1 * (V 0)⁻¹ * b.1 * (U 0)⁻¹ ∈ N) :
    IsMerge (quotProd N) S (fun i => (U i, (1 : C2))) (fun i => (V i, (1 : C2))) k k a b := by
  have hlab : ∀ (X : ℕ → P), IsQuotCycle (QuotientGroup.mk' N) T X k →
      ∀ i, ((X i, (1 : C2)) : P × C2) ∈ S ∨ ((X i, (1 : C2)))⁻¹ ∈ S := by
    intro X hX i
    rcases hX.mem i with h | h
    · exact Or.inl (hTS _ h)
    · refine Or.inr ?_
      rw [Prod.inv_mk, inv_one]
      exact hTS _ h
  have hcl : ∀ (X : ℕ → P), IsQuotCycle (QuotientGroup.mk' N) T X k →
      quotProd N (walkProd (fun i => (X i, (1 : C2))) k) = 1 := by
    intro X hX
    rw [walkProd_lift, quotProd_apply]
    exact Prod.ext hX.close rfl
  have hin : ∀ (X : ℕ → P), IsQuotCycle (QuotientGroup.mk' N) T X k →
      ∀ i j, i < k → j < k → quotProd N (walkProd (fun i => (X i, (1 : C2))) i) =
        quotProd N (walkProd (fun i => (X i, (1 : C2))) j) → i = j := by
    intro X hX i j hi hj h
    rw [walkProd_lift, walkProd_lift, quotProd_apply, quotProd_apply] at h
    exact hX.inj i j hi hj (congrArg Prod.fst h)
  exact
    { hm := hU.pos
      hn := hU.pos
      umem := fun i _ => hlab U hU i
      vmem := fun i _ => hlab V hV i
      amem := ha
      bmem := hb
      uclose := hcl U hU
      vclose := hcl V hV
      uinj := hin U hU
      vinj := hin V hV
      disj := fun i j _ _ h => by
        have h2 := congrArg Prod.snd h
        rw [walkProd_lift, walkProd_lift, quotProd_apply, quotProd_apply] at h2
        change (1 : C2) = a.2 * (1 : C2)⁻¹ * 1 at h2
        rw [ha2, inv_one, mul_one, mul_one] at h2
        exact zeta_ne_one h2.symm
      sq := by
        change quotProd N (a * ((V 0, (1 : C2)))⁻¹ * b * ((U 0, (1 : C2)))⁻¹) = 1
        rw [odd_square_eq a b ha2 hb2]
        exact (MonoidHom.mem_ker).1 ((mem_ker_quotProd N _).2 ⟨hsq, rfl⟩) }

end Lift

/-- **Two cosets, two squares with distinct values.** `N ≤ Z(P)` of prime order, `U`, `V`
Hamiltonian cycles of `P / N` with labels in `T` (even labels), odd labels `a, b, a', b'`
whose square values `c = a₁ (V 0)⁻¹ b₁ (U 0)⁻¹` and `c' = a'₁ (V 0)⁻¹ b'₁ (U 0)⁻¹` lie in `N`
and differ: `mulCayley S` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_quotCycle_pair {p : ℕ} (hp : p.Prime) {P : Type} [Group P]
    [Finite P] [DecidableEq P] (N : Subgroup P) (hNc : N ≤ Subgroup.center P)
    (hNp : Nat.card N = p) (S : Set (P × C2)) (T : Set P) (hTS : ∀ t ∈ T, (t, (1 : C2)) ∈ S)
    {U V : ℕ → P} (hNn : N.Normal)
    (hU : IsQuotCycle (QuotientGroup.mk' N) T U (Nat.card (P ⧸ N)))
    (hV : IsQuotCycle (QuotientGroup.mk' N) T V (Nat.card (P ⧸ N)))
    {a b a' b' : P × C2} (ha : a ∈ S ∨ a⁻¹ ∈ S) (hb : b ∈ S ∨ b⁻¹ ∈ S)
    (ha' : a' ∈ S ∨ a'⁻¹ ∈ S) (hb' : b' ∈ S ∨ b'⁻¹ ∈ S) (ha2 : a.2 = zeta) (hb2 : b.2 = zeta)
    (ha'2 : a'.2 = zeta) (hb'2 : b'.2 = zeta)
    (hc : a.1 * (V 0)⁻¹ * b.1 * (U 0)⁻¹ ∈ N) (hc' : a'.1 * (V 0)⁻¹ * b'.1 * (U 0)⁻¹ ∈ N)
    (hne : a'.1 * (V 0)⁻¹ * b'.1 * (U 0)⁻¹ ≠ a.1 * (V 0)⁻¹ * b.1 * (U 0)⁻¹) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  let _ : Fintype P := Fintype.ofFinite _
  let _ : Fintype (P ⧸ N) := Fintype.ofFinite _
  have hM := isMerge_lift N S T hTS hU hV ha hb ha2 hb2 hc
  have hM' := isMerge_lift N S T hTS hU hV ha' hb' ha'2 hb'2 hc'
  have hcardQ : Fintype.card ((P ⧸ N) × C2) = Nat.card (P ⧸ N) + Nat.card (P ⧸ N) := by
    rw [card_prod_C2, Nat.card_eq_fintype_card]
    omega
  have h3 : 3 ≤ Fintype.card (P × C2) := by
    have h1 := Nat.card_le_card_of_injective (Subtype.val : N → P) Subtype.val_injective
    rw [hNp, Nat.card_eq_fintype_card] at h1
    rw [card_prod_C2]
    have := hp.two_le
    omega
  refine hasHamiltonianCycle_of_merge_ne (quotProd_surjective N) (ker_quotProd_le_center N hNc)
    (by rw [card_ker_quotProd, hNp]; exact hp) hM hM' hcardQ hcardQ rfl ?_ h3
  change a' * ((V 0, (1 : C2)))⁻¹ * b' * ((U 0, (1 : C2)))⁻¹ ≠
    a * ((V 0, (1 : C2)))⁻¹ * b * ((U 0, (1 : C2)))⁻¹
  rw [odd_square_eq a' b' ha'2 hb'2, odd_square_eq a b ha2 hb2]
  intro h
  exact hne (congrArg Prod.fst h)

/-- **A cycle and its reversal, one square.** `N ≤ Z(P)` of prime order, `U` a Hamiltonian cycle
of `P / N` with labels in `T` (even labels), odd labels `a`, `b` with
`c = a₁ (U j) b₁ (U 0)⁻¹ ∈ N \ {1}`: the coset `0` carries `U`, the coset `1` the reversal of
`U` rotated by `j + 1`; the merged cycles have product `1`, the voltage is `c`, and
`mulCayley S` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_quotCycle_rev {p : ℕ} (hp : p.Prime) {P : Type} [Group P]
    [Finite P] [DecidableEq P] (N : Subgroup P) (hNc : N ≤ Subgroup.center P)
    (hNp : Nat.card N = p) (S : Set (P × C2)) (T : Set P) (hTS : ∀ t ∈ T, (t, (1 : C2)) ∈ S)
    {U : ℕ → P} (hNn : N.Normal)
    (hU : IsQuotCycle (QuotientGroup.mk' N) T U (Nat.card (P ⧸ N))) (j : ℕ)
    {a b : P × C2} (ha : a ∈ S ∨ a⁻¹ ∈ S) (hb : b ∈ S ∨ b⁻¹ ∈ S) (ha2 : a.2 = zeta)
    (hb2 : b.2 = zeta) (hc : a.1 * U j * b.1 * (U 0)⁻¹ ∈ N)
    (hc1 : a.1 * U j * b.1 * (U 0)⁻¹ ≠ 1) :
    HasHamiltonianCycle (mulCayley S) := by
  classical
  let _ : Fintype P := Fintype.ofFinite _
  let _ : Fintype (P ⧸ N) := Fintype.ofFinite _
  have hUc : walkProd U (Nat.card (P ⧸ N)) ∈ Subgroup.center P :=
    hNc ((QuotientGroup.eq_one_iff _).1 hU.close)
  obtain ⟨V, hV, hV0, hπ⟩ := hU.exists_rev_partner hUc j
  have hsq : a.1 * (V 0)⁻¹ * b.1 * (U 0)⁻¹ ∈ N := by rw [hV0, inv_inv]; exact hc
  have hM := isMerge_lift N S T hTS hU hV ha hb ha2 hb2 hsq
  have hcardQ : Fintype.card ((P ⧸ N) × C2) = Nat.card (P ⧸ N) + Nat.card (P ⧸ N) := by
    rw [card_prod_C2, Nat.card_eq_fintype_card]
    omega
  have h3 : 3 ≤ Fintype.card (P × C2) := by
    have h1 := Nat.card_le_card_of_injective (Subtype.val : N → P) Subtype.val_injective
    rw [hNp, Nat.card_eq_fintype_card] at h1
    rw [card_prod_C2]
    have := hp.two_le
    omega
  refine hasHamiltonianCycle_of_merge_trivial (quotProd_surjective N)
    (ker_quotProd_le_center N hNc) (by rw [card_ker_quotProd, hNp]; exact hp) hM hcardQ ?_ ?_ h3
  · rw [walkProd_lift, walkProd_lift, Prod.mk_mul_mk, hπ, mul_one]
    rfl
  · change a * ((V 0, (1 : C2)))⁻¹ * b * ((U 0, (1 : C2)))⁻¹ ≠ 1
    rw [odd_square_eq a b ha2 hb2]
    intro h
    apply hc1
    have h1 := congrArg Prod.fst h
    rw [hV0, inv_inv] at h1
    exact h1

/-- A Hamiltonian cycle of `Cay(P / N; T)` (Witte's theorem `main_pgroup` on the quotient), read
as a word of `P` with labels in `T ∪ T⁻¹`. -/
theorem exists_quotCycle {p : ℕ} (hp : p.Prime) {P : Type} [Group P] [Finite P]
    (hP : IsPGroup p P) (N : Subgroup P) [N.Normal] (T : Set P) {t₀ : P} (ht₀ : t₀ ∈ T)
    (hgen : Subgroup.closure T ⊔ N = ⊤) (hk3 : 3 ≤ Nat.card (P ⧸ N)) :
    ∃ t : ℕ → P, IsQuotCycle (QuotientGroup.mk' N) T t (Nat.card (P ⧸ N)) := by
  classical
  let _ : Fintype (P ⧸ N) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hk3 ⊢
  set k := Fintype.card (P ⧸ N) with hkdef
  have hFs : Function.Surjective (QuotientGroup.mk' N) := QuotientGroup.mk'_surjective N
  have hgenA : Subgroup.closure ((QuotientGroup.mk' N) '' T) = ⊤ := by
    have h := congrArg (Subgroup.map (QuotientGroup.mk' N)) hgen
    rw [Subgroup.map_sup, MonoidHom.map_closure, QuotientGroup.map_mk'_self, sup_bot_eq,
      Subgroup.map_top_of_surjective _ hFs] at h
    exact h
  obtain ⟨w, hw⟩ : ∃ w : ℕ → P ⧸ N, IsHamWord ((QuotientGroup.mk' N) '' T) w :=
    exists_isHamWord_of_hasHamiltonianCycle (main_pgroup p hp (P ⧸ N) (hP.to_quotient N) hk3 _
      ((connected_iff_closure_eq_top _).2 hgenA))
  have hk0 : 0 < k := by omega
  have hlift : ∀ j, ∃ g : P, (g ∈ T ∨ g⁻¹ ∈ T) ∧ (j < k → QuotientGroup.mk' N g = w j) := by
    intro j
    by_cases hj : j < k
    · rcases hw.mem j hj with ⟨g, hg, he⟩ | ⟨g, hg, he⟩
      · exact ⟨g, Or.inl hg, fun _ => he⟩
      · exact ⟨g⁻¹, Or.inr (by rwa [inv_inv]), fun _ => by rw [map_inv, he, inv_inv]⟩
    · exact ⟨t₀, Or.inl ht₀, fun h => absurd h hj⟩
  choose l hlT hlw using hlift
  set t : ℕ → P := fun j => l (j % k) with htdef
  have htw : ∀ j, j ≤ k → QuotientGroup.mk' N (walkProd t j) = walkProd w j := by
    intro j hj
    rw [map_walkProd]
    refine walkProd_congr fun i hi => ?_
    change QuotientGroup.mk' N (l (i % k)) = w i
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hlw i (by omega)
  exact ⟨t,
    { pos := hk0
      per := fun j => by simp only [htdef, Nat.add_mod_right]
      mem := fun j => hlT _
      close := by rw [htw k le_rfl]; exact hw.close
      inj := fun j j' hj hj' h => hw.inj j j' hj hj' (by rwa [htw j hj.le, htw j' hj'.le] at h) }⟩

/-- `|P / N| ≥ 3` when `⟨T \ {σ}⟩N ≠ P` and `p` is odd: a trivial quotient has no proper
subgroup. -/
theorem three_le_card_quot_of_cut {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type} [Group P]
    [Finite P] (hP : IsPGroup p P) (N : Subgroup P) [N.Normal] (K : Subgroup P)
    (hcut : K ⊔ N ≠ ⊤) : 3 ≤ Nat.card (P ⧸ N) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := (hP.to_quotient N).exists_card_eq
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · exfalso
    apply hcut
    have h1 : Nat.card (P ⧸ N) = 1 := by rw [hm, h0, pow_zero]
    have hNt : N = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : (x : P ⧸ N) = 1 := by
        have : Subsingleton (P ⧸ N) := (Nat.card_eq_one_iff_unique.1 h1).1
        exact Subsingleton.elim _ _
      exact (QuotientGroup.eq_one_iff x).1 hx
    rw [hNt, sup_top_eq]
  · have h3 : 3 ≤ p := by have := hp.two_le; omega
    rw [hm]
    calc 3 ≤ p := h3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hpos

/-- The cut `⟨T \ {σ}⟩N ≠ P` read in the quotient. -/
theorem map_closure_ne_top_of_cut {P : Type} [Group P] (N : Subgroup P) [N.Normal]
    (K : Subgroup P) (hcut : K ⊔ N ≠ ⊤) : K.map (QuotientGroup.mk' N) ≠ ⊤ := by
  intro h
  apply hcut
  have h2 := congrArg (Subgroup.comap (QuotientGroup.mk' N)) h
  rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] at h2
  exact h2

/-- **One cut label, one square.** `p` an odd prime, `P` a finite `p`-group, `N ≤ Z(P)` of order
`p`, `T` first coordinates of even labels with `⟨T⟩N = P`, `σ ∈ T` with `⟨T \ {σ}⟩N ≠ P`, odd
labels `a`, `b` with `a₁ σ b₁ σ⁻¹ ∈ N \ {1}`: `mulCayley S` has a Hamiltonian cycle.
is the case `b = a⁻¹` (`c = [a₁, σ]`). -/
theorem hasHamiltonianCycle_of_cut_square {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P)
    (N : Subgroup P) (hNc : N ≤ Subgroup.center P) (hNp : Nat.card N = p)
    (S : Set (P × C2)) (T : Set P) (hTS : ∀ t ∈ T, (t, (1 : C2)) ∈ S) {σ : P} (hσ : σ ∈ T)
    (hgen : Subgroup.closure T ⊔ N = ⊤) (hcut : Subgroup.closure (T \ {σ}) ⊔ N ≠ ⊤)
    {a b : P × C2} (ha : a ∈ S ∨ a⁻¹ ∈ S) (hb : b ∈ S ∨ b⁻¹ ∈ S) (ha2 : a.2 = zeta)
    (hb2 : b.2 = zeta) (hc : a.1 * σ * b.1 * σ⁻¹ ∈ N) (hc1 : a.1 * σ * b.1 * σ⁻¹ ≠ 1) :
    HasHamiltonianCycle (mulCayley S) := by
  have hNn : N.Normal := ⟨fun x hx g => by
    rw [Subgroup.mem_center_iff.1 (hNc hx) g, mul_inv_cancel_right]
    exact hx⟩
  obtain ⟨t, ht⟩ :=
    exists_quotCycle hp hP N T hσ hgen (three_le_card_quot_of_cut hp hp2 hP N _ hcut)
  obtain ⟨i, -, hi⟩ := ht.exists_label_of_ne_top le_rfl (map_closure_ne_top_of_cut N _ hcut)
  obtain ⟨U, hU, hU0⟩ := ht.exists_first hi
  refine hasHamiltonianCycle_of_quotCycle_rev hp N hNc hNp S T hTS hNn hU 0 ha hb ha2 hb2 ?_ ?_
  · rw [hU0]; exact hc
  · rw [hU0]; exact hc1

/-- **⁺ (two cut labels, two squares with distinct values).** `p` an odd prime, `P` a
finite `p`-group, `N ≤ Z(P)` of order `p`, `T` first coordinates of even labels with
`⟨T⟩N = P`, `σ, τ ∈ T` with `⟨T \ {σ}⟩N ≠ P` and `⟨T \ {τ}⟩N ≠ P`, odd labels `a, b, a', b'`
with `c = a₁ τ b₁ σ⁻¹ ∈ N`, `c' = a'₁ τ b'₁ σ⁻¹ ∈ N`, `c ≠ c'`: `mulCayley S` has a
Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_two_cosets_plus {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P)
    (N : Subgroup P) (hNc : N ≤ Subgroup.center P) (hNp : Nat.card N = p)
    (S : Set (P × C2)) (T : Set P) (hTS : ∀ t ∈ T, (t, (1 : C2)) ∈ S) {σ τ : P} (hσ : σ ∈ T)
    (hgen : Subgroup.closure T ⊔ N = ⊤) (hcutσ : Subgroup.closure (T \ {σ}) ⊔ N ≠ ⊤)
    (hcutτ : Subgroup.closure (T \ {τ}) ⊔ N ≠ ⊤)
    {a b a' b' : P × C2} (ha : a ∈ S ∨ a⁻¹ ∈ S) (hb : b ∈ S ∨ b⁻¹ ∈ S)
    (ha' : a' ∈ S ∨ a'⁻¹ ∈ S) (hb' : b' ∈ S ∨ b'⁻¹ ∈ S) (ha2 : a.2 = zeta) (hb2 : b.2 = zeta)
    (ha'2 : a'.2 = zeta) (hb'2 : b'.2 = zeta)
    (hc : a.1 * τ * b.1 * σ⁻¹ ∈ N) (hc' : a'.1 * τ * b'.1 * σ⁻¹ ∈ N)
    (hne : a'.1 * τ * b'.1 * σ⁻¹ ≠ a.1 * τ * b.1 * σ⁻¹) :
    HasHamiltonianCycle (mulCayley S) := by
  have hNn : N.Normal := ⟨fun x hx g => by
    rw [Subgroup.mem_center_iff.1 (hNc hx) g, mul_inv_cancel_right]
    exact hx⟩
  obtain ⟨t, ht⟩ :=
    exists_quotCycle hp hP N T hσ hgen (three_le_card_quot_of_cut hp hp2 hP N _ hcutσ)
  obtain ⟨i, -, hi⟩ := ht.exists_label_of_ne_top le_rfl (map_closure_ne_top_of_cut N _ hcutσ)
  obtain ⟨U, hU, hU0⟩ := ht.exists_first hi
  obtain ⟨j, -, hj⟩ := hU.exists_label_of_ne_top le_rfl (map_closure_ne_top_of_cut N _ hcutτ)
  obtain ⟨V, hV, hV0⟩ := hU.exists_first (g := τ⁻¹) (hj.symm.imp (fun h => by rw [h])
    (fun h => by rw [h, inv_inv]))
  refine hasHamiltonianCycle_of_quotCycle_pair hp N hNc hNp S T hTS hNn hU hV ha hb ha' hb'
    ha2 hb2 ha'2 hb'2 ?_ ?_ ?_
  · rw [hV0, hU0, inv_inv]; exact hc
  · rw [hV0, hU0, inv_inv]; exact hc'
  · rw [hV0, hU0, inv_inv]; exact hne

end CayleyPGroupTimesTwo
