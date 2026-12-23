import CayleyPGroupTimesTwo.Witte

set_option autoImplicit false

/-!
# The switched Factor Group Lemma

The Factor Group Lemma over a central subgroup needs a Hamiltonian cycle of the quotient whose
voltage generates the kernel; for a repetition through a quotient of exponent `p` the voltage is
`1` (`orderOf_repetition_ne`, `RepetitionVoltage.lean`). This file replaces the last repetition
by a second cycle with the same lifts.

Setting: `ψ : G →* G₁` and `θ : G₁ →* Q` surjective, `m = |Q|`, `n = |ker θ|`. Two label words
`C, C'` (labels in `S ∪ S⁻¹`) are Hamiltonian cycles of `Q` through `θ ∘ ψ`; their vertices have
equal lifts in `G₁` (`θ ψ (C_i) = θ ψ (C'_j) → ψ (C_i) = ψ (C'_j)` for `i, j < m`), the lift `ψ W`
of the voltage `W = C_m` has order `n` (Factor Group Lemma for `G₁` over `Q`) and `ψ W' = ψ W`.

* `switchWord C C' m n`: `n - 1` copies of `C`, then `C'` (period `n m`);
* `isHamWord_switch`: the word `C^(n-1) C'` is a Hamiltonian label word of `G` whenever its voltage
  `W^(n-1) W'` has order `|ker ψ|`;
* `orderOf_switch_voltage`: if `W ^ n = 1`, `ψ W = ψ W'`, `W ≠ W'` and `|ker ψ|` is prime, the
  voltage `W^(n-1) W' = W⁻¹ W'` has order `|ker ψ|`;
* `hasHamiltonianCycle_of_switch`: the two together.

Uniform in all groups; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- The switched word: `n - 1` copies of the word `C` of length `m`, then the word `C'`, repeated
with period `n m`. -/
def switchWord {M : Type} (C C' : ℕ → M) (m n : ℕ) (i : ℕ) : M :=
  if i % (n * m) < (n - 1) * m then C (i % m) else C' (i % m)

theorem switchWord_periodic {M : Type} (C C' : ℕ → M) (m n i : ℕ) :
    switchWord C C' m n (i + n * m) = switchWord C C' m n i := by
  unfold switchWord
  rw [Nat.add_mod_right, Nat.add_mul_mod_self_right]

/-- Prefix products after a shift: `walkProd t (s + n) = walkProd t s * walkProd (t (s + ·)) n`. -/
theorem walkProd_shift {M : Type} [Monoid M] (t : ℕ → M) (s n : ℕ) :
    walkProd t (s + n) = walkProd t s * walkProd (fun j => t (s + j)) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, walkProd_succ, ih, walkProd_succ, mul_assoc]

/-- On the first `(n - 1) m` positions the switched word is the `m`-periodic repetition of `C`. -/
theorem walkProd_switch_lo {M : Type} [Monoid M] (C C' : ℕ → M) {m n : ℕ}
    (q r : ℕ) (hq : q < n - 1) (hr : r ≤ m) :
    walkProd (switchWord C C' m n) (q * m + r) = walkProd C m ^ q * walkProd C r := by
  have hlo : walkProd (switchWord C C' m n) (q * m + r) =
      walkProd (fun i => C (i % m)) (q * m + r) := by
    apply walkProd_congr
    intro j hj
    have hj' : j < (n - 1) * m := by
      calc j < q * m + r := hj
        _ ≤ q * m + m := by omega
        _ = (q + 1) * m := by ring
        _ ≤ (n - 1) * m := Nat.mul_le_mul_right m (by omega)
    have hjn : j < n * m := by
      calc j < (n - 1) * m := hj'
        _ ≤ n * m := Nat.mul_le_mul_right m (Nat.sub_le n 1)
    unfold switchWord
    rw [Nat.mod_eq_of_lt hjn, if_pos hj']
  have hper : ∀ i, (fun i => C (i % m)) (i + m) = (fun i => C (i % m)) i := fun i => by
    simp only [Nat.add_mod_right]
  have hCm : ∀ r', r' ≤ m → walkProd (fun i => C (i % m)) r' = walkProd C r' := fun r' hr' =>
    walkProd_congr (fun j hj => by rw [Nat.mod_eq_of_lt (by omega)])
  rw [hlo, walkProd_mul_add _ m hper, hCm m le_rfl, hCm r hr]

/-- On the last `m` positions of a period the switched word is `C'`. -/
theorem walkProd_switch_hi {M : Type} [Monoid M] (C C' : ℕ → M) {m n : ℕ}
    (hn : 0 < n) (r : ℕ) (hr : r ≤ m) :
    walkProd (switchWord C C' m n) ((n - 1) * m + r) = walkProd C m ^ (n - 1) * walkProd C' r := by
  have hlo : ∀ j, j < (n - 1) * m → switchWord C C' m n j = (fun i => C (i % m)) j := by
    intro j hj
    have hjn : j < n * m := by
      calc j < (n - 1) * m := hj
        _ ≤ n * m := Nat.mul_le_mul_right m (Nat.sub_le n 1)
    unfold switchWord
    rw [Nat.mod_eq_of_lt hjn, if_pos hj]
  have hhi : ∀ j, j < m → switchWord C C' m n ((n - 1) * m + j) = C' j := by
    intro j hj
    have hlt : (n - 1) * m + j < n * m := by
      calc (n - 1) * m + j < (n - 1) * m + m := by omega
        _ = (n - 1 + 1) * m := by ring
        _ = n * m := by rw [Nat.sub_add_cancel hn]
    unfold switchWord
    rw [Nat.mod_eq_of_lt hlt, if_neg (by omega), Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hj]
  have hper : ∀ i, (fun i => C (i % m)) (i + m) = (fun i => C (i % m)) i := fun i => by
    simp only [Nat.add_mod_right]
  have h1 := walkProd_mul_add (fun i => C (i % m)) m hper (n - 1) 0
  rw [add_zero, walkProd_zero, mul_one] at h1
  rw [walkProd_shift, walkProd_congr hlo, h1,
    walkProd_congr (s := fun i => C (i % m)) (s' := C) (i := m)
      (fun j hj => by rw [Nat.mod_eq_of_lt hj]),
    walkProd_congr (s := fun j => switchWord C C' m n ((n - 1) * m + j)) (s' := C') (i := r)
      (fun j hj => hhi j (by omega))]

/-- The vertices of one period of the switched word: position `q m + r` (`r < m`, `q < n`) is
`W^q C_r` on the copies of `C` and `W^(n-1) C'_r` on the last block. -/
theorem walkProd_switch_cases {M : Type} [Monoid M] (C C' : ℕ → M) {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (i : ℕ) (hi : i < n * m) :
    ∃ q r, i = q * m + r ∧ r < m ∧ q < n ∧
      ((q < n - 1 ∧ walkProd (switchWord C C' m n) i = walkProd C m ^ q * walkProd C r) ∨
       (q = n - 1 ∧
        walkProd (switchWord C C' m n) i = walkProd C m ^ (n - 1) * walkProd C' r)) := by
  have hq : i / m < n := (Nat.div_lt_iff_lt_mul hm).2 hi
  refine ⟨i / m, i % m, (Nat.div_add_mod' i m).symm, Nat.mod_lt _ hm, hq, ?_⟩
  by_cases hlt : i / m < n - 1
  · left
    refine ⟨hlt, ?_⟩
    conv_lhs => rw [← Nat.div_add_mod' i m]
    exact walkProd_switch_lo C C' _ _ hlt (Nat.mod_lt _ hm).le
  · right
    have he : i / m = n - 1 := by omega
    refine ⟨he, ?_⟩
    conv_lhs => rw [← Nat.div_add_mod' i m, he]
    exact walkProd_switch_hi C C' hn _ (Nat.mod_lt _ hm).le

/-- **The switched Factor Group Lemma.** Let `ψ: G →* G₁` and `θ: G₁ →* Q` be surjective
homomorphisms of finite groups, `m = |Q|`, `n = |ker θ|`. Let `C, C'` be label words (labels in
`S ∪ S⁻¹`) whose prefix products are Hamiltonian cycles of `Q` through `θ ∘ ψ`, with equal lifts in
`G₁` vertex by vertex, with `ψ W` of order `n` and `ψ W' = ψ W` (`W = C_m`, `W' = C'_m`). If the
voltage `W^(n-1) W'` has order `|ker ψ|`, then the word `C^(n-1) C'` (period `n m = |G₁|`) is a
Hamiltonian label word of `mulCayley S` on `G`. -/
theorem isHamWord_switch {G G₁ Q : Type} [Group G] [Group G₁] [Group Q] [Fintype G]
    [Finite G₁] [Fintype Q] (ψ : G →* G₁) (hψ : Function.Surjective ψ) (θ : G₁ →* Q)
    (hθ : Function.Surjective θ) (S : Set G) (C C' : ℕ → G)
    (hC : ∀ i, i < Fintype.card Q → C i ∈ S ∨ (C i)⁻¹ ∈ S)
    (hC' : ∀ i, i < Fintype.card Q → C' i ∈ S ∨ (C' i)⁻¹ ∈ S)
    (hinj : ∀ i j, i < Fintype.card Q → j < Fintype.card Q →
      θ (ψ (walkProd C i)) = θ (ψ (walkProd C j)) → i = j)
    (hinj' : ∀ i j, i < Fintype.card Q → j < Fintype.card Q →
      θ (ψ (walkProd C' i)) = θ (ψ (walkProd C' j)) → i = j)
    (hlift : ∀ i j, i < Fintype.card Q → j < Fintype.card Q →
      θ (ψ (walkProd C i)) = θ (ψ (walkProd C' j)) → ψ (walkProd C i) = ψ (walkProd C' j))
    (hclose : θ (ψ (walkProd C (Fintype.card Q))) = 1)
    (hW : ψ (walkProd C' (Fintype.card Q)) = ψ (walkProd C (Fintype.card Q)))
    (hordQ : orderOf (ψ (walkProd C (Fintype.card Q))) = Nat.card θ.ker)
    (hord : orderOf (walkProd C (Fintype.card Q) ^ (Nat.card θ.ker - 1) *
      walkProd C' (Fintype.card Q)) = Nat.card ψ.ker) :
    IsHamWord S (switchWord C C' (Fintype.card Q) (Nat.card θ.ker)) := by
  let _ : Fintype G₁ := Fintype.ofFinite G₁
  set m := Fintype.card Q with hmdef
  set n := Nat.card θ.ker with hndef
  set w := ψ (walkProd C m) with hwdef
  have hc1 : θ (ψ (walkProd C m)) = 1 := hclose
  have hm : 0 < m := Fintype.card_pos
  have hn : 0 < n := Nat.card_pos
  have hcard : Fintype.card G₁ = n * m := by
    rw [card_eq_card_mul_card_ker θ hθ, mul_comm]
  have hθw : ∀ (q : ℕ) (x : G₁), θ (w ^ q * x) = θ x := fun q x => by
    rw [map_mul, map_pow, hclose, one_pow, one_mul]
  have hpow : ∀ q q', q < n → q' < n → w ^ q = w ^ q' → q = q' := by
    intro q q' hq hq' h
    have h' := (pow_inj_mod).1 h
    rwa [hordQ, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq'] at h'
  have htop : (n - 1) * m + m = n * m := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  have hvolt : walkProd (switchWord C C' m n) (n * m) =
      walkProd C m ^ (n - 1) * walkProd C' m := by
    rw [← htop]
    exact walkProd_switch_hi C C' hn m le_rfl
  refine factor_group_lemma ψ hψ S (switchWord C C' m n) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [hcard] at hi
    unfold switchWord
    split_ifs
    · exact hC _ (Nat.mod_lt _ hm)
    · exact hC' _ (Nat.mod_lt _ hm)
  · intro i
    rw [hcard]
    exact switchWord_periodic C C' m n i
  · intro i j hi hj hij
    rw [hcard] at hi hj
    obtain ⟨q, r, rfl, hr, hq, hci⟩ := walkProd_switch_cases C C' hm hn i hi
    obtain ⟨q', r', rfl, hr', hq', hcj⟩ := walkProd_switch_cases C C' hm hn j hj
    have hθ' := congrArg θ hij
    rcases hci with ⟨hql, hci⟩ | ⟨hqe, hci⟩ <;> rcases hcj with ⟨hql', hcj⟩ | ⟨hqe', hcj⟩ <;>
      rw [hci, hcj] at hij hθ' <;> simp only [map_mul, map_pow] at hij <;>
      simp only [map_mul, map_pow, hc1, one_pow, one_mul] at hθ'
    · obtain rfl := hinj r r' hr hr' hθ'
      rw [hpow q q' hq hq' (mul_right_cancel hij)]
    · rw [hlift r r' hr hr' hθ'] at hij
      have := hpow q (n - 1) hq (by omega) (mul_right_cancel hij)
      omega
    · rw [← hlift r' r hr' hr hθ'.symm] at hij
      have := hpow (n - 1) q' (by omega) hq' (mul_right_cancel hij)
      omega
    · obtain rfl := hinj' r r' hr hr' hθ'
      rw [hqe, hqe']
  · rw [hcard, hvolt, map_mul, map_pow, hW, ← pow_succ, Nat.sub_add_cancel hn, ← hordQ]
    exact pow_orderOf_eq_one w
  · rw [hcard, hvolt]
    exact hord

/-- **The voltage of a switch.** If `W ^ n = 1` (`0 < n`), `ψ W = ψ W'`, `W ≠ W'` and `|ker ψ|` is
prime, then `W^(n-1) W' = W⁻¹ W'` has order `|ker ψ|`. -/
theorem orderOf_switch_voltage {G G₁ : Type} [Group G] [Group G₁] [Finite G] (ψ : G →* G₁)
    (hpk : (Nat.card ψ.ker).Prime) {W W' : G} {n : ℕ} (hn : 0 < n) (hWn : W ^ n = 1)
    (hψW : ψ W' = ψ W) (hne : W ≠ W') : orderOf (W ^ (n - 1) * W') = Nat.card ψ.ker := by
  have hinv : W ^ (n - 1) = W⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, Nat.sub_add_cancel hn, hWn]
  rw [hinv]
  have hx : W⁻¹ * W' ∈ ψ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hψW, inv_mul_cancel]
  have hx1 : W⁻¹ * W' ≠ 1 := fun h => hne (inv_mul_eq_one.1 h)
  have hdvd : orderOf (W⁻¹ * W') ∣ Nat.card ψ.ker := by
    have h := orderOf_dvd_natCard (⟨W⁻¹ * W', hx⟩ : ψ.ker)
    rwa [Subgroup.orderOf_mk] at h
  exact (hpk.eq_one_or_self_of_dvd _ hdvd).resolve_left (fun h => hx1 (orderOf_eq_one_iff.1 h))

/-- **As a Hamiltonian cycle.** Under the hypotheses of `isHamWord_switch`, with the order of
the voltage replaced by `W ^ |ker θ| = 1`, `W ≠ W'` and `|ker ψ|` prime, `mulCayley S` on `G` has a
Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_switch {G G₁ Q : Type} [Group G] [Group G₁] [Group Q] [Fintype G]
    [DecidableEq G] [Finite G₁] [Fintype Q] (ψ : G →* G₁) (hψ : Function.Surjective ψ)
    (θ : G₁ →* Q) (hθ : Function.Surjective θ) (S : Set G) (C C' : ℕ → G)
    (hC : ∀ i, i < Fintype.card Q → C i ∈ S ∨ (C i)⁻¹ ∈ S)
    (hC' : ∀ i, i < Fintype.card Q → C' i ∈ S ∨ (C' i)⁻¹ ∈ S)
    (hinj : ∀ i j, i < Fintype.card Q → j < Fintype.card Q →
      θ (ψ (walkProd C i)) = θ (ψ (walkProd C j)) → i = j)
    (hinj' : ∀ i j, i < Fintype.card Q → j < Fintype.card Q →
      θ (ψ (walkProd C' i)) = θ (ψ (walkProd C' j)) → i = j)
    (hlift : ∀ i j, i < Fintype.card Q → j < Fintype.card Q →
      θ (ψ (walkProd C i)) = θ (ψ (walkProd C' j)) → ψ (walkProd C i) = ψ (walkProd C' j))
    (hclose : θ (ψ (walkProd C (Fintype.card Q))) = 1)
    (hW : ψ (walkProd C' (Fintype.card Q)) = ψ (walkProd C (Fintype.card Q)))
    (hordQ : orderOf (ψ (walkProd C (Fintype.card Q))) = Nat.card θ.ker)
    (hWn : walkProd C (Fintype.card Q) ^ Nat.card θ.ker = 1)
    (hne : walkProd C (Fintype.card Q) ≠ walkProd C' (Fintype.card Q))
    (hpk : (Nat.card ψ.ker).Prime) (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) :=
  hasHamiltonianCycle_of_isHamWord (isHamWord_switch ψ hψ θ hθ S C C' hC hC' hinj hinj' hlift
    hclose hW hordQ (orderOf_switch_voltage ψ hpk Nat.card_pos hWn hW hne)) h3

end CayleyPGroupTimesTwo
