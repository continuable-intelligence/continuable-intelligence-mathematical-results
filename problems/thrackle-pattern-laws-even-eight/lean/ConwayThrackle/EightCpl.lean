import ConwayThrackle.EightPiRead

set_option autoImplicit false

/-!
# The coupling identity: the alternating sum of the place reading equations on the figure-eight

* `cpl_telescope` (telescoping, algebra): `Σ_{t=3}^{M} (-1)^{t+1} (a(t) - d(t+1)) = Σ_{t=3}^{M}
  (-1)^{t+1} (a(t) + d(t)) - d(3) + (-1)^M d(M+1)`.
* `cpl_sign_sum`: `Σ_{t=3}^{2k+3} (-1)^{t+1} = 1`.
* `cpl_Phi_split`: `Φ(t) = (a₂(t) - d₂(t+1)) - (a₁(t) - d₁(t+1))` with `a_j(t) = [E(B_t, b_{t+1}) ≺
  E(B_j, b₂)]`, `d_j(t) = [E(B_t, b_t) ≺ E(B_j, b₂)]`.
* `cpl_pair`: `a_j(t) + d_j(t) = π_j(t)`, the place of `B_t` against `B_j` in `<_{A₀}` read by the
  side of `E(B_j, b₂)`; `cpl_pi_compl`: `π₁(t) = 2 - π(t)`, `π = xfAlt_pi`.
* `cpl_alt` (the alternating place sum, any pattern): `Σ_{t=3}^{n-3} (-1)^{t+1} Φ(t) = Σ (-1)^{t+1}
  π₂(t) + Σ (-1)^{t+1} π(t) - 2 - d₂(3) - d₂(n-2) + d₁(3) + d₁(n-2)`.
* `cpl_K` (the self-invariant reading at `k = 2`): under `CondK2` and `Block P S T`, `Φ(t)` equals
  the self invariant `I(ι(2, t + 1))` read along any interior cut `A_i`.
* `cpl_sum` (the coupling identity): under `CondK2` and `Block P S T`, `Σ (-1)^{t+1} I(ι(2, t+1)) =
  Σ (-1)^{t+1} π₂(t) + L + ρ(B₂, b₃) + ρ(B_{n-2}, b_{n-2})
  - 2 - d₂(3) - d₂(n-2) + d₁(3) + d₁(n-2)`, `L = Σ_{y=3}^{n-2} (-1)^y (I + H)(b₁, b_y)`.

Laws in every even size `n ≥ 6` and every `m ≥ 3`; no hypothesis on `ρ₀`, (c) or the span of the
cross per-vertex family.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Gen ConwayThrackle.Glue

/-- **Telescoping.** -/
theorem cpl_telescope (a d : ℕ → ℤ) {M : ℕ} (hM : 3 ≤ M) :
    ∑ t ∈ Finset.Icc 3 M, (-1 : ℤ) ^ (t + 1) * (a t - d (t + 1)) =
      ∑ t ∈ Finset.Icc 3 M, (-1 : ℤ) ^ (t + 1) * (a t + d t) - d 3
        + (-1 : ℤ) ^ M * d (M + 1) := by
  induction M, hM using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton]
    ring
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega)]
    ring

/-- The alternating sign sum over an odd number of indices starting at `3`. -/
theorem cpl_sign_sum (k : ℕ) : ∑ t ∈ Finset.Icc 3 (2 * k + 3), (-1 : ℤ) ^ (t + 1) = 1 := by
  induction k with
  | zero =>
    rw [show 2 * 0 + 3 = 3 by rfl, Finset.Icc_self, Finset.sum_singleton]
    norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) + 3 = 2 * k + 3 + 1 + 1 by ring, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), ih, Odd.neg_one_pow ⟨k + 2, by ring⟩,
      Even.neg_one_pow ⟨k + 3, by ring⟩]
    norm_num

section Eight

variable {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- `a_j(t) = [E(B_t, b_{t+1}) ≺ E(B_j, b₂)]` along `A₀`. -/
def cpl_a (P : Pattern (eight hm hn)) (j t : ℕ) : ℤ :=
  hubR_rho P (xfAlt_A0 hm n) ((eight hm hn).tl (xfAlt_B m hn 2))
    ((eight hm hn).hd (xfAlt_B m hn t)) (xfAlt_B m hn j) (xfAlt_B m hn t)

/-- `d_j(t) = [E(B_t, b_t) ≺ E(B_j, b₂)]` along `A₀`. -/
def cpl_d (P : Pattern (eight hm hn)) (j t : ℕ) : ℤ :=
  hubR_rho P (xfAlt_A0 hm n) ((eight hm hn).tl (xfAlt_B m hn 2))
    ((eight hm hn).tl (xfAlt_B m hn t)) (xfAlt_B m hn j) (xfAlt_B m hn t)

/-- `π_j(t)`: the place of `B_t` against `B_j` in `<_{A₀}`, read by the side of
`E(B_j, b₂)`. -/
def cpl_pi (P : Pattern (eight hm hn)) (j t : ℕ) : ℤ :=
  if hubR_Left P (xfAlt_A0 hm n) (xfAlt_B m hn j) ((eight hm hn).tl (xfAlt_B m hn 2)) then
    (if P.lt (xfAlt_A0 hm n) (xfAlt_B m hn t) (xfAlt_B m hn j) = true then 1 else 0)
  else 1 + (if P.lt (xfAlt_A0 hm n) (xfAlt_B m hn j) (xfAlt_B m hn t) = true then 1 else 0)

/-- The self invariant `I(ι(2, t + 1))` read along the cut `A_i`. -/
def cpl_I (P : Pattern (eight hm hn)) (i : Fin m) (t : ℕ) : ℤ :=
  selfInv P (.inl i) ((eight hm hn).tl (xfAlt_B m hn 2))
    ((eight hm hn).tl (xfAlt_B m hn (t + 1))) (xfAlt_B m hn 1) (xfAlt_B m hn 2)
    (xfAlt_B m hn t) (xfAlt_B m hn (t + 1))

theorem cpl_hd_tl {t : ℕ} (ht : t + 2 ≤ n) :
    (eight hm hn).hd (xfAlt_B m hn t) = (eight hm hn).tl (xfAlt_B m hn (t + 1)) := by
  rw [xfAlt_hd_B (by omega), xfAlt_tl_B (by omega) (by omega)]

theorem cpl_Phi_split (P : Pattern (eight hm hn)) {t : ℕ} (htn : t + 3 ≤ n) :
    piR_Phi P t = (cpl_a P 2 t - cpl_d P 2 (t + 1)) - (cpl_a P 1 t - cpl_d P 1 (t + 1)) := by
  unfold piR_Phi cpl_a cpl_d
  rw [cpl_hd_tl (by omega)]
  ring

theorem cpl_pair (P : Pattern (eight hm hn)) (j t : ℕ) :
    cpl_a P j t + cpl_d P j t = cpl_pi P j t := by
  unfold cpl_a cpl_d cpl_pi
  rw [add_comm]
  exact hubR_rho_pair P _ _ _ _

/-- **Complement.** The ends `E(B₁, b₂)` and `E(B₁, b₁)` lie on opposite sides of `A₀`, so
`π₁(t) = 2 - π(t)`. -/
theorem cpl_pi_compl (P : Pattern (eight hm hn)) {t : ℕ} (ht : 3 ≤ t) (htn : t + 2 ≤ n) :
    cpl_pi P 1 t = 2 - xfAlt_pi P t := by
  have h21 : (eight hm hn).tl (xfAlt_B m hn 2) = (eight hm hn).hd (xfAlt_B m hn 1) :=
    (cpl_hd_tl (by omega)).symm
  have hp := hubR_left_pair P (xfAlt_A0 hm n) (xfAlt_B m hn 1)
  have tot := P.lt_total (xfAlt_A0 hm n) (xfAlt_B m hn t) (xfAlt_B m hn 1)
    (indep_comm.mp (piR_indep_A0 (by omega) (by omega)))
    (indep_comm.mp (piR_indep_A0 (by omega) (by omega))) (piR_B_ne (by omega) (by omega) (by omega))
  have asy : P.lt (xfAlt_A0 hm n) (xfAlt_B m hn t) (xfAlt_B m hn 1) = true →
      P.lt (xfAlt_A0 hm n) (xfAlt_B m hn 1) (xfAlt_B m hn t) = false := by
    intro h1
    cases h2 : P.lt (xfAlt_A0 hm n) (xfAlt_B m hn 1) (xfAlt_B m hn t)
    · rfl
    · have h3 := P.lt_trans _ _ _ _ h1 h2
      rw [P.lt_irrefl] at h3
      exact absurd h3 Bool.false_ne_true
  unfold cpl_pi xfAlt_pi
  rw [h21]
  by_cases a : hubR_Left P (xfAlt_A0 hm n) (xfAlt_B m hn 1) ((eight hm hn).tl (xfAlt_B m hn 1))
  · have a' := hp.mp a
    rcases tot with c | c
    · simp [a, a', c, asy c]
    · have c' : P.lt (xfAlt_A0 hm n) (xfAlt_B m hn t) (xfAlt_B m hn 1) = false := by
        cases h : P.lt (xfAlt_A0 hm n) (xfAlt_B m hn t) (xfAlt_B m hn 1)
        · rfl
        · rw [asy h] at c
          exact absurd c Bool.false_ne_true
      simp [a, a', c, c']
  · have a' : hubR_Left P (xfAlt_A0 hm n) (xfAlt_B m hn 1) ((eight hm hn).hd (xfAlt_B m hn 1)) :=
      not_not.mp (fun h => a (hp.mpr h))
    rcases tot with c | c
    · simp [a, a', c, asy c]
    · have c' : P.lt (xfAlt_A0 hm n) (xfAlt_B m hn t) (xfAlt_B m hn 1) = false := by
        cases h : P.lt (xfAlt_A0 hm n) (xfAlt_B m hn t) (xfAlt_B m hn 1)
        · rfl
        · rw [asy h] at c
          exact absurd c Bool.false_ne_true
      simp [a, a', c, c']

/-- **The alternating place sum.** The alternating sum of the place reading values over `3 ≤ t ≤ n
 - 3`, `n` even. -/
theorem cpl_alt (P : Pattern (eight hm hn)) (hev : Even n) (h6 : 6 ≤ n) :
    ∑ t ∈ Finset.Icc 3 (n - 3), (-1 : ℤ) ^ (t + 1) * piR_Phi P t =
      ∑ t ∈ Finset.Icc 3 (n - 3), (-1 : ℤ) ^ (t + 1) * cpl_pi P 2 t
        + ∑ t ∈ Finset.Icc 3 (n - 3), (-1 : ℤ) ^ (t + 1) * xfAlt_pi P t
        - 2 - cpl_d P 2 3 - cpl_d P 2 (n - 2) + cpl_d P 1 3 + cpl_d P 1 (n - 2) := by
  obtain ⟨k, hk⟩ := hev
  have hM : n - 3 = 2 * (k - 3) + 3 := by omega
  have hodd : (-1 : ℤ) ^ (n - 3) = -1 := Odd.neg_one_pow ⟨k - 2, by omega⟩
  have h1 : ∀ t ∈ Finset.Icc 3 (n - 3), (-1 : ℤ) ^ (t + 1) * piR_Phi P t =
      (-1 : ℤ) ^ (t + 1) * (cpl_a P 2 t - cpl_d P 2 (t + 1))
        - (-1 : ℤ) ^ (t + 1) * (cpl_a P 1 t - cpl_d P 1 (t + 1)) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [cpl_Phi_split P (by omega)]
    ring
  have h2 : ∀ t ∈ Finset.Icc 3 (n - 3), (-1 : ℤ) ^ (t + 1) * (cpl_a P 2 t + cpl_d P 2 t) =
      (-1 : ℤ) ^ (t + 1) * cpl_pi P 2 t := by
    intro t _
    rw [cpl_pair]
  have h3 : ∀ t ∈ Finset.Icc 3 (n - 3), (-1 : ℤ) ^ (t + 1) * (cpl_a P 1 t + cpl_d P 1 t) =
      2 * (-1 : ℤ) ^ (t + 1) - (-1 : ℤ) ^ (t + 1) * xfAlt_pi P t := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [cpl_pair, cpl_pi_compl P ht.1 (by omega)]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, cpl_telescope _ _ (by omega),
    cpl_telescope _ _ (by omega), Finset.sum_congr rfl h2, Finset.sum_congr rfl h3,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hM, cpl_sign_sum, ← hM, hodd,
    show n - 3 + 1 = n - 2 by omega]
  ring

/-- **The self-invariant reading at `k = 2`.** Under `CondK2` and `Block P S T` the place reading
 value `Φ(t)` is the self invariant `I(ι(2, t + 1))` read along any cut `A_i`. -/
theorem cpl_K (P : Pattern (eight hm hn)) {S T : Fin m ⊕ Fin n → Prop} (hK : CondK2 P)
    (hB : Block P S T) (hS : ∀ t, S (.inr t)) (hT : ∀ i, T (.inl i)) (i : Fin m) {t : ℕ}
    (ht : 3 ≤ t) (htn : t + 3 ≤ n) : cpl_I P i t = piR_Phi P t := by
  have i1 := piR_indep_A0 (hm := hm) (hn := hn) (show 0 < 1 by omega) (show 1 + 1 < n by omega)
  have i2 := piR_indep_A0 (hm := hm) (hn := hn) (show 0 < 2 by omega) (show 2 + 1 < n by omega)
  have it := piR_indep_A0 (hm := hm) (hn := hn) (show 0 < t by omega) (show t + 1 < n by omega)
  have it' := piR_indep_A0 (hm := hm) (hn := hn) (show 0 < t + 1 by omega)
    (show t + 1 + 1 < n by omega)
  have hzw : (eight hm hn).tl (xfAlt_B m hn 2) ≠ (eight hm hn).tl (xfAlt_B m hn (t + 1)) := by
    rw [xfAlt_tl_B (by omega) (by omega), xfAlt_tl_B (by omega) (by omega)]
    simp only [ne_eq, Sum.inr.injEq, Fin.mk.injEq]
    omega
  rw [← piR_eight P ht htn, ← selfInv_eq_rhs P hK hzw ⟨i2.2.1, i2.2.2.1⟩ ⟨it'.2.1, it'.2.2.1⟩
    (piR_B_ne (by omega) (by omega) (by omega)) (Or.inr (cpl_hd_tl (by omega)).symm)
    (Or.inl rfl) (piR_B_ne (by omega) (by omega) (by omega))
    (Or.inr (cpl_hd_tl (by omega)).symm) (Or.inl rfl)]
  unfold cpl_I
  exact selfInv_cut_free P hB (hT i) (hT _) (hS _) (hS _) (hS _) (hS _)
    (xfAlt_indep_B (by omega) (by omega) i) i1 (xfAlt_indep_B (by omega) (by omega) i) i2
    (xfAlt_indep_B (by omega) (by omega) i) it (xfAlt_indep_B (by omega) (by omega) i) it'

/-- **The coupling identity.** Under `CondK2` and `Block P S T`, `n` even, `n ≥ 6`, `A_i` an interior
 cut: the alternating functional of `<_{A₀}` against `B₂` is fixed by the self data of `B` (the
 invariants `I` and `L`) and six boundary readings along `A₀`. -/
theorem cpl_sum (P : Pattern (eight hm hn)) {S T : Fin m ⊕ Fin n → Prop} (hK : CondK2 P)
    (hB : Block P S T) (hS : ∀ t, S (.inr t)) (hT : ∀ i, T (.inl i)) {i : Fin m}
    (hi : i.val ≠ 0) (hi' : (RankParity.nxt i).val ≠ 0) (hev : Even n) (h6 : 6 ≤ n) :
    ∑ t ∈ Finset.Icc 3 (n - 3), (-1 : ℤ) ^ (t + 1) * cpl_I P i t =
      ∑ t ∈ Finset.Icc 3 (n - 3), (-1 : ℤ) ^ (t + 1) * cpl_pi P 2 t
        + ∑ y ∈ Finset.Icc 3 (n - 2), (-1 : ℤ) ^ y * xfAlt_IH P i y
        + xfAlt_rho P ((eight hm hn).hd (xfAlt_B m hn 2)) 2
        + xfAlt_rho P ((eight hm hn).tl (xfAlt_B m hn (n - 2))) (n - 2)
        - 2 - cpl_d P 2 3 - cpl_d P 2 (n - 2) + cpl_d P 1 3 + cpl_d P 1 (n - 2) := by
  have hI : ∀ t ∈ Finset.Icc 3 (n - 3), (-1 : ℤ) ^ (t + 1) * cpl_I P i t =
      (-1 : ℤ) ^ (t + 1) * piR_Phi P t := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [cpl_K P hK hB hS hT i ht.1 (by omega)]
  rw [Finset.sum_congr rfl hI, cpl_alt P hev h6, xfAlt_sum P hK hB hS hT hi hi' hev h6]
  ring

end Eight

end ConwayThrackle.Gen.EightHub
