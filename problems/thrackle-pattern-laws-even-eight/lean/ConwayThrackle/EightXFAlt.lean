import ConwayThrackle.EightHubReadPair
import ConwayThrackle.GenGlue

set_option autoImplicit false

/-!
# The alternating hub sum: the alternating sum of the hub equations on the figure-eight

* `xfAlt_telescope` (telescoping, pure algebra): for `a b : ℕ → ℤ` and `M ≥ 3`, `Σ_{y=3}^{M} (-1)^y
  (a(y-1) - b(y))` `= -a(2) + (-1)^{M+1} b(M) + Σ_{t=3}^{M-1} (-1)^{t+1} (a(t) + b(t))`.
* `xfAlt_hub`: the hub equation `(b₁, b_y)` (`hubR_hub_eq`) on the eight, for `3 ≤ y ≤ n-2`: `I + H
  = ρ(B_{y-1}, b_y) - ρ(B_y, b_y)` with `ρ(B_t, w) = hubR_rho P A₀ b₁ w B₁ B_t`.
* `xfAlt_sum_of_hub`: the same identity from the hub equations alone (no (K) hypothesis).
* `xfAlt_sum` (the alternating hub sum): for `n` even, `n ≥ 6`, under `CondK2 P` and `Block P S T`
  (`S` the edges of `B`, `T` the edges of `A`): `Σ_{y=3}^{n-2} (-1)^y (I + H)(b₁, b_y) = -ρ(B₂, b₃)
  - ρ(B_{n-2}, b_{n-2}) + Σ_{t=3}^{n-3} (-1)^{t+1} π(t)`, `π(t) = [B_t <_{A₀} B₁]` if `E(B₁, b₁)` is
  on the left of `A₀`, `1 + [B₁ <_{A₀} B_t]` otherwise (`hubR_rho_pair`): the sides of the interior
  edges drop out.

Laws in every even size `n ≥ 6` and every `m ≥ 3`; no hypothesis on `ρ₀`, (c) or the span of the
cross per-vertex family.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Gen ConwayThrackle.Glue

/-- **Telescoping.** The alternating sum of the differences `a(y-1) - b(y)`: every interior index `t`
 enters with its `a`-term (from `y = t+1`) and its `b`-term (from `y = t`) under one coefficient
 `(-1)^{t+1}`. -/
theorem xfAlt_telescope (a b : ℕ → ℤ) {M : ℕ} (hM : 3 ≤ M) :
    ∑ y ∈ Finset.Icc 3 M, (-1 : ℤ) ^ y * (a (y - 1) - b y) =
      -a 2 + (-1) ^ (M + 1) * b M +
        ∑ t ∈ Finset.Icc 3 (M - 1), (-1 : ℤ) ^ (t + 1) * (a t + b t) := by
  induction M, hM using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, Finset.Icc_eq_empty (by omega),
      Finset.sum_empty]
    norm_num
    ring
  | succ k hk ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_Icc_succ_top (by omega), ih, show j + 1 + 1 - 1 = j + 1 by omega,
      Finset.sum_Icc_succ_top (by omega : 3 ≤ j + 1), show j + 1 - 1 = j by omega]
    ring

/-- The edge `B_t` of the eight (index read mod `n`). -/
def xfAlt_B (m : ℕ) {n : ℕ} (hn : 3 ≤ n) (t : ℕ) : Fin m ⊕ Fin n :=
  .inr ⟨t % n, Nat.mod_lt _ (by omega)⟩

/-- The hub cut `A₀`. -/
def xfAlt_A0 {m : ℕ} (hm : 3 ≤ m) (n : ℕ) : Fin m ⊕ Fin n := .inl ⟨0, by omega⟩

/-- `ρ(B_t, w)`: the hub reading contribution of the leg end `E(B_t, w)` along `A₀`, the arc ending
 at `E(B₁, b₁)`. -/
def xfAlt_rho {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn))
    (w : Fin m ⊕ Fin n) (t : ℕ) : ℤ :=
  hubR_rho P (xfAlt_A0 hm n) ((eight hm hn).tl (xfAlt_B m hn 1)) w (xfAlt_B m hn 1)
    (xfAlt_B m hn t)

/-- `π(t)`: the place of `B_t` against `B₁` in the order `<_{A₀}`, read by the side of
`E(B₁, b₁)` (the right side of `hubR_rho_pair`). -/
def xfAlt_pi {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (t : ℕ) : ℤ :=
  if hubR_Left P (xfAlt_A0 hm n) (xfAlt_B m hn 1) ((eight hm hn).tl (xfAlt_B m hn 1)) then
    (if P.lt (xfAlt_A0 hm n) (xfAlt_B m hn t) (xfAlt_B m hn 1) = true then 1 else 0)
  else 1 + (if P.lt (xfAlt_A0 hm n) (xfAlt_B m hn 1) (xfAlt_B m hn t) = true then 1 else 0)

/-- `(I + H)(b₁, b_y)` read along the cut `A_i`: the invariant `selfInv` and the two hub
terms of `hub_cf` at the instance `(b₁, b_y; B₀, B₁; B_{y-1}, B_y)`. -/
def xfAlt_IH {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn)) (i : Fin m)
    (y : ℕ) : ℤ :=
  selfInv P (.inl i) ((eight hm hn).tl (xfAlt_B m hn 1)) ((eight hm hn).tl (xfAlt_B m hn y))
      (xfAlt_B m hn 0) (xfAlt_B m hn 1) (xfAlt_B m hn (y - 1)) (xfAlt_B m hn y)
    + (hubTerm P (.inl i) ((eight hm hn).tl (xfAlt_B m hn 1))
        ((eight hm hn).tl (xfAlt_B m hn y)) (xfAlt_B m hn 0) (xfAlt_B m hn (y - 1))
        (epsIn (eight hm hn) (xfAlt_B m hn 0) ((eight hm hn).tl (xfAlt_B m hn 1)))
        (epsIn (eight hm hn) (xfAlt_B m hn (y - 1)) ((eight hm hn).tl (xfAlt_B m hn y)))
      + hubTerm P (.inl i) ((eight hm hn).tl (xfAlt_B m hn 1))
        ((eight hm hn).tl (xfAlt_B m hn y)) (xfAlt_B m hn 0) (xfAlt_B m hn y)
        (epsIn (eight hm hn) (xfAlt_B m hn 0) ((eight hm hn).tl (xfAlt_B m hn 1)))
        (epsOut (eight hm hn) (xfAlt_B m hn y) ((eight hm hn).tl (xfAlt_B m hn y))))

theorem xfAlt_B_eq {m n : ℕ} {hn : 3 ≤ n} {t : ℕ} (ht : t < n) :
    xfAlt_B m hn t = .inr ⟨t, ht⟩ := by
  unfold xfAlt_B
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt ht)

theorem xfAlt_tl_B {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n} {t : ℕ} (h0 : 0 < t) (ht : t < n) :
    (eight hm hn).tl (xfAlt_B m hn t) = .inr ⟨t, ht⟩ := by
  rw [xfAlt_B_eq ht]
  exact vB_of_ne _ (by simp; omega)

theorem xfAlt_hd_B {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n} {t : ℕ} (ht : t + 1 < n) :
    (eight hm hn).hd (xfAlt_B m hn t) = .inr ⟨t + 1, ht⟩ := by
  rw [xfAlt_B_eq (by omega)]
  change vB _ (RankParity.nxt _) = _
  have : (RankParity.nxt (⟨t, by omega⟩ : Fin n)) = ⟨t + 1, ht⟩ := by
    ext; simp [RankParity.nxt, Nat.mod_eq_of_lt ht]
  rw [this]
  exact vB_of_ne _ (by simp)

theorem xfAlt_indep_B {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n} {t : ℕ} (h0 : 0 < t) (ht : t + 1 < n)
    (i : Fin m) :
    (eight hm hn).Indep (xfAlt_B m hn t) (.inl i) := by
  rw [xfAlt_B_eq (by omega), indep_rl]
  simp only [CrossI, AtHub, RankParity.nxt, Nat.mod_eq_of_lt ht]
  omega

theorem xfAlt_indep_B0 {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n} {i : Fin m} (hi : i.val ≠ 0)
    (hi' : (RankParity.nxt i).val ≠ 0) :
    (eight hm hn).Indep (xfAlt_B m hn 0) (.inl i) := by
  rw [xfAlt_B_eq (by omega), indep_rl]
  simp only [CrossI, AtHub]
  tauto

theorem xfAlt_not_indep_B0 {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n} :
    ¬ (eight hm hn).Indep (xfAlt_B m hn 0) (xfAlt_A0 hm n) := by
  rw [xfAlt_B_eq (by omega), xfAlt_A0, indep_rl]
  simp [CrossI, AtHub]

theorem xfAlt_not_inc_B0 {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n} :
    ¬ (eight hm hn).Incident (xfAlt_B m hn 0) ((eight hm hn).hd (xfAlt_A0 hm n)) := by
  rw [xfAlt_B_eq (by omega)]
  change ¬ (eight hm hn).Incident _ (.inl (RankParity.nxt _))
  rw [inc_rl]
  simp [RankParity.nxt, Nat.mod_eq_of_lt (show 1 < m by omega)]

/-- **The hub equation `(b₁, b_y)` on the eight** (`hubR_hub_eq` with the cut `A_i`):
`(I + H)(b₁, b_y) = ρ(B_{y-1}, hd B_{y-1}) - ρ(B_y, tl B_y)` for `3 ≤ y ≤ n - 2`. -/
theorem xfAlt_hub {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn))
    {S T : Fin m ⊕ Fin n → Prop} (hK : CondK2 P) (hB : Block P S T)
    (hS : ∀ t, S (.inr t)) (hT : ∀ i, T (.inl i)) {i : Fin m} (hi : i.val ≠ 0)
    (hi' : (RankParity.nxt i).val ≠ 0) {y : ℕ} (hy : 3 ≤ y) (hy' : y + 2 ≤ n) :
    xfAlt_IH P i y =
      xfAlt_rho P ((eight hm hn).hd (xfAlt_B m hn (y - 1))) (y - 1)
        - xfAlt_rho P ((eight hm hn).tl (xfAlt_B m hn y)) y := by
  have hw : (eight hm hn).hd (xfAlt_B m hn (y - 1)) = (eight hm hn).tl (xfAlt_B m hn y) := by
    rw [xfAlt_hd_B (by omega), xfAlt_tl_B (by omega) (by omega)]
    congr 2
    omega
  rw [hw, xfAlt_IH]
  unfold xfAlt_rho
  have hz : (eight hm hn).tl (xfAlt_B m hn 1) = .inr ⟨1, by omega⟩ :=
    xfAlt_tl_B (by omega) (by omega)
  have hwy : (eight hm hn).tl (xfAlt_B m hn y) = .inr ⟨y, by omega⟩ :=
    xfAlt_tl_B (by omega) (by omega)
  symm
  refine hubR_hub_eq P hK hB (hT _) (hT _) ?s₁ ?s₂ ?t₁ ?t₂ ?hzw ?hz₀ ?hw₀ ?h12 ?he₁ ?he₂ ?k12
    ?hf₁ ?hf₂ xfAlt_not_indep_B0 ?nY ?ne₁ (xfAlt_indep_B0 hi hi')
    ?i₂₀ (xfAlt_indep_B (by omega) (by omega) i) ?j₁₀ (xfAlt_indep_B (by omega) (by omega) i)
    ?j₂₀ (xfAlt_indep_B (by omega) (by omega) i)
  case s₁ => exact hS _
  case s₂ => exact hS _
  case t₁ => exact hS _
  case t₂ => exact hS _
  case hzw =>
    rw [hz, hwy]
    simp only [ne_eq, Sum.inr.injEq, Fin.mk.injEq]
    omega
  case hz₀ =>
    rw [hz]
    simp [Off, xfAlt_A0, eight, tlE, hdE]
  case hw₀ =>
    rw [hwy]
    simp [Off, xfAlt_A0, eight, tlE, hdE]
  case h12 => simp [xfAlt_B, Nat.mod_eq_of_lt (show 1 < n by omega)]
  case he₁ =>
    right
    rw [hz, xfAlt_hd_B (by omega)]
  case he₂ => left; rfl
  case k12 =>
    rw [xfAlt_B_eq (by omega), xfAlt_B_eq (by omega)]
    simp only [ne_eq, Sum.inr.injEq, Fin.mk.injEq]
    omega
  case hf₁ => right; exact hw.symm
  case hf₂ => left; rfl
  case nY => exact xfAlt_not_inc_B0
  case ne₁ => simp [xfAlt_B, xfAlt_A0]
  case i₂₀ => exact xfAlt_indep_B (t := 1) (by omega) (by omega) _
  case j₁₀ => exact xfAlt_indep_B (by omega) (by omega) _
  case j₂₀ => exact xfAlt_indep_B (by omega) (by omega) _

/-- **The alternating hub sum from the hub equations alone.** For any pattern on the eight (no (K)
 hypothesis): if the hub equations `(b₁, b_y)` hold along the cut `A_i` for `3 ≤ y ≤ n - 2`, then,
 `n` even, `Σ (-1)^y (I + H)(b₁, b_y) = -ρ(B₂, b₃) - ρ(B_{n-2}, b_{n-2}) + Σ_{t=3}^{n-3} (-1)^{t+1}
 π(t)`. The identity is the telescoping and the two-ends law `hubR_rho_pair`; it reads
 no further entry of the table. -/
theorem xfAlt_sum_of_hub {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn))
    (i : Fin m) (hH : ∀ y, 3 ≤ y → y + 2 ≤ n → xfAlt_IH P i y =
      xfAlt_rho P ((eight hm hn).hd (xfAlt_B m hn (y - 1))) (y - 1)
        - xfAlt_rho P ((eight hm hn).tl (xfAlt_B m hn y)) y)
    (hev : Even n) (h6 : 6 ≤ n) :
    ∑ y ∈ Finset.Icc 3 (n - 2), (-1 : ℤ) ^ y * xfAlt_IH P i y =
      -xfAlt_rho P ((eight hm hn).hd (xfAlt_B m hn 2)) 2
        - xfAlt_rho P ((eight hm hn).tl (xfAlt_B m hn (n - 2))) (n - 2)
        + ∑ t ∈ Finset.Icc 3 (n - 3), (-1 : ℤ) ^ (t + 1) * xfAlt_pi P t := by
  set a : ℕ → ℤ := fun t => xfAlt_rho P ((eight hm hn).hd (xfAlt_B m hn t)) t with ha
  set b : ℕ → ℤ := fun t => xfAlt_rho P ((eight hm hn).tl (xfAlt_B m hn t)) t with hb
  have h1 : ∀ y ∈ Finset.Icc 3 (n - 2), (-1 : ℤ) ^ y * xfAlt_IH P i y =
      (-1 : ℤ) ^ y * (a (y - 1) - b y) := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    rw [hH y hy.1 (by omega)]
  have h2 : ∀ t ∈ Finset.Icc 3 (n - 2 - 1), (-1 : ℤ) ^ (t + 1) * (a t + b t) =
      (-1 : ℤ) ^ (t + 1) * xfAlt_pi P t := by
    intro t _
    rw [add_comm (a t)]
    simp only [ha, hb, xfAlt_rho, xfAlt_pi]
    rw [hubR_rho_pair]
  have hodd : (-1 : ℤ) ^ (n - 2 + 1) = -1 := by
    obtain ⟨k, hk⟩ := hev
    rw [show n - 2 + 1 = 2 * (k - 1) + 1 by omega, pow_succ, pow_mul]
    norm_num
  rw [Finset.sum_congr rfl h1, xfAlt_telescope a b (by omega), Finset.sum_congr rfl h2, hodd,
    show n - 2 - 1 = n - 3 by omega]
  ring

/-- **The alternating hub sum.** The alternating sum of the hub equations `(b₁, b_y)`, `3 ≤ y ≤ n - 2`,
 on the eight with `n` even, under `CondK2` and `Block P S T`: `Σ (-1)^y (I + H)(b₁, b_y) = -ρ(B₂,
 b₃) - ρ(B_{n-2}, b_{n-2}) + Σ_{t=3}^{n-3} (-1)^{t+1} π(t)`. -/
theorem xfAlt_sum {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n} (P : Pattern (eight hm hn))
    {S T : Fin m ⊕ Fin n → Prop} (hK : CondK2 P) (hB : Block P S T)
    (hS : ∀ t, S (.inr t)) (hT : ∀ i, T (.inl i)) {i : Fin m} (hi : i.val ≠ 0)
    (hi' : (RankParity.nxt i).val ≠ 0) (hev : Even n) (h6 : 6 ≤ n) :
    ∑ y ∈ Finset.Icc 3 (n - 2), (-1 : ℤ) ^ y * xfAlt_IH P i y =
      -xfAlt_rho P ((eight hm hn).hd (xfAlt_B m hn 2)) 2
        - xfAlt_rho P ((eight hm hn).tl (xfAlt_B m hn (n - 2))) (n - 2)
        + ∑ t ∈ Finset.Icc 3 (n - 3), (-1 : ℤ) ^ (t + 1) * xfAlt_pi P t :=
  xfAlt_sum_of_hub P i (fun _ hy hy' => xfAlt_hub P hK hB hS hT hi hi' hy hy') hev h6

end ConwayThrackle.Gen.EightHub
