import ConwayThrackle.EightCplAll

set_option autoImplicit false

/-!
# The mirrored alternating sum: the hub equations at `b_{n-1}` on the figure-eight

* `cplc_telescope` (telescoping from index 2, algebra).
* `cplc_hubM`: under `CondK2` and `Block P S T`, `(I + H)'(b_{n-1}, b_y)` along `A_i` equals
  `ρ'(B_{y-1}, b_y) - ρ'(B_y, b_y)`, `ρ'(B_t, w) = hubR_rho P A₀ b_{n-1} w B_{n-2} B_t`. At `y = n -
  3` its last term reads the bit `[B_{n-3} <_{A₀} B_{n-2}]`, which no equation of the vertex-chord law
  reads (`cplc_free`): the bit is coupled to the self data of `B` by (K2) at this hub instance.
* `cplc_sumM_of_hub`, `cplc_sumM` (the mirrored alternating sum): for `n` even, `n ≥ 6`,
  `Σ_{y=2}^{n-3} (-1)^y (I + H)'(b_{n-1}, b_y) = ρ'(B₁, b₂) + ρ'(B_{n-3}, b_{n-3}) + Σ_{t=2}^{n-4}
  (-1)^{t+1} π'(t)`, `π'(t)` the place of `B_t` against `B_{n-2}` in `<_{A₀}` read by the side of
  `E(B_{n-2}, b_{n-1})` (`hubR_rho_pair`).

Laws in every even size `n ≥ 6` and every `m ≥ 3`; no hypothesis on `ρ₀`, (c) or the span of the
cross per-vertex family.
-/

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Gen ConwayThrackle.Glue

/-- **Telescoping from index 2.** `Σ_{y=2}^{M} (-1)^y (a(y-1) - b(y)) = a(1) + (-1)^{M+1} b(M) +
 Σ_{t=2}^{M-1} (-1)^{t+1} (a(t) + b(t))`. -/
theorem cplc_telescope (a b : ℕ → ℤ) {M : ℕ} (hM : 2 ≤ M) :
    ∑ y ∈ Finset.Icc 2 M, (-1 : ℤ) ^ y * (a (y - 1) - b y) =
      a 1 + (-1) ^ (M + 1) * b M +
        ∑ t ∈ Finset.Icc 2 (M - 1), (-1 : ℤ) ^ (t + 1) * (a t + b t) := by
  induction M, hM using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, Finset.Icc_eq_empty (by omega),
      Finset.sum_empty]
    norm_num
    ring
  | succ k hk ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_Icc_succ_top (by omega), ih, show j + 1 + 1 - 1 = j + 1 by omega,
      Finset.sum_Icc_succ_top (by omega : 2 ≤ j + 1), show j + 1 - 1 = j by omega]
    ring

section Eight

variable {m n : ℕ} {hm : 3 ≤ m} {hn : 3 ≤ n}

/-- `ρ'(B_t, w)`: the hub reading contribution of `E(B_t, w)` along `A₀` at the mirror hub vertex
 `b_{n-1}`, against `B_{n-2}`. -/
def cplc_rhoM (P : Pattern (eight hm hn)) (w : Fin m ⊕ Fin n) (t : ℕ) : ℤ :=
  hubR_rho P (xfAlt_A0 hm n) ((eight hm hn).tl (xfAlt_B m hn (n - 1))) w
    (xfAlt_B m hn (n - 2)) (xfAlt_B m hn t)

/-- `π'(t)`: the place of `B_t` against `B_{n-2}` in `<_{A₀}`, read by the side of
`E(B_{n-2}, b_{n-1})`. -/
def cplc_piM (P : Pattern (eight hm hn)) (t : ℕ) : ℤ :=
  if hubR_Left P (xfAlt_A0 hm n) (xfAlt_B m hn (n - 2))
      ((eight hm hn).tl (xfAlt_B m hn (n - 1))) then
    (if P.lt (xfAlt_A0 hm n) (xfAlt_B m hn t) (xfAlt_B m hn (n - 2)) = true then 1 else 0)
  else 1 + (if P.lt (xfAlt_A0 hm n) (xfAlt_B m hn (n - 2)) (xfAlt_B m hn t) = true then 1 else 0)

/-- `(I + H)'(b_{n-1}, b_y)` read along the cut `A_i`. -/
def cplc_IHM (P : Pattern (eight hm hn)) (i : Fin m) (y : ℕ) : ℤ :=
  selfInv P (.inl i) ((eight hm hn).tl (xfAlt_B m hn (n - 1)))
      ((eight hm hn).tl (xfAlt_B m hn y)) (xfAlt_B m hn (n - 1)) (xfAlt_B m hn (n - 2))
      (xfAlt_B m hn (y - 1)) (xfAlt_B m hn y)
    + (hubTerm P (.inl i) ((eight hm hn).tl (xfAlt_B m hn (n - 1)))
        ((eight hm hn).tl (xfAlt_B m hn y)) (xfAlt_B m hn (n - 1)) (xfAlt_B m hn (y - 1))
        (epsIn (eight hm hn) (xfAlt_B m hn (n - 1)) ((eight hm hn).tl (xfAlt_B m hn (n - 1))))
        (epsIn (eight hm hn) (xfAlt_B m hn (y - 1)) ((eight hm hn).tl (xfAlt_B m hn y)))
      + hubTerm P (.inl i) ((eight hm hn).tl (xfAlt_B m hn (n - 1)))
        ((eight hm hn).tl (xfAlt_B m hn y)) (xfAlt_B m hn (n - 1)) (xfAlt_B m hn y)
        (epsIn (eight hm hn) (xfAlt_B m hn (n - 1)) ((eight hm hn).tl (xfAlt_B m hn (n - 1))))
        (epsOut (eight hm hn) (xfAlt_B m hn y) ((eight hm hn).tl (xfAlt_B m hn y))))

theorem cplc_not_indep_Bl : ¬ (eight hm hn).Indep (xfAlt_B m hn (n - 1)) (xfAlt_A0 hm n) := by
  rw [xfAlt_B_eq (by omega), xfAlt_A0, indep_rl]
  simp [CrossI, AtHub, RankParity.nxt, Nat.sub_add_cancel (show 1 ≤ n by omega)]

theorem cplc_not_inc_Bl :
    ¬ (eight hm hn).Incident (xfAlt_B m hn (n - 1)) ((eight hm hn).hd (xfAlt_A0 hm n)) := by
  rw [xfAlt_B_eq (by omega)]
  change ¬ (eight hm hn).Incident _ (.inl (RankParity.nxt _))
  rw [inc_rl]
  simp [RankParity.nxt, Nat.mod_eq_of_lt (show 1 < m by omega)]

theorem cplc_indep_Bl {i : Fin m} (hi : i.val ≠ 0) (hi' : (RankParity.nxt i).val ≠ 0) :
    (eight hm hn).Indep (xfAlt_B m hn (n - 1)) (.inl i) := by
  rw [xfAlt_B_eq (by omega), indep_rl]
  simp only [CrossI, AtHub]
  tauto

theorem cplc_tl_Bl :
    (eight hm hn).tl (xfAlt_B m hn (n - 1)) = (eight hm hn).hd (xfAlt_B m hn (n - 2)) := by
  rw [xfAlt_tl_B (by omega) (by omega), xfAlt_hd_B (by omega)]
  congr 2
  omega

/-- **The mirror hub equation `(b_{n-1}, b_y)`** (`hubR_hub_eq` with `e₁ = B_{n-1}` at the tail
of `A₀`, `e₂ = B_{n-2}`), for `2 ≤ y ≤ n - 3`:
`(I + H)'(b_{n-1}, b_y) = ρ'(B_{y-1}, hd B_{y-1}) - ρ'(B_y, tl B_y)`. -/
theorem cplc_hubM (P : Pattern (eight hm hn)) {S T : Fin m ⊕ Fin n → Prop} (hK : CondK2 P)
    (hB : Block P S T) (hS : ∀ t, S (.inr t)) (hT : ∀ i, T (.inl i)) {i : Fin m}
    (hi : i.val ≠ 0) (hi' : (RankParity.nxt i).val ≠ 0) {y : ℕ} (hy : 2 ≤ y) (hy' : y + 3 ≤ n) :
    cplc_IHM P i y =
      cplc_rhoM P ((eight hm hn).hd (xfAlt_B m hn (y - 1))) (y - 1)
        - cplc_rhoM P ((eight hm hn).tl (xfAlt_B m hn y)) y := by
  have hw : (eight hm hn).hd (xfAlt_B m hn (y - 1)) = (eight hm hn).tl (xfAlt_B m hn y) := by
    rw [xfAlt_hd_B (by omega), xfAlt_tl_B (by omega) (by omega)]
    congr 2
    omega
  rw [hw, cplc_IHM]
  unfold cplc_rhoM
  have hz : (eight hm hn).tl (xfAlt_B m hn (n - 1)) = .inr ⟨n - 1, by omega⟩ :=
    xfAlt_tl_B (by omega) (by omega)
  have hwy : (eight hm hn).tl (xfAlt_B m hn y) = .inr ⟨y, by omega⟩ :=
    xfAlt_tl_B (by omega) (by omega)
  symm
  refine hubR_hub_eq P hK hB (hT _) (hT _) ?s₁ ?s₂ ?t₁ ?t₂ ?hzw ?hz₀ ?hw₀ ?h12 ?he₁ ?he₂ ?k12
    ?hf₁ ?hf₂ cplc_not_indep_Bl cplc_not_inc_Bl ?ne₁ (cplc_indep_Bl hi hi')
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
  case h12 => exact piR_B_ne (by omega) (by omega) (by omega)
  case he₁ => left; rfl
  case he₂ => right; exact cplc_tl_Bl
  case k12 => exact piR_B_ne (by omega) (by omega) (by omega)
  case hf₁ => right; exact hw.symm
  case hf₂ => left; rfl
  case ne₁ => simp [xfAlt_B, xfAlt_A0]
  case i₂₀ => exact xfAlt_indep_B (by omega) (by omega) _
  case j₁₀ => exact xfAlt_indep_B (by omega) (by omega) _
  case j₂₀ => exact xfAlt_indep_B (by omega) (by omega) _

/-- **The mirrored alternating sum from the mirror hub equations alone** (no (K) hypothesis), `n` even,
 `n ≥ 6`. -/
theorem cplc_sumM_of_hub (P : Pattern (eight hm hn)) (i : Fin m)
    (hH : ∀ y, 2 ≤ y → y + 3 ≤ n → cplc_IHM P i y =
      cplc_rhoM P ((eight hm hn).hd (xfAlt_B m hn (y - 1))) (y - 1)
        - cplc_rhoM P ((eight hm hn).tl (xfAlt_B m hn y)) y)
    (hev : Even n) (h6 : 6 ≤ n) :
    ∑ y ∈ Finset.Icc 2 (n - 3), (-1 : ℤ) ^ y * cplc_IHM P i y =
      cplc_rhoM P ((eight hm hn).hd (xfAlt_B m hn 1)) 1
        + cplc_rhoM P ((eight hm hn).tl (xfAlt_B m hn (n - 3))) (n - 3)
        + ∑ t ∈ Finset.Icc 2 (n - 4), (-1 : ℤ) ^ (t + 1) * cplc_piM P t := by
  set a : ℕ → ℤ := fun t => cplc_rhoM P ((eight hm hn).hd (xfAlt_B m hn t)) t with ha
  set b : ℕ → ℤ := fun t => cplc_rhoM P ((eight hm hn).tl (xfAlt_B m hn t)) t with hb
  have h1 : ∀ y ∈ Finset.Icc 2 (n - 3), (-1 : ℤ) ^ y * cplc_IHM P i y =
      (-1 : ℤ) ^ y * (a (y - 1) - b y) := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    rw [hH y hy.1 (by omega)]
  have h2 : ∀ t ∈ Finset.Icc 2 (n - 3 - 1), (-1 : ℤ) ^ (t + 1) * (a t + b t) =
      (-1 : ℤ) ^ (t + 1) * cplc_piM P t := by
    intro t _
    rw [add_comm (a t)]
    simp only [ha, hb, cplc_rhoM, cplc_piM]
    rw [hubR_rho_pair]
  have hev' : (-1 : ℤ) ^ (n - 3 + 1) = 1 := by
    obtain ⟨k, hk⟩ := hev
    rw [show n - 3 + 1 = 2 * (k - 1) by omega, pow_mul]
    norm_num
  rw [Finset.sum_congr rfl h1, cplc_telescope a b (by omega), Finset.sum_congr rfl h2, hev',
    show n - 3 - 1 = n - 4 by omega]
  ring

/-- **The mirrored alternating sum.** Under `CondK2` and `Block P S T`, `n` even, `n ≥ 6`, `A_i`
 interior: `Σ_{y=2}^{n-3} (-1)^y (I + H)'(b_{n-1}, b_y) = ρ'(B₁, b₂) + ρ'(B_{n-3}, b_{n-3}) +
 Σ_{t=2}^{n-4} (-1)^{t+1} π'(t)`. -/
theorem cplc_sumM (P : Pattern (eight hm hn)) {S T : Fin m ⊕ Fin n → Prop} (hK : CondK2 P)
    (hB : Block P S T) (hS : ∀ t, S (.inr t)) (hT : ∀ i, T (.inl i)) {i : Fin m}
    (hi : i.val ≠ 0) (hi' : (RankParity.nxt i).val ≠ 0) (hev : Even n) (h6 : 6 ≤ n) :
    ∑ y ∈ Finset.Icc 2 (n - 3), (-1 : ℤ) ^ y * cplc_IHM P i y =
      cplc_rhoM P ((eight hm hn).hd (xfAlt_B m hn 1)) 1
        + cplc_rhoM P ((eight hm hn).tl (xfAlt_B m hn (n - 3))) (n - 3)
        + ∑ t ∈ Finset.Icc 2 (n - 4), (-1 : ℤ) ^ (t + 1) * cplc_piM P t :=
  cplc_sumM_of_hub P i (fun _ hy hy' => cplc_hubM P hK hB hS hT hi hi' hy hy') hev h6

end Eight

end ConwayThrackle.Gen.EightHub
