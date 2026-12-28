import HadwigerAndPlane.CapCosetPlaneMass

set_option autoImplicit false

/-!
# Starts along directions taken off the sumsets `T_d + T_d`, and the sparse law

For a cap `S` in a finite
ZMod 2-module `V`, `T_d = S ∩ (S + d)`; a direction `d` is outer when `d ≠ 0` and `d ∉ S`.

* `capSumset S d`: the sumset `T_d + T_d`, which holds every plane through `d`.
* `le_cm_of_cap_of_sumset_directions`: outer directions with `|T_d + T_d| ≤ Δ` and
  `|T_d| ≤ 2 l`, taken one at a time off the sumsets of those already taken, carry
  pairwise plane-free starts; `k (Δ + 1) ≤ |O|`, `4 t ≤ |V|` and
  `t |V| ≤ k (|S| - l) (|V| - 4 t)` give `t ≤ cm (capGraph S)`, in every dimension.
* `two_pow_le_eight_mul_cm_of_sumset_directions`: for `3 ≤ n` and `|V| = 2 ^ n`,
  `(2 ^ n + 2 |S|) (Δ + 1) ≤ (2 |S| - 2) |O|` gives `2 ^ n ≤ 8 cm`.
* `two_pow_le_eight_mul_cm_of_sparse`: for `3 ≤ n` and `|V| = 2 ^ n`,
  `8 |S| ^ 4 ≤ (2 ^ n) ^ 3` gives `2 ^ n ≤ 8 cm`.

No enumeration: a fresh direction by a count against a union of sumsets, a translate of least
overlap, and the greedy law of `CapCliqueGreedy.lean` with parameters given by formulas in
`|S|` and `n`.
-/

namespace HadwigerAndPlane

open Finset

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- The sumset `T_d + T_d` of `T_d = S ∩ (S + d)`. -/
def capSumset [DecidableEq V] (S : Finset V) (d : V) : Finset V :=
  ((S.filter fun x => x + d ∈ S) ×ˢ (S.filter fun x => x + d ∈ S)).image fun p => p.1 + p.2

/-- A direction off `T_d + T_d` carries no plane with `d`. -/
theorem capPlanes_eq_empty_of_notMem_capSumset [DecidableEq V] {S : Finset V} {d e : V}
    (he : e ∉ capSumset S d) : capPlanes S d e = ∅ :=
  capPlanes_eq_empty_of_notMem_sumset (X := capSumset S d)
    (fun a ha b hb => mem_image.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, rfl⟩) he

/-- Starts along outer directions taken one at a time off the sumsets of the directions already
taken: with `|T_d + T_d| ≤ Δ` and `|T_d| ≤ 2 l` on `O`, `k (Δ + 1) ≤ |O|`,
`4 t ≤ |V|` and `t |V| ≤ k (|S| - l) (|V| - 4 t)` give `t ≤ cm (capGraph S)`. -/
theorem le_cm_of_cap_of_sumset_directions [Fintype V] [DecidableEq V] {S O : Finset V}
    {t k l Δ : ℕ} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (hO : ∀ d ∈ O, d ≠ 0 ∧ d ∉ S)
    (hΔ : ∀ d ∈ O, (capSumset S d).card ≤ Δ)
    (hT : ∀ d ∈ O, (S.filter fun x => x + d ∈ S).card ≤ 2 * l)
    (hk : k * (Δ + 1) ≤ O.card) (h4t : 4 * t ≤ Fintype.card V)
    (hmain : t * Fintype.card V ≤ k * (S.card - l) * (Fintype.card V - 4 * t)) :
    t ≤ connectedMatchingNumber (capGraph S) := by
  have hstep : ∀ i, i ≤ k → ∃ P : Finset (V × V), IsPairFamily S O P ∧
      (P.image Prod.snd).card ≤ i ∧
      (t ≤ P.card ∨ i * (S.card - l) * (Fintype.card V - 4 * t) ≤
        Fintype.card V * P.card) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨∅, ⟨fun p hp => absurd hp (notMem_empty p),
        fun p hp => absurd hp (notMem_empty p)⟩, by simp, Or.inr (by simp)⟩
    | succ i ih =>
      intro hi
      obtain ⟨P, hP, hPi, hPt⟩ := ih (Nat.le_of_succ_le hi)
      by_cases htP : t ≤ P.card
      · exact ⟨P, hP, hPi.trans (Nat.le_succ i), Or.inl htP⟩
      have hPt' := hPt.resolve_left htP
      set F : Finset V := (P.image Prod.snd).biUnion fun d => insert d (capSumset S d)
      have hFc : F.card ≤ i * (Δ + 1) := by
        calc F.card ≤ ∑ d ∈ P.image Prod.snd, (insert d (capSumset S d)).card :=
              card_biUnion_le
          _ ≤ ∑ _d ∈ P.image Prod.snd, (Δ + 1) := sum_le_sum fun d hd => by
              obtain ⟨p, hp, rfl⟩ := mem_image.1 hd
              exact (card_insert_le _ _).trans (Nat.add_le_add_right (hΔ _ (hP.1 p hp)) 1)
          _ = (P.image Prod.snd).card * (Δ + 1) := by rw [sum_const, smul_eq_mul]
          _ ≤ i * (Δ + 1) := Nat.mul_le_mul_right _ hPi
      have hlt : F.card < O.card := by
        have h1 : i * (Δ + 1) < (i + 1) * (Δ + 1) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self i) (Nat.succ_pos Δ)
        have h2 : (i + 1) * (Δ + 1) ≤ k * (Δ + 1) := Nat.mul_le_mul_right _ hi
        omega
      obtain ⟨e, heO, heF⟩ := exists_mem_notMem_of_card_lt_card hlt
      obtain ⟨L, R, hRS, hRe, hRL, hTL, -⟩ := exists_half (S := S) (hO e heO).1
      have hLl : L.card ≤ l := by
        have := hT e heO
        omega
      obtain ⟨P', hP', -, hnew, -, hgrow⟩ := exists_insert_start_growth hcap hP heO hRS hRe
      have hfree : ∀ p ∈ P, capPlanes S p.2 e = ∅ := fun p hp =>
        capPlanes_eq_empty_of_notMem_capSumset fun h =>
          heF (mem_biUnion.2 ⟨p.2, mem_image_of_mem _ hp, mem_insert_of_mem h⟩)
      rw [sum_four_add_card_capPlanes_eq P e hfree] at hgrow
      refine ⟨P', hP', ?_, Or.inr ?_⟩
      · have hsub : P'.image Prod.snd ⊆ insert e (P.image Prod.snd) := by
          intro d hd
          obtain ⟨p, hp, rfl⟩ := mem_image.1 hd
          by_cases hpP : p ∈ P
          · exact mem_insert_of_mem (mem_image_of_mem _ hpP)
          · rw [hnew p hp hpP]
            exact mem_insert_self _ _
        exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ hPi))
      · have hr : S.card - l ≤ R.card := by omega
        have hu : 4 * P.card + (Fintype.card V - 4 * t) ≤ Fintype.card V := by omega
        have h1 : R.card * (4 * P.card + (Fintype.card V - 4 * t)) ≤
            R.card * Fintype.card V := Nat.mul_le_mul_left _ hu
        have h2 : (S.card - l) * (Fintype.card V - 4 * t) ≤
            R.card * (Fintype.card V - 4 * t) := Nat.mul_le_mul_right _ hr
        have e1 : (i + 1) * (S.card - l) * (Fintype.card V - 4 * t) =
            i * (S.card - l) * (Fintype.card V - 4 * t) +
              (S.card - l) * (Fintype.card V - 4 * t) := by ring
        have e2 : Fintype.card V * (P.card + R.card) =
            Fintype.card V * P.card + R.card * Fintype.card V := by ring
        have e3 : R.card * (4 * P.card + (Fintype.card V - 4 * t)) =
            R.card * (4 * P.card) + R.card * (Fintype.card V - 4 * t) := by ring
        rw [e1]
        rw [e2] at hgrow
        rw [e3] at h1
        omega
  obtain ⟨P, hP, -, hPt⟩ := hstep k le_rfl
  have hV0 : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨0⟩
  have htP : t ≤ P.card := by
    rcases hPt with h | h
    · exact h
    · have h' : Fintype.card V * t ≤ Fintype.card V * P.card := by
        rw [mul_comm]
        exact hmain.trans h
      exact Nat.le_of_mul_le_mul_left h' hV0
  exact htP.trans (le_cm_of_pairFamily hO hP)

/-- The law in every dimension on the side of concentrated planes: for `3 ≤ n` and
`|V| = 2 ^ n`, outer directions `O` with `|T_d + T_d| ≤ Δ` and
`(2 ^ n + 2 |S|) (Δ + 1) ≤ (2 |S| - 2) |O|` give `2 ^ n ≤ 8 cm (capGraph S)`. -/
theorem two_pow_le_eight_mul_cm_of_sumset_directions [Fintype V] [DecidableEq V]
    {S O : Finset V} {n Δ : ℕ} (hn : 3 ≤ n) (hV : Fintype.card V = 2 ^ n)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (hO : ∀ d ∈ O, d ≠ 0 ∧ d ∉ S)
    (hΔ : ∀ d ∈ O, (capSumset S d).card ≤ Δ)
    (hmain : (2 ^ n + 2 * S.card) * (Δ + 1) ≤ (2 * S.card - 2) * O.card) :
    2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S) := by
  obtain ⟨t, ht⟩ : ∃ t, 2 ^ n = 8 * t := ⟨2 ^ (n - 3), by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, Nat.add_sub_cancel' hn]⟩
  obtain ⟨k, hk_eq⟩ : ∃ k, O.card / (Δ + 1) = k := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod' O.card (Δ + 1)
  have hmod := Nat.mod_lt O.card (show 0 < Δ + 1 by omega)
  rw [hk_eq] at hdm
  have hk : k * (Δ + 1) ≤ O.card := by omega
  have hOk : O.card < (k + 1) * (Δ + 1) := by
    rw [add_mul, one_mul]
    omega
  have hkh : 2 * t ≤ k * (S.card / 2) := by
    by_contra hcon
    have h4h : 2 * S.card - 2 ≤ 4 * (S.card / 2) := by omega
    have h2h : 4 * (S.card / 2) ≤ 2 * S.card := by omega
    rcases Nat.eq_zero_or_pos (S.card / 2) with h0 | hpos
    · have hz : 2 * S.card - 2 = 0 := by omega
      rw [hz, zero_mul] at hmain
      have := Nat.mul_pos (show 0 < 2 ^ n + 2 * S.card by positivity)
        (show 0 < Δ + 1 by omega)
      omega
    · have e3 : (2 ^ n + 2 * S.card) * (Δ + 1) < (4 * (S.card / 2) * (k + 1)) * (Δ + 1) := by
        calc (2 ^ n + 2 * S.card) * (Δ + 1) ≤ (2 * S.card - 2) * O.card := hmain
          _ ≤ 4 * (S.card / 2) * O.card := Nat.mul_le_mul_right _ h4h
          _ < 4 * (S.card / 2) * ((k + 1) * (Δ + 1)) :=
              Nat.mul_lt_mul_of_pos_left hOk (by omega)
          _ = (4 * (S.card / 2) * (k + 1)) * (Δ + 1) := by ring
      have e4 := Nat.lt_of_mul_lt_mul_right e3
      have e5 : 4 * (S.card / 2) * (k + 1) = 4 * (k * (S.card / 2)) + 4 * (S.card / 2) := by
        ring
      rw [e5, ht] at e4
      omega
  have hT : ∀ d ∈ O, (S.filter fun x => x + d ∈ S).card ≤ 2 * ((S.card + 1) / 2) :=
    fun d _ => (card_filter_le _ _).trans (by omega)
  have hcm := le_cm_of_cap_of_sumset_directions (t := t) (k := k) (l := (S.card + 1) / 2)
    hcap hO hΔ hT hk (by rw [hV, ht]; omega) (by
      rw [hV, ht, show S.card - (S.card + 1) / 2 = S.card / 2 by omega,
        show 8 * t - 4 * t = 4 * t by omega]
      calc t * (8 * t) = 4 * t * (2 * t) := by ring
        _ ≤ 4 * t * (k * (S.card / 2)) := Nat.mul_le_mul_left _ hkh
        _ = k * (S.card / 2) * (4 * t) := by ring)
  rw [ht]
  omega

/-- The sparse law in every dimension: for `3 ≤ n` and `|V| = 2 ^ n`, a cap with
`8 |S| ^ 4 ≤ (2 ^ n) ^ 3` has `2 ^ n ≤ 8 cm (capGraph S)`: for `n ≥ 17` the greedy law
with `t = 2 ^ (n - 3)`, `l = ⌊|S|² / 2 ^ n⌋`, `β = ⌊4 |S|² / 2 ^ n⌋ + 1` and
`b = 2 ^ (n - 2)`; for `n ≤ 16` the cover of every cap. -/
theorem two_pow_le_eight_mul_cm_of_sparse [Fintype V] {S : Finset V} {n : ℕ}
    (hV : Fintype.card V = 2 ^ n) (hn3 : 3 ≤ n) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hs : 8 * S.card ^ 4 ≤ (2 ^ n) ^ 3) :
    2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S) := by
  by_cases hn : n ≤ 16
  · exact two_pow_le_eight_mul_cm_of_le_sixteen hV hn3 hn hcap
  have hn17 : 17 ≤ n := by omega
  obtain ⟨t, ht⟩ : ∃ t, 2 ^ n = 8 * t := ⟨2 ^ (n - 3), by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, Nat.add_sub_cancel' hn3]⟩
  have ht14 : 16384 ≤ t := by
    have h17 : 2 ^ 17 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn17
    rw [ht] at h17
    norm_num at h17
    omega
  set s := S.card
  have hs4 : s ^ 4 ≤ 64 * t ^ 3 := by
    rw [ht, show (8 * t) ^ 3 = 512 * t ^ 3 by ring] at hs
    omega
  have htpos : 0 < t := by omega
  have h2s : 2 * s ≤ t := by
    by_contra hc
    have hc' : t < 2 * s := by omega
    have h1 : t ^ 4 < (2 * s) ^ 4 := Nat.pow_lt_pow_left hc' (by norm_num)
    have h3 : 16384 * t ^ 3 ≤ t ^ 4 := by
      rw [show t ^ 4 = t * t ^ 3 by ring]
      exact Nat.mul_le_mul_right _ ht14
    have h4 : 0 < t ^ 3 := pow_pos htpos 3
    rw [show (2 * s) ^ 4 = 16 * s ^ 4 by ring] at h1
    omega
  have h8t : 0 < 8 * t := by omega
  have h2t : 0 < 2 * t := by omega
  obtain ⟨l, hl1, hl2⟩ : ∃ l, l * (8 * t) ≤ s * s ∧ s * s < (l + 1) * (8 * t) := by
    refine ⟨s * s / (8 * t), Nat.div_mul_le_self _ _, ?_⟩
    have h1 := Nat.div_add_mod' (s * s) (8 * t)
    have h2 := Nat.mod_lt (s * s) h8t
    rw [add_mul, one_mul]
    omega
  obtain ⟨q, hq1, hq2⟩ : ∃ q, q * (2 * t) ≤ s * s ∧ s * s < (q + 1) * (2 * t) := by
    refine ⟨s * s / (2 * t), Nat.div_mul_le_self _ _, ?_⟩
    have h1 := Nat.div_add_mod' (s * s) (2 * t)
    have h2 := Nat.mod_lt (s * s) h2t
    rw [add_mul, one_mul]
    omega
  have hsq : (s * s) * (s * s) ≤ 64 * t * t * t := by
    calc (s * s) * (s * s) = s ^ 4 := by ring
      _ ≤ 64 * t ^ 3 := hs4
      _ = 64 * t * t * t := by ring
  have hll : l * l ≤ t := by
    have h1 : (l * (8 * t)) * (l * (8 * t)) ≤ (s * s) * (s * s) := Nat.mul_le_mul hl1 hl1
    have h2 : (64 * t * t) * (l * l) ≤ (64 * t * t) * t := by
      calc (64 * t * t) * (l * l) = (l * (8 * t)) * (l * (8 * t)) := by ring
        _ ≤ (s * s) * (s * s) := h1
        _ ≤ 64 * t * t * t := hsq
        _ = (64 * t * t) * t := by ring
    exact Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos (Nat.mul_pos (by norm_num) htpos) htpos)
  have hqq : q * q ≤ 16 * t := by
    have h1 : (q * (2 * t)) * (q * (2 * t)) ≤ (s * s) * (s * s) := Nat.mul_le_mul hq1 hq1
    have h2 : (4 * t * t) * (q * q) ≤ (4 * t * t) * (16 * t) := by
      calc (4 * t * t) * (q * q) = (q * (2 * t)) * (q * (2 * t)) := by ring
        _ ≤ (s * s) * (s * s) := h1
        _ ≤ 64 * t * t * t := hsq
        _ = (4 * t * t) * (16 * t) := by ring
    exact Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos (Nat.mul_pos (by norm_num) htpos) htpos)
  have h8q : 8 * q + 4 ≤ t := by
    by_contra hc
    have hq : 2048 ≤ q := by omega
    have : 2048 * q ≤ q * q := Nat.mul_le_mul_right _ hq
    omega
  have hls : l ≤ s := by
    have h1 : l * (8 * t) ≤ s * (8 * t) :=
      hl1.trans (Nat.mul_le_mul_left _ (by omega))
    exact Nat.le_of_mul_le_mul_right h1 h8t
  have hC : 2 * l.choose 2 ≤ l * l := by
    rw [Nat.choose_two_right]
    have : l * (l - 1) ≤ l * l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  have hcm : t ≤ connectedMatchingNumber (capGraph S) := by
    refine le_cm_of_cap_of_bounds (t := t) (β := q + 1) (l := l) (b := 2 * t) hcap
      (by omega) (by rw [hV, ht]; omega) ?_ ?_ ?_ ?_
    · rw [hV, ht]
      have h' : (l + 1) * (8 * t) ≤ 2 * (l + 1) * (8 * t - 1 - s) := by
        calc (l + 1) * (8 * t) ≤ (l + 1) * (2 * (8 * t - 1 - s)) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = 2 * (l + 1) * (8 * t - 1 - s) := by ring
      have hl' : s * s - s < 2 * (l + 1) * (8 * t - 1 - s) := by omega
      exact hl'
    · have h' : (q + 1) * (2 * t) ≤ (q + 1 + 1) * (2 * t + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hb' : s * s - s < (q + 1 + 1) * (2 * t + 1) := by omega
      exact hb'
    · rw [hV, ht]
      have hpos' : s + 1 + 2 * (1 + l.choose 2) + 2 * t < 8 * t := by omega
      exact hpos'
    · rw [hV, ht]
      have hbeta : (q + 1) * (q + 1) ≤
          4 * (8 * t - 1 - s - 2 * (1 + l.choose 2) - 2 * t) := by
        rw [show (q + 1) * (q + 1) = q * q + 2 * q + 1 by ring]
        omega
      calc (t + l - s) * ((q + 1) * (q + 1)) ≤ t * ((q + 1) * (q + 1)) :=
            Nat.mul_le_mul_right _ (by omega)
        _ ≤ t * (4 * (8 * t - 1 - s - 2 * (1 + l.choose 2) - 2 * t)) :=
            Nat.mul_le_mul_left _ hbeta
        _ = (8 * t - 4 * t) * (8 * t - 1 - s - 2 * (1 + l.choose 2) - 2 * t) := by
            rw [show 8 * t - 4 * t = 4 * t by omega]
            ring
  rw [ht]
  omega

end HadwigerAndPlane
