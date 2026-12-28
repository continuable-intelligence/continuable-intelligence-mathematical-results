import HadwigerAndPlane.CapLowCosetIndex

set_option autoImplicit false

/-!
# Low cosets with the sumset bound on outer directions only

The laws of `CapLowCosetIndex` with `M ≥ |T_e + T_e|` required only for `e ≠ 0`, `e ∉ S`. At
`e = 0` one has `T_0 = S` and `T_0 + T_0 = S + S`, so a bound over every `e` forces
`M ≥ |S + S| ≥ |S|`; the directions used by the greedy choice lie in `δ + P` with `δ ∉ P`, off
`0` and off `S`.

* `card_le_eight_mul_cm_of_low_coset_outer`: LOW at index `8 (k + 1)` gives `|V| ≤ 8 cm`.
* `card_le_of_cm_lt_outer`: the class law at index `8 (k + 1)`.
* `card_le_eight_mul_cm_of_sq_add_lt_outer`: the band at index `2 ^ (i + 3)`.

No enumeration: the choices and averages of `CapLowCosetIndex`.
-/

namespace HadwigerAndPlane

open Finset

open scoped Pointwise

section LowCosetOuter

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- LOW at index `8 (k + 1)`, `M` bounding `T_e + T_e` on outer directions only: a subgroup `P`
with `|V| = 8 (k + 1) |P|` and `δ ∉ P` with
`(|P ∩ S| + 1) |S ∩ (δ + P)| + k (M + 1) + 1 ≤ |P|` give `|V| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_low_coset_outer [Fintype V] [DecidableEq V] {S P : Finset V}
    {M k : ℕ} (hP0 : (0 : V) ∈ P) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hV : Fintype.card V = 8 * (k + 1) * P.card) {δ : V} (hδ : δ ∉ P)
    (hM : ∀ e : V, e ≠ 0 → e ∉ S →
      ((S.filter fun a => a + e ∈ S) + (S.filter fun a => a + e ∈ S)).card ≤ M)
    (hlow : ((P.filter fun u => u ∈ S).card + 1) * (S.filter fun s => s + δ ∈ P).card +
      k * (M + 1) + 1 ≤ P.card) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have hcount := card_le_card_filter_coset_add (S := S) hPadd δ
  have hPpos : 0 < P.card := card_pos.2 ⟨0, hP0⟩
  obtain ⟨D, hDG, hD, hDp⟩ := exists_finset_plane_free (S := S)
    (G := (P.image fun p => δ + p).filter fun e => e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S))
    (M := M) (fun e he => hM e (fun h0 => by
      obtain ⟨p, hp, hpe⟩ := mem_image.1 (mem_filter.1 he).1
      apply hδ
      have h1 : δ = p := by
        calc δ = δ + p + p := (add_add_cancel_two δ p).symm
          _ = p := by rw [hpe, h0, zero_add]
      rw [h1]
      exact hp) (mem_filter.1 he).2.1) k (by omega)
  obtain ⟨C, hC, hCp⟩ := exists_finset_off_two_cosets hP0 δ k (by
    rw [hV]
    nlinarith)
  set eD : Fin (k + 1) ≃ D := (finCongr hD.symm).trans D.equivFin.symm with heD
  set eC : Fin (k + 1) ≃ C := (finCongr hC.symm).trans C.equivFin.symm with heC
  set d : Fin (k + 1) → V := fun i => (eD i : V) with hd
  set c : Fin (k + 1) → V := fun i => (eC i : V) with hc
  have hdG : ∀ i, d i ∈ (P.image fun p => δ + p).filter
      fun e => e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S) := fun i => hDG (eD i).2
  have hmem : ∀ i, ∃ p ∈ P, δ + p = d i := fun i => mem_image.1 (mem_filter.1 (hdG i)).1
  choose p hp hdp using hmem
  have hdS : ∀ i, d i ∉ S := fun i => (mem_filter.1 (hdG i)).2.1
  have hT : ∀ i, ∀ u ∈ P, ¬ (u ∈ S ∧ u + d i ∈ S) := fun i => (mem_filter.1 (hdG i)).2.2
  have hdP : ∀ i, d i ∉ P := by
    intro i h
    apply hδ
    have h' := hPadd _ h _ (hp i)
    rwa [← hdp i, add_assoc, add_self_zmod_two, add_zero] at h'
  have hdne : ∀ i j, i ≠ j → d i ≠ d j := fun i j hij h =>
    hij (eD.injective (Subtype.ext h))
  have hcne : ∀ i j, i ≠ j → c i ≠ c j := fun i j hij h =>
    hij (eC.injective (Subtype.ext h))
  have hcross : ∀ i j, i ≠ j → ∀ u ∈ P,
      c i + c j + u ∉ ({0, d i, d j, d i + d j} : Finset V) ∧
        c i + c j + u ∉ capPlanes S (d i) (d j) := by
    intro i j hij u hu
    obtain ⟨hc1, hc2⟩ := hCp _ (eC i).2 _ (eC j).2 (hcne i j hij)
    refine ⟨fun h => ?_, by rw [hDp _ (eD i).2 _ (eD j).2 (hdne i j hij)]; exact notMem_empty _⟩
    have hcu : c i + c j = (c i + c j + u) + u := (add_add_cancel_two _ u).symm
    simp only [mem_insert, mem_singleton] at h
    rcases h with h | h | h | h
    · rw [h, zero_add] at hcu
      exact hc1 (hcu ▸ hu)
    · rw [h, ← hdp i] at hcu
      apply hc2
      have e2 : c i + c j + δ = p i + u := by
        rw [hcu]
        calc δ + p i + u + δ = (δ + δ) + (p i + u) := by abel
          _ = p i + u := by rw [add_self_zmod_two, zero_add]
      rw [e2]
      exact hPadd _ (hp i) _ hu
    · rw [h, ← hdp j] at hcu
      apply hc2
      have e3 : c i + c j + δ = p j + u := by
        rw [hcu]
        calc δ + p j + u + δ = (δ + δ) + (p j + u) := by abel
          _ = p j + u := by rw [add_self_zmod_two, zero_add]
      rw [e3]
      exact hPadd _ (hp j) _ hu
    · rw [h, ← hdp i, ← hdp j] at hcu
      apply hc1
      have e4 : c i + c j = p i + p j + u := by
        rw [hcu]
        calc δ + p i + (δ + p j) + u = (δ + δ) + (p i + p j + u) := by abel
          _ = p i + p j + u := by rw [add_self_zmod_two, zero_add]
      rw [e4]
      exact hPadd _ (hPadd _ (hp i) _ (hp j)) _ hu
  have h := mul_card_le_mul_cm_of_coset_directions d c hP0 hPadd hV hdS hdP hT hcross
  have h8 : (k + 1) * Fintype.card V ≤ (k + 1) * (8 * connectedMatchingNumber (capGraph S)) := by
    calc (k + 1) * Fintype.card V ≤ 8 * (k + 1) * connectedMatchingNumber (capGraph S) := h
      _ = (k + 1) * (8 * connectedMatchingNumber (capGraph S)) := by ring
  exact Nat.le_of_mul_le_mul_left h8 (Nat.succ_pos k)

/-- Class law at index `8 (k + 1)`, `M` on outer directions: if `8 cm (capGraph S) < |V|`, every
subgroup `P` with
`|V| = 8 (k + 1) |P|` has `(8 k + 7) |P| ≤ (|P ∩ S| + 1) |S \ P| + (8 k + 7) k (M + 1)`. -/
theorem card_le_of_cm_lt_outer [Fintype V] [DecidableEq V] {S P : Finset V} {M k : ℕ}
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hP0 : (0 : V) ∈ P) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hV : Fintype.card V = 8 * (k + 1) * P.card)
    (hM : ∀ e : V, e ≠ 0 → e ∉ S →
      ((S.filter fun a => a + e ∈ S) + (S.filter fun a => a + e ∈ S)).card ≤ M) :
    (8 * k + 7) * P.card ≤ ((P.filter fun u => u ∈ S).card + 1) * (S.filter fun s => s ∉ P).card +
      (8 * k + 7) * (k * (M + 1)) := by
  have hpt : ∀ δ ∈ univ.filter (fun δ : V => δ ∉ P),
      P.card ≤ ((P.filter fun u => u ∈ S).card + 1) * (S.filter fun s => s + δ ∈ P).card +
        k * (M + 1) := by
    intro δ hδ
    by_contra h
    have := card_le_eight_mul_cm_of_low_coset_outer hP0 hPadd hV (mem_filter.1 hδ).2 hM
      (by omega)
    omega
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, ← mul_sum, sum_card_filter_add_mem_of_notMem hPadd, sum_const,
    smul_eq_mul, sum_const, smul_eq_mul] at hsum
  have hD : (univ.filter fun δ : V => δ ∉ P).card = (8 * k + 7) * P.card := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun δ => δ ∈ P)
    have hP : (univ.filter fun δ : V => δ ∈ P) = P := by
      ext δ
      simp
    rw [hP, card_univ, hV] at h
    have h' : 8 * (k + 1) * P.card = P.card + (8 * k + 7) * P.card := by ring
    omega
  rw [hD] at hsum
  have hPpos : 0 < P.card := card_pos.2 ⟨0, hP0⟩
  refine Nat.le_of_mul_le_mul_left ?_ hPpos
  generalize ((P.filter fun u => u ∈ S).card + 1) = a at hsum ⊢
  generalize (S.filter fun s => s ∉ P).card = b at hsum ⊢
  nlinarith [hsum]

/-- Band law at index `2 ^ (i + 3)`, `M` on outer directions: for `2 ^ (i + 3) ≤ |V|`, `0 ∉ S`,
every outer `|T_e + T_e| ≤ M` and
`|S|² + 2 ^ (i + 3) |S| + 2 ^ (i + 3) (2 ^ (i + 3) - 1) (2 ^ i - 1) (M + 1) <
(2 ^ (i + 3) - 1) |V|` one has `|V| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_sq_add_lt_outer [Fintype V] [DecidableEq V] {S : Finset V}
    {M : ℕ} (i : ℕ) (hVi : 2 ^ (i + 3) ≤ Fintype.card V) (hS0 : (0 : V) ∉ S)
    (hM : ∀ e : V, e ≠ 0 → e ∉ S →
      ((S.filter fun a => a + e ∈ S) + (S.filter fun a => a + e ∈ S)).card ≤ M)
    (hband : S.card * S.card + 2 ^ (i + 3) * S.card +
      2 ^ (i + 3) * (2 ^ (i + 3) - 1) * ((2 ^ i - 1) * (M + 1)) <
        (2 ^ (i + 3) - 1) * Fintype.card V) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  obtain ⟨P, hP0, hPadd, hPV, hPS⟩ := exists_pow_index_card_inter_le hS0 (i + 3) hVi
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ i = k + 1 := ⟨2 ^ i - 1, by have := Nat.one_le_two_pow (n := i); omega⟩
  have hm : 2 ^ (i + 3) = 8 * (k + 1) := by rw [pow_add, hk]; ring
  have hm1 : 2 ^ (i + 3) - 1 = 8 * k + 7 := by omega
  have hk1 : 2 ^ i - 1 = k := by omega
  rw [hm1, hk1] at hband
  rw [hm] at hPV hPS hband
  have hlaw := card_le_of_cm_lt_outer hlt hP0 hPadd hPV hM
  have hinter : (P.filter fun u => u ∈ S).card = (S.filter fun s => s ∈ P).card := by
    congr 1
    ext u
    simp only [mem_filter]
    exact and_comm
  have hsplit := card_filter_add_card_filter_not (s := S) (fun s => s ∈ P)
  rw [← hinter] at hsplit
  generalize (P.filter fun u => u ∈ S).card = x at hlaw hsplit hPS
  generalize (S.filter fun s => s ∉ P).card = y at hlaw hsplit
  have hy : y ≤ S.card := by omega
  have h1 : 8 * (k + 1) * ((x + 1) * y) ≤ (S.card + 8 * (k + 1)) * S.card := by
    calc 8 * (k + 1) * ((x + 1) * y) = (8 * (k + 1) * x + 8 * (k + 1)) * y := by ring
      _ ≤ (S.card + 8 * (k + 1)) * S.card := Nat.mul_le_mul (by omega) hy
  have h2 : (8 * k + 7) * Fintype.card V = 8 * (k + 1) * ((8 * k + 7) * P.card) := by
    rw [hPV]
    ring
  have h3 := Nat.mul_le_mul_left (8 * (k + 1)) hlaw
  have h4 : 8 * (k + 1) * (((x + 1) * y) + (8 * k + 7) * (k * (M + 1))) =
      8 * (k + 1) * ((x + 1) * y) + 8 * (k + 1) * (8 * k + 7) * (k * (M + 1)) := by ring
  have h5 : (S.card + 8 * (k + 1)) * S.card = S.card * S.card + 8 * (k + 1) * S.card := by ring
  omega

end LowCosetOuter

end HadwigerAndPlane
