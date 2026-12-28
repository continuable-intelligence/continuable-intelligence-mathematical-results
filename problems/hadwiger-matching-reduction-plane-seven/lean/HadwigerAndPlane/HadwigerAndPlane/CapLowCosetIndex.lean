import HadwigerAndPlane.CapLowCosetDirections

set_option autoImplicit false

/-!
# A low coset of a subgroup of index `8 (k + 1)` and the bands it closes

For `S : Finset V` in a finite ZMod 2-module `V`, `T_e = {a ∈ S | a + e ∈ S}`, `P(d, e) =
capPlanes S d e`, and `M` bounds every sumset `T_e + T_e`.

* `exists_finset_off_two_cosets`: with `0 ∈ P` and `k (2 |P|) < |V|` there are `k + 1` points `C`
  with `x + y ∉ P` and `x + y + e ∉ P` for distinct `x, y ∈ C`.
* `exists_finset_plane_free`: `k (M + 1) < |G|` gives `k + 1` points of `G`, pairwise free of
  planes.
* `card_le_eight_mul_cm_of_low_coset_index`: a subgroup `P` with `|V| = 8 (k + 1) |P|` and
  `δ ∉ P` with `(|P ∩ S| + 1) |S ∩ (δ + P)| + k (M + 1) + 1 ≤ |P|` give `|V| ≤ 8 cm`.
* `card_le_of_cm_lt_index`: if `8 cm < |V|`, every subgroup `P` with `|V| = 8 (k + 1) |P|` has
  `(8 k + 7) |P| ≤ (|P ∩ S| + 1) |S \ P| + (8 k + 7) k (M + 1)`.
* `card_le_eight_mul_cm_of_sq_add_lt_index`: for `2 ^ (i + 3) ≤ |V|` and `0 ∉ S`,
  `|S|² + 2 ^ (i + 3) |S| + 2 ^ (i + 3) (2 ^ (i + 3) - 1) (2 ^ i - 1) (M + 1) <
  (2 ^ (i + 3) - 1) |V|` gives `|V| ≤ 8 cm`.

No enumeration: points chosen off a union of translates or of sumsets by a count, one average
over the points off `P`, and `i + 3` halvings.
-/

namespace HadwigerAndPlane

open Finset

open scoped Pointwise

section LowCosetIndex

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- With `0 ∈ P` and `k (2 |P|) < |V|` there are `k + 1` points whose pairwise sums avoid `P`
and `e + P`. -/
theorem exists_finset_off_two_cosets [Fintype V] {P : Finset V}
    (hP0 : (0 : V) ∈ P) (e : V) :
    ∀ k : ℕ, k * (2 * P.card) < Fintype.card V → ∃ C : Finset V, C.card = k + 1 ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x + y ∉ P ∧ x + y + e ∉ P
  | 0, _ => ⟨{0}, card_singleton _, fun x hx y hy hxy => by
      rw [mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy⟩
  | k + 1, hk => by
    classical
    obtain ⟨C, hC, hCp⟩ := exists_finset_off_two_cosets hP0 e k
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ k)) hk)
    obtain ⟨x, hx⟩ := exists_shift_off_two_cosets (C := C) (P := P) e (by rw [hC]; exact hk)
    have hxC : x ∉ C := fun h => (hx x h).1 (by rw [add_self_zmod_two]; exact hP0)
    refine ⟨insert x C, by rw [card_insert_of_notMem hxC, hC], fun a ha b hb hab => ?_⟩
    rw [mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · rw [add_comm a b]
      exact hx b hb
    · exact hx a ha
    · exact hCp a ha b hb hab

/-- With every sumset `T_e + T_e` of `e ∈ G` of at most `M` points and `k (M + 1) < |G|`, some
`k + 1` points of `G` are pairwise free of planes. -/
theorem exists_finset_plane_free [DecidableEq V] {S G : Finset V} {M : ℕ}
    (hM : ∀ e ∈ G, ((S.filter fun a => a + e ∈ S) + (S.filter fun a => a + e ∈ S)).card ≤ M) :
    ∀ k : ℕ, k * (M + 1) < G.card → ∃ D : Finset V, D ⊆ G ∧ D.card = k + 1 ∧
      ∀ d ∈ D, ∀ e ∈ D, d ≠ e → capPlanes S d e = ∅
  | 0, hk => by
    obtain ⟨g, hg⟩ := card_pos.1 (by omega : 0 < G.card)
    refine ⟨{g}, singleton_subset_iff.2 hg, card_singleton _, fun d hd e he hde => ?_⟩
    rw [mem_singleton] at hd he
    exact absurd (hd.trans he.symm) hde
  | k + 1, hk => by
    obtain ⟨D, hDG, hD, hDp⟩ := exists_finset_plane_free hM k
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ k)) hk)
    set X := D ∪ D.biUnion fun d =>
      (S.filter fun a => a + d ∈ S) + (S.filter fun a => a + d ∈ S) with hX
    have h1 := card_union_le D (D.biUnion fun d =>
      (S.filter fun a => a + d ∈ S) + (S.filter fun a => a + d ∈ S))
    have h2 : (D.biUnion fun d =>
        (S.filter fun a => a + d ∈ S) + (S.filter fun a => a + d ∈ S)).card ≤ D.card * M := by
      refine card_biUnion_le.trans ?_
      calc ∑ d ∈ D, ((S.filter fun a => a + d ∈ S) + (S.filter fun a => a + d ∈ S)).card
          ≤ ∑ _d ∈ D, M := sum_le_sum fun d hd => hM d (hDG hd)
        _ = D.card * M := by rw [sum_const, smul_eq_mul]
    rw [hD] at h2
    have h3 : (k + 1) * (M + 1) = (k + 1) + (k + 1) * M := by ring
    have hXc : X.card ≤ (k + 1) * (M + 1) := by
      rw [hX]
      omega
    obtain ⟨e, he, heX⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hXc hk)
    have heD : e ∉ D := fun h => heX (mem_union_left _ h)
    have hpl : ∀ d ∈ D, capPlanes S d e = ∅ := fun d hd =>
      capPlanes_eq_empty_of_notMem_sumset (fun a ha b hb => add_mem_add ha hb)
        fun h => heX (mem_union_right _ (mem_biUnion.2 ⟨d, hd, h⟩))
    refine ⟨insert e D, insert_subset he hDG, by rw [card_insert_of_notMem heD, hD],
      fun a ha b hb hab => ?_⟩
    rw [mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · rw [capPlanes_comm]
      exact hpl b hb
    · exact hpl a ha
    · exact hDp a ha b hb hab

/-- LOW at index `8 (k + 1)`: a subgroup `P` with `|V| = 8 (k + 1) |P|` and `δ ∉ P` with
`(|P ∩ S| + 1) |S ∩ (δ + P)| + k (M + 1) + 1 ≤ |P|` give `|V| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_low_coset_index [Fintype V] [DecidableEq V] {S P : Finset V}
    {M k : ℕ} (hP0 : (0 : V) ∈ P) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hV : Fintype.card V = 8 * (k + 1) * P.card) {δ : V} (hδ : δ ∉ P)
    (hM : ∀ e : V, ((S.filter fun a => a + e ∈ S) + (S.filter fun a => a + e ∈ S)).card ≤ M)
    (hlow : ((P.filter fun u => u ∈ S).card + 1) * (S.filter fun s => s + δ ∈ P).card +
      k * (M + 1) + 1 ≤ P.card) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have hcount := card_le_card_filter_coset_add (S := S) hPadd δ
  have hPpos : 0 < P.card := card_pos.2 ⟨0, hP0⟩
  obtain ⟨D, hDG, hD, hDp⟩ := exists_finset_plane_free (S := S)
    (G := (P.image fun p => δ + p).filter fun e => e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S))
    (M := M) (fun e _ => hM e) k (by omega)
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

/-- Class law at index `8 (k + 1)`: if `8 cm (capGraph S) < |V|`, every subgroup `P` with
`|V| = 8 (k + 1) |P|` has `(8 k + 7) |P| ≤ (|P ∩ S| + 1) |S \ P| + (8 k + 7) k (M + 1)`. -/
theorem card_le_of_cm_lt_index [Fintype V] [DecidableEq V] {S P : Finset V} {M k : ℕ}
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hP0 : (0 : V) ∈ P) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hV : Fintype.card V = 8 * (k + 1) * P.card)
    (hM : ∀ e : V, ((S.filter fun a => a + e ∈ S) + (S.filter fun a => a + e ∈ S)).card ≤ M) :
    (8 * k + 7) * P.card ≤ ((P.filter fun u => u ∈ S).card + 1) * (S.filter fun s => s ∉ P).card +
      (8 * k + 7) * (k * (M + 1)) := by
  have hpt : ∀ δ ∈ univ.filter (fun δ : V => δ ∉ P),
      P.card ≤ ((P.filter fun u => u ∈ S).card + 1) * (S.filter fun s => s + δ ∈ P).card +
        k * (M + 1) := by
    intro δ hδ
    by_contra h
    have := card_le_eight_mul_cm_of_low_coset_index hP0 hPadd hV (mem_filter.1 hδ).2 hM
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

/-- Band law at index `2 ^ (i + 3)`: for `2 ^ (i + 3) ≤ |V|`, `0 ∉ S`, every `|T_e + T_e| ≤ M` and
`|S|² + 2 ^ (i + 3) |S| + 2 ^ (i + 3) (2 ^ (i + 3) - 1) (2 ^ i - 1) (M + 1) <
(2 ^ (i + 3) - 1) |V|` one has `|V| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_sq_add_lt_index [Fintype V] [DecidableEq V] {S : Finset V}
    {M : ℕ} (i : ℕ) (hVi : 2 ^ (i + 3) ≤ Fintype.card V) (hS0 : (0 : V) ∉ S)
    (hM : ∀ e : V, ((S.filter fun a => a + e ∈ S) + (S.filter fun a => a + e ∈ S)).card ≤ M)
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
  have hlaw := card_le_of_cm_lt_index hlt hP0 hPadd hPV hM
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

end LowCosetIndex

end HadwigerAndPlane
