import HadwigerAndPlane.CapOneCosetDirections
import HadwigerAndPlane.CapCosetPlaneMass
import HadwigerAndPlane.CapSaturationCount

set_option autoImplicit false

/-!
# A low coset of a subgroup of index 32 and the band it closes

For `S : Finset V` in a finite ZMod 2-module `V`, `T_e = {a ∈ S | a + e ∈ S}`, `P(d, e) =
capPlanes S d e`, and `M` bounds every sumset `T_e + T_e`.

* `exists_four_plane_free`: `3 M < |G|` gives four directions of `G`, pairwise free of planes.
* `card_le_eight_mul_cm_of_low_coset`: a subgroup `P` of index `32` and `δ ∉ P` with
  `(|P ∩ S| + 1) |S ∩ (δ + P)| + 3 M + 1 ≤ |P|` give `|V| ≤ 8 cm`.
* `sum_card_filter_add_mem_of_notMem`: `∑_{δ ∉ P} |S ∩ (δ + P)| = |P| |S \ P|`.
* `thirty_one_mul_card_le_of_cm_lt`: if `8 cm < |V|`, every subgroup `P` of index `32` has
  `31 |P| ≤ (|P ∩ S| + 1) |S \ P| + 93 M`.
* `exists_half_subgroup_card_inter_le`: a subgroup `Q` with a nonzero point has a subgroup
  `Q' ⊆ Q` of index `2` in `Q` with `2 |Q' ∩ S| ≤ |Q ∩ S|` (for `0 ∉ S`).
* `exists_pow_index_card_inter_le`: for `2 ^ k ≤ |V|` a subgroup `P` with `|V| = 2 ^ k |P|` and
  `2 ^ k |P ∩ S| ≤ |S|`.
* `card_le_eight_mul_cm_of_sq_add_le`: `32 ≤ |V|`, `0 ∉ S` and
  `|S|² + 32 |S| + 1024 (3 M + 1) ≤ 32 |V|` give `|V| ≤ 8 cm`.

No enumeration: a greedy choice off three sumsets, one average over the points off `P`, and one
average over the functionals per halving.
-/

namespace HadwigerAndPlane

open Finset

open scoped Pointwise

section LowCosetDirections

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- With every sumset `T_e + T_e` of `e ∈ G` of at most `M` points and `3 M < |G|`, four points
of `G` are pairwise free of planes. -/
theorem exists_four_plane_free [DecidableEq V] {S G : Finset V} {M : ℕ}
    (hM : ∀ e ∈ G, ((S.filter fun a => a + e ∈ S) + (S.filter fun a => a + e ∈ S)).card ≤ M)
    (hG : 3 * M < G.card) :
    ∃ d : Fin 4 → V, (∀ i, d i ∈ G) ∧ ∀ i j, i ≠ j → capPlanes S (d i) (d j) = ∅ := by
  have hpl : ∀ f e : V,
      e ∉ (S.filter fun a => a + f ∈ S) + (S.filter fun a => a + f ∈ S) →
        capPlanes S f e = ∅ := fun f e he =>
    capPlanes_eq_empty_of_notMem_sumset (fun a ha b hb => add_mem_add ha hb) he
  have h0 : (∅ : Finset V).card < G.card := by
    rw [card_empty]
    omega
  obtain ⟨d0, hd0, -⟩ := exists_mem_notMem_of_card_lt_card h0
  set X0 := (S.filter fun a => a + d0 ∈ S) + (S.filter fun a => a + d0 ∈ S) with hX0
  have hX0c : X0.card ≤ M := hM d0 hd0
  obtain ⟨d1, hd1, hd1X⟩ := exists_mem_notMem_of_card_lt_card (s := X0) (t := G) (by omega)
  set X1 := (S.filter fun a => a + d1 ∈ S) + (S.filter fun a => a + d1 ∈ S) with hX1
  have hX1c : X1.card ≤ M := hM d1 hd1
  have h01c : (X0 ∪ X1).card < G.card := by
    have := card_union_le X0 X1
    omega
  obtain ⟨d2, hd2, hd2X⟩ := exists_mem_notMem_of_card_lt_card h01c
  set X2 := (S.filter fun a => a + d2 ∈ S) + (S.filter fun a => a + d2 ∈ S) with hX2
  have hX2c : X2.card ≤ M := hM d2 hd2
  have h012c : (X0 ∪ X1 ∪ X2).card < G.card := by
    have h1 := card_union_le (X0 ∪ X1) X2
    have h2 := card_union_le X0 X1
    omega
  obtain ⟨d3, hd3, hd3X⟩ := exists_mem_notMem_of_card_lt_card h012c
  rw [mem_union, not_or] at hd2X
  rw [mem_union, mem_union, not_or, not_or] at hd3X
  have p01 : capPlanes S d0 d1 = ∅ := hpl _ _ hd1X
  have p02 : capPlanes S d0 d2 = ∅ := hpl _ _ hd2X.1
  have p12 : capPlanes S d1 d2 = ∅ := hpl _ _ hd2X.2
  have p03 : capPlanes S d0 d3 = ∅ := hpl _ _ hd3X.1.1
  have p13 : capPlanes S d1 d3 = ∅ := hpl _ _ hd3X.1.2
  have p23 : capPlanes S d2 d3 = ∅ := hpl _ _ hd3X.2
  have p10 : capPlanes S d1 d0 = ∅ := by rw [capPlanes_comm]; exact p01
  have p20 : capPlanes S d2 d0 = ∅ := by rw [capPlanes_comm]; exact p02
  have p21 : capPlanes S d2 d1 = ∅ := by rw [capPlanes_comm]; exact p12
  have p30 : capPlanes S d3 d0 = ∅ := by rw [capPlanes_comm]; exact p03
  have p31 : capPlanes S d3 d1 = ∅ := by rw [capPlanes_comm]; exact p13
  have p32 : capPlanes S d3 d2 = ∅ := by rw [capPlanes_comm]; exact p23
  refine ⟨![d0, d1, d2, d3], fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
    · exact hd3
  · fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact p01 | exact p02 | exact p03 | exact p12 | exact p13 | exact p23
      | exact p10 | exact p20 | exact p30 | exact p21 | exact p31 | exact p32

/-- A subgroup `P` of index `32` and `δ ∉ P` with
`(|P ∩ S| + 1) |S ∩ (δ + P)| + 3 M + 1 ≤ |P|` give `|V| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_low_coset [Fintype V] [DecidableEq V] {S P : Finset V} {M : ℕ}
    (hP0 : (0 : V) ∈ P) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hV : Fintype.card V = 32 * P.card) {δ : V} (hδ : δ ∉ P)
    (hM : ∀ e : V, ((S.filter fun a => a + e ∈ S) + (S.filter fun a => a + e ∈ S)).card ≤ M)
    (hlow : ((P.filter fun u => u ∈ S).card + 1) * (S.filter fun s => s + δ ∈ P).card +
      3 * M + 1 ≤ P.card) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have hcount := card_le_card_filter_coset_add (S := S) hPadd δ
  obtain ⟨d, hdG, hdpl⟩ := exists_four_plane_free (S := S)
    (G := (P.image fun p => δ + p).filter fun e => e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S))
    (M := M) (fun e _ => hM e) (by omega)
  have hmem : ∀ i, ∃ p ∈ P, δ + p = d i := fun i => mem_image.1 (mem_filter.1 (hdG i)).1
  choose p hp hdp using hmem
  have hdS : ∀ i, d i ∉ S := fun i => (mem_filter.1 (hdG i)).2.1
  have hT : ∀ i, ∀ u ∈ P, ¬ (u ∈ S ∧ u + d i ∈ S) := fun i => (mem_filter.1 (hdG i)).2.2
  have hd0P : d 0 ∉ P := by
    intro h
    apply hδ
    have h' := hPadd _ h _ (hp 0)
    rwa [← hdp 0, add_assoc, add_self_zmod_two, add_zero] at h'
  have hdd : ∀ i, d i + d 0 ∈ P := by
    intro i
    have e : d i + d 0 = p i + p 0 := by
      rw [← hdp i, ← hdp 0]
      calc δ + p i + (δ + p 0) = (δ + δ) + (p i + p 0) := by abel
        _ = p i + p 0 := by rw [add_self_zmod_two, zero_add]
    rw [e]
    exact hPadd _ (hp i) _ (hp 0)
  exact card_le_eight_mul_cm_of_one_coset d hP0 hPadd hV hd0P hdd hdS hT hdpl

/-- The points `δ ∉ P` meet `S` in their cosets `|P| |S \ P|` times in total. -/
theorem sum_card_filter_add_mem_of_notMem [Fintype V] [DecidableEq V] {S P : Finset V}
    (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) :
    ∑ δ ∈ univ.filter (fun δ : V => δ ∉ P), (S.filter fun s => s + δ ∈ P).card =
      P.card * (S.filter fun s => s ∉ P).card := by
  have hswap : ∑ δ ∈ univ.filter (fun δ : V => δ ∉ P), (S.filter fun s => s + δ ∈ P).card =
      ∑ s ∈ S, ((univ.filter fun δ : V => δ ∉ P).filter fun δ => s + δ ∈ P).card := by
    simp only [card_filter]
    exact sum_comm
  have hpt : ∀ s ∈ S, ((univ.filter fun δ : V => δ ∉ P).filter fun δ => s + δ ∈ P).card =
      if s ∈ P then 0 else P.card := by
    intro s _
    split_ifs with hs
    · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun δ hδ h => ?_)
      have h' := hPadd _ hs _ h
      rw [← add_assoc, add_self_zmod_two, zero_add] at h'
      exact (mem_filter.1 hδ).2 h'
    · have heq : ((univ.filter fun δ : V => δ ∉ P).filter fun δ => s + δ ∈ P) =
          P.image fun p => s + p := by
        ext δ
        simp only [mem_filter, mem_univ, true_and, mem_image]
        constructor
        · rintro ⟨-, h⟩
          exact ⟨s + δ, h, by rw [← add_assoc, add_self_zmod_two, zero_add]⟩
        · rintro ⟨q, hq, rfl⟩
          refine ⟨fun h => hs ?_, by rw [← add_assoc, add_self_zmod_two, zero_add]; exact hq⟩
          have h' := hPadd _ h _ hq
          rwa [add_assoc, add_self_zmod_two, add_zero] at h'
      rw [heq, card_image_of_injective _ (add_right_injective s)]
  rw [hswap, sum_congr rfl hpt, sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul,
    mul_comm]

/-- Class law: if `8 cm (capGraph S) < |V|`, every subgroup `P` of index `32` has
`31 |P| ≤ (|P ∩ S| + 1) |S \ P| + 93 M`. -/
theorem thirty_one_mul_card_le_of_cm_lt [Fintype V] [DecidableEq V] {S P : Finset V} {M : ℕ}
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hP0 : (0 : V) ∈ P) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hV : Fintype.card V = 32 * P.card)
    (hM : ∀ e : V, ((S.filter fun a => a + e ∈ S) + (S.filter fun a => a + e ∈ S)).card ≤ M) :
    31 * P.card ≤ ((P.filter fun u => u ∈ S).card + 1) * (S.filter fun s => s ∉ P).card +
      93 * M := by
  have hpt : ∀ δ ∈ univ.filter (fun δ : V => δ ∉ P),
      P.card ≤ ((P.filter fun u => u ∈ S).card + 1) * (S.filter fun s => s + δ ∈ P).card +
        3 * M := by
    intro δ hδ
    by_contra h
    have := card_le_eight_mul_cm_of_low_coset hP0 hPadd hV (mem_filter.1 hδ).2 hM (by omega)
    omega
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, ← mul_sum, sum_card_filter_add_mem_of_notMem hPadd, sum_const,
    smul_eq_mul, sum_const, smul_eq_mul] at hsum
  have hD : (univ.filter fun δ : V => δ ∉ P).card = 31 * P.card := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun δ => δ ∈ P)
    have hP : (univ.filter fun δ : V => δ ∈ P) = P := by
      ext δ
      simp
    rw [hP, card_univ, hV] at h
    omega
  rw [hD] at hsum
  have hPpos : 0 < P.card := card_pos.2 ⟨0, hP0⟩
  refine Nat.le_of_mul_le_mul_left ?_ hPpos
  generalize ((P.filter fun u => u ∈ S).card + 1) = a at hsum ⊢
  generalize (S.filter fun s => s ∉ P).card = b at hsum ⊢
  nlinarith [hsum]

/-- Halving: a subgroup `Q` with a point `q ≠ 0` and `0 ∉ S` give a subgroup `Q' ⊆ Q` with
`2 |Q'| = |Q|` and `2 |Q' ∩ S| ≤ |Q ∩ S|`. -/
theorem exists_half_subgroup_card_inter_le [Finite V] [DecidableEq V] {Q S : Finset V}
    (hQadd : ∀ x ∈ Q, ∀ y ∈ Q, x + y ∈ Q) {q : V} (hq : q ∈ Q) (hq0 : q ≠ 0)
    (hS0 : (0 : V) ∉ S) :
    ∃ Q' : Finset V, (0 : V) ∈ Q' ∧ (∀ x ∈ Q', ∀ y ∈ Q', x + y ∈ Q') ∧ Q' ⊆ Q ∧
      2 * Q'.card = Q.card ∧
        2 * (Q'.filter fun u => u ∈ S).card ≤ (Q.filter fun u => u ∈ S).card := by
  classical
  have : Finite (Module.Dual (ZMod 2) V) :=
    Finite.of_injective (fun g : Module.Dual (ZMod 2) V => (g : V → ZMod 2))
      fun a b h => LinearMap.ext (congrFun h)
  let _ : Fintype (Module.Dual (ZMod 2) V) := Fintype.ofFinite _
  set A := Q.filter fun u => u ∈ S with hA
  have hsum : 2 * ∑ g : Module.Dual (ZMod 2) V, (A.filter fun u => g u = 0).card =
      A.card * Fintype.card (Module.Dual (ZMod 2) V) := by
    have hswap : ∑ g : Module.Dual (ZMod 2) V, (A.filter fun u => g u = 0).card =
        ∑ u ∈ A, (univ.filter fun g : Module.Dual (ZMod 2) V => g u = 0).card := by
      simp only [card_filter]
      exact sum_comm
    rw [hswap, mul_sum, sum_congr rfl fun u hu => two_mul_card_filter_dual_eq
      (fun h => hS0 (h ▸ (mem_filter.1 hu).2)), sum_const, smul_eq_mul]
  obtain ⟨g, ⟨x0, hx0, hgx0⟩, hgA⟩ : ∃ g : Module.Dual (ZMod 2) V, (∃ x ∈ Q, g x ≠ 0) ∧
      2 * (A.filter fun u => g u = 0).card ≤ A.card := by
    by_contra hno
    push Not at hno
    have hpt : ∀ g : Module.Dual (ZMod 2) V,
        A.card + (if ∃ x ∈ Q, g x ≠ 0 then 1 else 0) ≤ 2 * (A.filter fun u => g u = 0).card := by
      intro g
      split_ifs with h
      · have := hno g h
        omega
      · push Not at h
        have hAg : A.filter (fun u => g u = 0) = A :=
          filter_true_of_mem fun u hu => h u (mem_filter.1 hu).1
        rw [hAg]
        omega
    have hs := sum_le_sum fun g (_ : g ∈ (univ : Finset (Module.Dual (ZMod 2) V))) => hpt g
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum, hsum] at hs
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hq0
    have hpos : 1 ≤ ∑ g : Module.Dual (ZMod 2) V, (if ∃ x ∈ Q, g x ≠ 0 then 1 else 0) := by
      calc 1 = (if ∃ x ∈ Q, ψ x ≠ 0 then 1 else 0) := by
            rw [if_pos ⟨q, hq, by rw [hψ]; exact one_ne_zero⟩]
        _ ≤ _ := single_le_sum (f := fun g : Module.Dual (ZMod 2) V =>
            if ∃ x ∈ Q, g x ≠ 0 then 1 else 0) (fun g _ => Nat.zero_le _) (mem_univ ψ)
    rw [mul_comm] at hs
    omega
  have hone : ∀ z : ZMod 2, z ≠ 0 → z = 1 := fun z hz => by
    have h := (zmod_two_cases z).resolve_left hz
    calc z = z + 1 + 1 := by rw [add_assoc, add_self_zmod_two, add_zero]
      _ = 1 := by rw [h, zero_add]
  have hg1 : g x0 = 1 := hone _ hgx0
  refine ⟨Q.filter fun u => g u = 0, ?_, ?_, filter_subset _ _, ?_, ?_⟩
  · refine mem_filter.2 ⟨?_, map_zero g⟩
    have h := hQadd x0 hx0 x0 hx0
    rwa [add_self_zmod_two] at h
  · intro x hx y hy
    rw [mem_filter] at hx hy ⊢
    exact ⟨hQadd x hx.1 y hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩
  · have hbij : (Q.filter fun u => g u = 0).card = (Q.filter fun u => ¬ g u = 0).card := by
      refine card_nbij' (fun y => y + x0) (fun y => y + x0) ?_ ?_ ?_ ?_
      · intro y hy
        rw [mem_coe, mem_filter] at hy ⊢
        refine ⟨hQadd _ hy.1 _ hx0, ?_⟩
        rw [map_add, hy.2, hg1, zero_add]
        exact one_ne_zero
      · intro y hy
        rw [mem_coe, mem_filter] at hy ⊢
        refine ⟨hQadd _ hy.1 _ hx0, ?_⟩
        rw [map_add, hg1, hone _ hy.2]
        decide
      · intro y _
        simp only [add_assoc, add_self_zmod_two, add_zero]
      · intro y _
        simp only [add_assoc, add_self_zmod_two, add_zero]
    have h := card_filter_add_card_filter_not (s := Q) (fun u => g u = 0)
    omega
  · have hcomm : ((Q.filter fun u => g u = 0).filter fun u => u ∈ S) =
        A.filter fun u => g u = 0 := by
      rw [hA, filter_filter, filter_filter]
      exact filter_congr fun u _ => and_comm
    rw [hcomm]
    exact hgA

/-- Repeated halving: for `2 ^ k ≤ |V|` and `0 ∉ S` a subgroup `P` with `|V| = 2 ^ k |P|` and
`2 ^ k |P ∩ S| ≤ |S|`. -/
theorem exists_pow_index_card_inter_le [Fintype V] [DecidableEq V] {S : Finset V}
    (hS0 : (0 : V) ∉ S) :
    ∀ k : ℕ, 2 ^ k ≤ Fintype.card V → ∃ P : Finset V, (0 : V) ∈ P ∧
      (∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) ∧ Fintype.card V = 2 ^ k * P.card ∧
        2 ^ k * (P.filter fun u => u ∈ S).card ≤ S.card
  | 0, _ => by
    refine ⟨univ, mem_univ _, fun _ _ _ _ => mem_univ _, by rw [pow_zero, one_mul, card_univ],
      ?_⟩
    rw [pow_zero, one_mul]
    exact card_le_card fun u hu => (mem_filter.1 hu).2
  | k + 1, hk => by
    obtain ⟨Q, -, hQadd, hQV, hQS⟩ := exists_pow_index_card_inter_le hS0 k
      ((Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)).trans hk)
    have hQ2 : 1 < Q.card := by
      by_contra h
      have h1 : 2 ^ k * Q.card ≤ 2 ^ k * 1 := Nat.mul_le_mul_left _ (by omega)
      rw [hQV, pow_succ] at hk
      have h2 : 0 < 2 ^ k := pow_pos (by norm_num) k
      nlinarith
    obtain ⟨q, hq, hq0⟩ := exists_mem_ne hQ2 0
    obtain ⟨Q', hQ'0, hQ'add, -, hcard, hS'⟩ :=
      exists_half_subgroup_card_inter_le hQadd hq hq0 hS0
    refine ⟨Q', hQ'0, hQ'add, ?_, ?_⟩
    · rw [hQV, ← hcard, pow_succ]
      ring
    · calc 2 ^ (k + 1) * (Q'.filter fun u => u ∈ S).card =
            2 ^ k * (2 * (Q'.filter fun u => u ∈ S).card) := by rw [pow_succ]; ring
        _ ≤ 2 ^ k * (Q.filter fun u => u ∈ S).card := Nat.mul_le_mul_left _ hS'
        _ ≤ S.card := hQS

/-- Band law: `32 ≤ |V|`, `0 ∉ S`, every `|T_e + T_e| ≤ M` and
`|S|² + 32 |S| + 1024 (3 M + 1) ≤ 32 |V|` give `|V| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_sq_add_le [Fintype V] [DecidableEq V] {S : Finset V} {M : ℕ}
    (hV32 : 32 ≤ Fintype.card V) (hS0 : (0 : V) ∉ S)
    (hM : ∀ e : V, ((S.filter fun a => a + e ∈ S) + (S.filter fun a => a + e ∈ S)).card ≤ M)
    (hband : S.card * S.card + 32 * S.card + 1024 * (3 * M + 1) ≤ 32 * Fintype.card V) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  obtain ⟨P, hP0, hPadd, hPV, hPS⟩ := exists_pow_index_card_inter_le hS0 5 (by norm_num; omega)
  have hV : Fintype.card V = 32 * P.card := by rw [hPV]; norm_num
  have hlaw := thirty_one_mul_card_le_of_cm_lt hlt hP0 hPadd hV hM
  have hinter : (P.filter fun u => u ∈ S).card = (S.filter fun s => s ∈ P).card := by
    congr 1
    ext u
    simp only [mem_filter]
    exact and_comm
  have hsplit := card_filter_add_card_filter_not (s := S) (fun s => s ∈ P)
  rw [← hinter] at hsplit
  have hP32 : 32 * (P.filter fun u => u ∈ S).card ≤ S.card := by
    have h : (2 : ℕ) ^ 5 = 32 := by norm_num
    rw [h] at hPS
    exact hPS
  generalize (P.filter fun u => u ∈ S).card = x at hlaw hsplit hP32
  generalize (S.filter fun s => s ∉ P).card = y at hlaw hsplit
  obtain ⟨t, rfl⟩ : ∃ t, y = 31 * x + t := ⟨y - 31 * x, by omega⟩
  have hs : S.card = 32 * x + t := by omega
  rw [hs] at hband
  rw [hV] at hband
  have key : 1024 * ((x + 1) * (31 * x + t)) ≤
      31 * ((32 * x + t) * (32 * x + t) + 32 * (32 * x + t)) + 1 := by
    rcases t with _ | t
    · nlinarith
    · nlinarith [Nat.zero_le (x * t), Nat.zero_le (t * t)]
  nlinarith [key, hlaw, hband]

end LowCosetDirections

end HadwigerAndPlane
