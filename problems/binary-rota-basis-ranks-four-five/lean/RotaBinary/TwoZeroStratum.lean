import Mathlib.Combinatorics.Hall.Basic
import RotaBinary.RankThree

/-!
# The weight-three law for the class of `SinglyOccupiedStatement`

A frame
`A : Fin 4 → Fin 5 → Fin 5 → ZMod 2` is read in the coordinates of its row `0`
(`P *ᵥ A 0 k = Pi.single k 1`). On the weight-three sub-stratum every vector of the rows `j.succ`
has exactly two zero coordinates: it is `twoZeroVec a b`, the edge `{a, b}` of a graph on the five
columns. A zero transversal `τ j` of the row `j.succ` puts at column `c` an edge `{c, o j c}`.

* `linearIndependent_cons_twoZeroVec` (**column law**): `e d` and three edges `{c, o j}` with
  pairwise distinct ends `o j ≠ c`, one of them `d`, are linearly independent;
  `not_linearIndependent_cons_twoZeroVec`: if `d ≠ c` is not an end, the four vectors sum to zero.
* `exists_perm_of_distinct_ends`: three distinct ends at every column, none equal to the column, and
  every vertex an end somewhere give a permutation `d` with `d c` an end at `c` (Hall's theorem).
* `twoZero_placement_iff` (**Weight-three law**): a placement with `g = 1` (zeros on the diagonal,
  independent columns) exists iff some zero transversals of the three rows have pairwise distinct
  vectors at every column and leave no vertex that is a zero nowhere (no common leaf).
* `twoZero_placement_or_obstruction`: the law as an alternative (a good placement, or a collision or
  a common leaf in every zero transversal triple and no placement with `g = 1`).
* `twoZero_coord_placement`, `twoZero_columnNormal_indep`: the same in the coordinates of any
  invertible `P` (with `P = (colMat (A 0))⁻¹` by `colMat_inv_coord`), with the conclusion of
  `SinglyOccupiedStatement` and independent column normals.

## decide sites

`not_linearIndependent_cons_twoZeroVec`: three closed equations in `ZMod 2` (`1 + (1 + 1 + 1) = 0`,
`0 + (0 + 1 + 1) = 0` and its two permutations), one fixed object each.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The vector of `𝔽₂⁵` with zeros exactly at `c` and `o` (the edge `{c, o}`). -/
def twoZeroVec (c o : Fin 5) : Fin 5 → ZMod 2 := fun t => if t = c ∨ t = o then 0 else 1

theorem twoZeroVec_left (c o : Fin 5) : twoZeroVec c o c = 0 := by simp [twoZeroVec]

theorem twoZeroVec_right (c o : Fin 5) : twoZeroVec c o o = 0 := by simp [twoZeroVec]

theorem twoZeroVec_of_ne {c o t : Fin 5} (h1 : t ≠ c) (h2 : t ≠ o) : twoZeroVec c o t = 1 := by
  simp [twoZeroVec, h1, h2]

theorem twoZeroVec_eq_zero_iff {c o t : Fin 5} : twoZeroVec c o t = 0 ↔ t = c ∨ t = o := by
  by_cases h : t = c ∨ t = o
  · simp [twoZeroVec, h]
  · simp [twoZeroVec, h]

theorem twoZeroVec_comm (a b : Fin 5) : twoZeroVec a b = twoZeroVec b a := by
  funext t
  simp only [twoZeroVec, or_comm]

/-- A two-zero vector with a zero at `c` is an edge `{c, o}` with `o ≠ c`. -/
theorem twoZeroVec_eq_of_apply_eq_zero {a b c : Fin 5} (hab : a ≠ b) (h : twoZeroVec a b c = 0) :
    ∃ o, o ≠ c ∧ twoZeroVec a b = twoZeroVec c o := by
  rcases twoZeroVec_eq_zero_iff.1 h with rfl | rfl
  · exact ⟨b, hab.symm, rfl⟩
  · exact ⟨a, hab, twoZeroVec_comm _ _⟩

/-- The linear system of the column law (any commutative ring). -/
theorem twoZero_coeffs_eq_zero {S : Type*} [CommRing S] (a b0 b1 b2 x0 x1 x2 : S)
    (h5 : b0 + b1 + b2 = 0) (h0 : a * x0 + (b1 + b2) = 0) (h1 : a * x1 + (b0 + b2) = 0)
    (h2 : a * x2 + (b0 + b1) = 0) (hx : x0 + x1 + x2 = 1) :
    a = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 := by
  have ha : a = 0 := by linear_combination h0 + h1 + h2 - 2 * h5 - a * hx
  refine ⟨ha, ?_, ?_, ?_⟩
  · linear_combination h5 - h0 + x0 * ha
  · linear_combination h5 - h1 + x1 * ha
  · linear_combination h5 - h2 + x2 * ha

/-- An index of `Fin 5` outside four given ones. -/
theorem fin_five_exists_ne_four (c p q r : Fin 5) : ∃ t : Fin 5, t ≠ c ∧ t ≠ p ∧ t ≠ q ∧ t ≠ r := by
  by_contra hcon
  push Not at hcon
  have hsub : (univ : Finset (Fin 5)) ⊆ {c, p, q, r} := fun t _ => by
    by_cases h1 : t = c
    · simp [h1]
    by_cases h2 : t = p
    · simp [h2]
    by_cases h3 : t = q
    · simp [h3]
    simp [hcon t h1 h2 h3]
  have h := card_le_card hsub
  have h4 : ({c, p, q, r} : Finset (Fin 5)).card ≤ 4 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  simp only [card_univ, Fintype.card_fin] at h
  omega

/-- Five pairwise distinct indices are all of `Fin 5`. -/
theorem fin_five_cover_of_pairwise_ne {c t p q r : Fin 5} (h1 : c ≠ t) (h2 : c ≠ p) (h3 : c ≠ q)
    (h4 : c ≠ r)
    (h5 : t ≠ p) (h6 : t ≠ q) (h7 : t ≠ r) (h8 : p ≠ q) (h9 : p ≠ r) (h10 : q ≠ r) (s : Fin 5) :
    s = c ∨ s = t ∨ s = p ∨ s = q ∨ s = r := by
  by_contra hs
  have hcard : ({s, c, t, p, q, r} : Finset (Fin 5)).card = 6 := by
    rw [card_insert_of_notMem (by simpa using hs), card_insert_of_notMem (by simp [h1, h2, h3, h4]),
      card_insert_of_notMem (by simp [h5, h6, h7]), card_insert_of_notMem (by simp [h8, h9]),
      card_pair_eq_two_iff.2 h10]
  have hle := card_le_univ ({s, c, t, p, q, r} : Finset (Fin 5))
  rw [hcard, Fintype.card_fin] at hle
  omega

/-- **The weight-three column law.** -/
theorem linearIndependent_cons_twoZeroVec (c d : Fin 5) (o : Fin 3 → Fin 5) (hoc : ∀ j, o j ≠ c)
    (hinj : Function.Injective o) (hd : ∃ j, o j = d) :
    LinearIndependent (ZMod 2)
      (Fin.cons (Pi.single d 1) fun j => twoZeroVec c (o j) : Fin 4 → Fin 5 → ZMod 2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ t, g 0 * (Pi.single d 1 : Fin 5 → ZMod 2) t + (g (Fin.succ 0) * twoZeroVec c (o 0) t +
      g (Fin.succ 1) * twoZeroVec c (o 1) t + g (Fin.succ 2) * twoZeroVec c (o 2) t) = 0 := by
    intro t
    have h := congrFun hg t
    rw [Finset.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_three] at h
    simpa only [Pi.smul_apply, smul_eq_mul, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply] using h
  have h01 : o 0 ≠ o 1 := hinj.ne (by decide)
  have h02 : o 0 ≠ o 2 := hinj.ne (by decide)
  have h12 : o 1 ≠ o 2 := hinj.ne (by decide)
  obtain ⟨t, htc, ht0, ht1, ht2⟩ := fin_five_exists_ne_four c (o 0) (o 1) (o 2)
  have hdt : (Pi.single d 1 : Fin 5 → ZMod 2) t = 0 := by
    obtain ⟨j, rfl⟩ := hd
    have htj : t ≠ o j := by fin_cases j <;> assumption
    rw [Pi.single_apply, if_neg htj]
  have hx : (Pi.single d 1 : Fin 5 → ZMod 2) (o 0) + (Pi.single d 1 : Fin 5 → ZMod 2) (o 1) +
      (Pi.single d 1 : Fin 5 → ZMod 2) (o 2) = 1 := by
    obtain ⟨j, rfl⟩ := hd
    fin_cases j <;> simp [hinj.eq_iff]
  have e5 := ev t
  have e0 := ev (o 0)
  have e1 := ev (o 1)
  have e2 := ev (o 2)
  rw [hdt, twoZeroVec_of_ne htc ht0, twoZeroVec_of_ne htc ht1, twoZeroVec_of_ne htc ht2] at e5
  rw [twoZeroVec_right, twoZeroVec_of_ne (hoc 0) h01, twoZeroVec_of_ne (hoc 0) h02] at e0
  rw [twoZeroVec_right, twoZeroVec_of_ne (hoc 1) h01.symm, twoZeroVec_of_ne (hoc 1) h12] at e1
  rw [twoZeroVec_right, twoZeroVec_of_ne (hoc 2) h02.symm, twoZeroVec_of_ne (hoc 2) h12.symm] at e2
  obtain ⟨a0, a1, a2, a3⟩ := twoZero_coeffs_eq_zero (g 0) (g (Fin.succ 0)) (g (Fin.succ 1))
    (g (Fin.succ 2)) _ _ _ (by linear_combination e5) (by linear_combination e0)
    (by linear_combination e1) (by linear_combination e2) hx
  intro i
  refine Fin.cases a0 (fun j => ?_) i
  fin_cases j
  · exact a1
  · exact a2
  · exact a3

/-- **Converse column law.** If `t ≠ c` is not an end, `e t` is the sum of the three edges. -/
theorem not_linearIndependent_cons_twoZeroVec (c t : Fin 5) (o : Fin 3 → Fin 5) (hoc : ∀ j, o j ≠ c)
    (hot : ∀ j, o j ≠ t) (hinj : Function.Injective o) (htc : t ≠ c) :
    ¬ LinearIndependent (ZMod 2)
      (Fin.cons (Pi.single t 1) fun j => twoZeroVec c (o j) : Fin 4 → Fin 5 → ZMod 2) := by
  intro hli
  have h01 : o 0 ≠ o 1 := hinj.ne (by decide)
  have h02 : o 0 ≠ o 2 := hinj.ne (by decide)
  have h12 : o 1 ≠ o 2 := hinj.ne (by decide)
  have hsum : ∑ i, (fun _ => (1 : ZMod 2)) i •
      (Fin.cons (Pi.single t 1) fun j => twoZeroVec c (o j) : Fin 4 → Fin 5 → ZMod 2) i = 0 := by
    funext s
    rw [Finset.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_three]
    simp only [Pi.smul_apply, smul_eq_mul, one_mul, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply]
    rcases fin_five_cover_of_pairwise_ne htc.symm (hoc 0).symm (hoc 1).symm (hoc 2).symm
      (hot 0).symm (hot 1).symm (hot 2).symm h01 h02 h12 s with rfl | rfl | rfl | rfl | rfl
    · rw [Pi.single_apply, if_neg htc.symm, twoZeroVec_left, twoZeroVec_left, twoZeroVec_left]
      simp
    · rw [Pi.single_apply, if_pos rfl, twoZeroVec_of_ne htc (hot 0).symm,
        twoZeroVec_of_ne htc (hot 1).symm, twoZeroVec_of_ne htc (hot 2).symm]
      decide
    · rw [Pi.single_apply, if_neg (hot 0), twoZeroVec_right, twoZeroVec_of_ne (hoc 0) h01,
        twoZeroVec_of_ne (hoc 0) h02]
      decide
    · rw [Pi.single_apply, if_neg (hot 1), twoZeroVec_right, twoZeroVec_of_ne (hoc 1) h01.symm,
        twoZeroVec_of_ne (hoc 1) h12]
      decide
    · rw [Pi.single_apply, if_neg (hot 2), twoZeroVec_right, twoZeroVec_of_ne (hoc 2) h02.symm,
        twoZeroVec_of_ne (hoc 2) h12.symm]
      decide
  exact one_ne_zero (Fintype.linearIndependent_iff.1 hli _ hsum 0)

/-- **Hall step.** Distinct ends avoiding their column and no vertex that is an end nowhere give a
permutation through the ends. -/
theorem exists_perm_of_distinct_ends (o : Fin 3 → Fin 5 → Fin 5) (hoc : ∀ j c, o j c ≠ c)
    (hinj : ∀ c, Function.Injective fun j => o j c) (hcov : ∀ t, ∃ j c, o j c = t) :
    ∃ d : Equiv.Perm (Fin 5), ∀ c, ∃ j, o j c = d c := by
  classical
  let tt : Fin 5 → Finset (Fin 5) := fun c => univ.image fun j => o j c
  have htt : ∀ c, tt c = univ.image fun j => o j c := fun c => rfl
  have hcard : ∀ c, (tt c).card = 3 := fun c => by
    rw [htt, card_image_of_injective _ (hinj c), card_univ, Fintype.card_fin]
  have hnot : ∀ c, c ∉ tt c := fun c h => by
    rw [htt, mem_image] at h
    obtain ⟨j, _, hj⟩ := h
    exact hoc j c hj
  have hall : ∀ s : Finset (Fin 5), s.card ≤ (s.biUnion tt).card := by
    intro s
    rcases s.eq_empty_or_nonempty with hs | ⟨c, hc⟩
    · simp [hs]
    have h3 := card_le_card (subset_biUnion_of_mem tt hc)
    rw [hcard] at h3
    by_contra hlt
    have hlt' := not_le.1 hlt
    have hs5 := card_le_univ s
    rw [Fintype.card_fin] at hs5
    rcases Nat.lt_or_ge s.card 5 with h4 | h5
    · have hU3 : (s.biUnion tt).card = 3 := by omega
      have hdisj : Disjoint s (s.biUnion tt) := by
        rw [disjoint_left]
        intro c' hc' hmem
        have heq : tt c' = s.biUnion tt :=
          eq_of_subset_of_card_le (subset_biUnion_of_mem tt hc') (by rw [hcard, hU3])
        exact hnot c' (heq ▸ hmem)
      have hu := card_union_of_disjoint hdisj
      have hle := card_le_univ (s ∪ s.biUnion tt)
      rw [Fintype.card_fin] at hle
      omega
    · have hs : s = univ := eq_univ_of_card s (by rw [Fintype.card_fin]; omega)
      have hU : s.biUnion tt = univ := by
        apply eq_univ_of_forall
        intro t
        obtain ⟨j, c', hj⟩ := hcov t
        rw [mem_biUnion]
        exact ⟨c', hs ▸ mem_univ c', by rw [htt, mem_image]; exact ⟨j, mem_univ j, hj⟩⟩
      rw [hU, card_univ, Fintype.card_fin] at hlt'
      omega
  obtain ⟨f, hf, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective tt).1 hall
  refine ⟨Equiv.ofBijective f hf.bijective_of_finite, fun c => ?_⟩
  have h := hft c
  rw [htt, mem_image] at h
  obtain ⟨j, _, hj⟩ := h
  exact ⟨j, hj⟩

/-- The ends of zero transversals of the rows `j.succ` in the weight-three case. -/
theorem exists_ends_of_zero_transversal (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (hW : ∀ (j : Fin 3) (k : Fin 5), ∃ a b, a ≠ b ∧ A (Fin.succ j) k = twoZeroVec a b)
    (τ : Fin 3 → Equiv.Perm (Fin 5))
    (hz : ∀ (j : Fin 3) (c : Fin 5), A j.succ (τ j c) c = 0) :
    ∃ o : Fin 3 → Fin 5 → Fin 5, ∀ j c, o j c ≠ c ∧ A j.succ (τ j c) = twoZeroVec c (o j c) := by
  have h : ∀ j c, ∃ o, o ≠ c ∧ A j.succ (τ j c) = twoZeroVec c o := by
    intro j c
    obtain ⟨a, b, hab, he⟩ := hW j (τ j c)
    have hz' := hz j c
    rw [he] at hz' ⊢
    exact twoZeroVec_eq_of_apply_eq_zero hab hz'
  choose o ho using h
  exact ⟨o, ho⟩

/-- **Weight-three law, the yes side.** -/
theorem twoZero_placement_of_transversals (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (hA0 : ∀ k, A 0 k = Pi.single k 1)
    (hW : ∀ (j : Fin 3) (k : Fin 5), ∃ a b, a ≠ b ∧ A j.succ k = twoZeroVec a b)
    (τ : Fin 3 → Equiv.Perm (Fin 5))
    (hz : ∀ (j : Fin 3) (c : Fin 5), A j.succ (τ j c) c = 0)
    (hne : ∀ (c : Fin 5) (j j' : Fin 3), j ≠ j' → A j.succ (τ j c) ≠ A j'.succ (τ j' c))
    (hcov : ∀ t, ∃ (j : Fin 3) (c : Fin 5), t ≠ c ∧ A j.succ (τ j c) t = 0) :
    ∃ σ : Fin 4 → Equiv.Perm (Fin 5), (∀ i c, A i (σ i c) c = 0) ∧
      ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c) := by
  obtain ⟨o, ho⟩ := exists_ends_of_zero_transversal A hW τ hz
  have hinj : ∀ c, Function.Injective fun j => o j c := by
    intro c j j' hjj
    by_contra hne'
    apply hne c j j' hne'
    have hjj' : o j c = o j' c := hjj
    rw [(ho j c).2, (ho j' c).2, hjj']
  have hcov' : ∀ t, ∃ j c, o j c = t := by
    intro t
    obtain ⟨j, c, htc, h0⟩ := hcov t
    rw [(ho j c).2, twoZeroVec_eq_zero_iff] at h0
    exact ⟨j, c, (h0.resolve_left htc).symm⟩
  obtain ⟨d, hd⟩ := exists_perm_of_distinct_ends o (fun j c => (ho j c).1) hinj hcov'
  refine ⟨Fin.cons d τ, fun i c => ?_, fun c => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · obtain ⟨j, hj⟩ := hd c
      have hcd : c ≠ d c := fun h => (ho j c).1 (hj.trans h.symm)
      rw [Fin.cons_zero, hA0, Pi.single_apply, if_neg hcd]
    · rw [Fin.cons_succ]
      exact hz j c
  · have hcol : (fun i => A i ((Fin.cons d τ : Fin 4 → Equiv.Perm (Fin 5)) i c)) =
        (Fin.cons (Pi.single (d c) 1) fun j => twoZeroVec c (o j c) : Fin 4 → Fin 5 → ZMod 2) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero, Fin.cons_zero, hA0]
      · rw [Fin.cons_succ, Fin.cons_succ, (ho j c).2]
    rw [hcol]
    exact linearIndependent_cons_twoZeroVec c (d c) (fun j => o j c) (fun j => (ho j c).1)
      (hinj c) (hd c)

/-- **Weight-three law, the necessary side.** -/
theorem twoZero_transversals_of_placement (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (hA0 : ∀ k, A 0 k = Pi.single k 1)
    (hW : ∀ (j : Fin 3) (k : Fin 5), ∃ a b, a ≠ b ∧ A j.succ k = twoZeroVec a b)
    (σ : Fin 4 → Equiv.Perm (Fin 5))
    (hz : ∀ i c, A i (σ i c) c = 0)
    (hli : ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c)) :
    (∀ (c : Fin 5) (j j' : Fin 3), j ≠ j' → A j.succ (σ j.succ c) ≠ A j'.succ (σ j'.succ c)) ∧
      ∀ t, ∃ (j : Fin 3) (c : Fin 5), t ≠ c ∧ A j.succ (σ j.succ c) t = 0 := by
  obtain ⟨o, ho⟩ :=
    exists_ends_of_zero_transversal A hW (fun j => σ j.succ) (fun j c => hz j.succ c)
  refine ⟨fun c j j' hjj h => hjj (Fin.succ_injective _ ((hli c).injective h)), fun t => ?_⟩
  set c := (σ 0).symm t with hc
  have hσ : σ 0 c = t := by rw [hc, Equiv.apply_symm_apply]
  have htc : t ≠ c := by
    intro h
    have h0 := hz 0 c
    rw [hσ, hA0, ← h, Pi.single_eq_same] at h0
    exact one_ne_zero h0
  by_contra hno
  have hot : ∀ j, o j c ≠ t := by
    intro j h
    apply hno
    refine ⟨j, c, htc, ?_⟩
    rw [(ho j c).2, ← h, twoZeroVec_right]
  have hinj : Function.Injective fun j => o j c := by
    intro j j' hjj
    have hjj' : o j c = o j' c := hjj
    have h2 := (ho j c).2
    have h2' := (ho j' c).2
    exact Fin.succ_injective _ ((hli c).injective (h2.trans (hjj' ▸ h2'.symm)))
  apply not_linearIndependent_cons_twoZeroVec c t (fun j => o j c) (fun j => (ho j c).1) hot
    hinj htc
  have hcol : (fun i => A i (σ i c)) =
      (Fin.cons (Pi.single t 1) fun j => twoZeroVec c (o j c) : Fin 4 → Fin 5 → ZMod 2) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero, hσ, hA0]
    · rw [Fin.cons_succ, (ho j c).2]
  rw [← hcol]
  exact hli c

/-- **The weight-three law.** -/
theorem twoZero_placement_iff (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (hA0 : ∀ k, A 0 k = Pi.single k 1)
    (hW : ∀ (j : Fin 3) (k : Fin 5), ∃ a b, a ≠ b ∧ A j.succ k = twoZeroVec a b) :
    (∃ σ : Fin 4 → Equiv.Perm (Fin 5), (∀ i c, A i (σ i c) c = 0) ∧
        ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c)) ↔
      ∃ τ : Fin 3 → Equiv.Perm (Fin 5), (∀ (j : Fin 3) (c : Fin 5), A j.succ (τ j c) c = 0) ∧
        (∀ (c : Fin 5) (j j' : Fin 3), j ≠ j' → A j.succ (τ j c) ≠ A j'.succ (τ j' c)) ∧
          ∀ t, ∃ (j : Fin 3) (c : Fin 5), t ≠ c ∧ A j.succ (τ j c) t = 0 := by
  constructor
  · rintro ⟨σ, hz, hli⟩
    obtain ⟨h1, h2⟩ := twoZero_transversals_of_placement A hA0 hW σ hz hli
    exact ⟨fun j => σ j.succ, fun j c => hz j.succ c, h1, h2⟩
  · rintro ⟨τ, hz, hne, hcov⟩
    exact twoZero_placement_of_transversals A hA0 hW τ hz hne hcov

/-- **The weight-three law as an alternative.** Either a placement with `g = 1` exists, or there is
none and every zero transversal triple has a collision at a column or a vertex that is a zero
nowhere (a common leaf). -/
theorem twoZero_placement_or_obstruction (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (hA0 : ∀ k, A 0 k = Pi.single k 1)
    (hW : ∀ (j : Fin 3) (k : Fin 5), ∃ a b, a ≠ b ∧ A j.succ k = twoZeroVec a b) :
    (∃ σ : Fin 4 → Equiv.Perm (Fin 5), (∀ i c, A i (σ i c) c = 0) ∧
        ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c)) ∨
      ((¬ ∃ σ : Fin 4 → Equiv.Perm (Fin 5), (∀ i c, A i (σ i c) c = 0) ∧
        ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c)) ∧
      ∀ τ : Fin 3 → Equiv.Perm (Fin 5), (∀ (j : Fin 3) (c : Fin 5), A j.succ (τ j c) c = 0) →
        (∃ (c : Fin 5) (j j' : Fin 3), j ≠ j' ∧ A j.succ (τ j c) = A j'.succ (τ j' c)) ∨
          ∃ t, ∀ (j : Fin 3) (c : Fin 5), t ≠ c → A j.succ (τ j c) t ≠ 0) := by
  by_cases h : ∃ σ : Fin 4 → Equiv.Perm (Fin 5), (∀ i c, A i (σ i c) c = 0) ∧
      ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c)
  · exact Or.inl h
  · refine Or.inr ⟨h, fun τ hz => ?_⟩
    by_contra hc
    push Not at hc
    exact h ((twoZero_placement_iff A hA0 hW).2 ⟨τ, hz, hc.1, hc.2⟩)

/-- The coordinate map of a basis row: `(colMat (A 0))⁻¹` is invertible and sends `A 0 k` to
`e k`. -/
theorem colMat_inv_coord (v : Fin 5 → Fin 5 → ZMod 2) (hv : LinearIndependent (ZMod 2) v) :
    ((colMat v)⁻¹).det ≠ 0 ∧ ∀ k, (colMat v)⁻¹ *ᵥ v k = Pi.single k 1 := by
  have hu : IsUnit (colMat v).det := isUnit_iff_ne_zero.2 (det_colMat_ne_zero hv)
  refine ⟨fun h => ?_, fun k => ?_⟩
  · have h1 := congrArg det (nonsing_inv_mul _ hu)
    rw [det_mul, h, zero_mul, det_one] at h1
    exact zero_ne_one h1
  · rw [← colMat_mulVec_single v k, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

/-- **Weight-three law in the coordinates of `P`, conclusion of `SinglyOccupiedStatement`.** -/
theorem twoZero_coord_placement (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (P : Matrix (Fin 5) (Fin 5) (ZMod 2))
    (hP : P.det ≠ 0) (hA0 : ∀ k, P *ᵥ A 0 k = Pi.single k 1)
    (hW : ∀ (j : Fin 3) (k : Fin 5), ∃ a b, a ≠ b ∧ P *ᵥ A j.succ k = twoZeroVec a b)
    (τ : Fin 3 → Equiv.Perm (Fin 5))
    (hz : ∀ (j : Fin 3) (c : Fin 5), (P *ᵥ A j.succ (τ j c)) c = 0)
    (hne : ∀ (c : Fin 5) (j j' : Fin 3), j ≠ j' → P *ᵥ A j.succ (τ j c) ≠ P *ᵥ A j'.succ (τ j' c))
    (hcov : ∀ t, ∃ (j : Fin 3) (c : Fin 5), t ≠ c ∧ (P *ᵥ A j.succ (τ j c)) t = 0) :
    ∃ g : Matrix (Fin 5) (Fin 5) (ZMod 2), g.det ≠ 0 ∧ ∃ σ : Fin 4 → Equiv.Perm (Fin 5),
      (∀ i c, (g *ᵥ A i (σ i c)) c = 0) ∧ ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c) := by
  obtain ⟨σ, hz', hli⟩ :=
    twoZero_placement_of_transversals (fun i k => P *ᵥ A i k) hA0 hW τ hz hne hcov
  exact ⟨P, hP, σ, hz', fun c => LinearIndependent.of_comp (Matrix.mulVecLin P) (hli c)⟩

/-- **Weight-three law in the coordinates of row `0`, independent column normals.** -/
theorem twoZero_columnNormal_indep (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (h0 : LinearIndependent (ZMod 2) (A 0))
    (hW : ∀ (j : Fin 3) (k : Fin 5), ∃ a b, a ≠ b ∧ (colMat (A 0))⁻¹ *ᵥ A j.succ k = twoZeroVec a b)
    (τ : Fin 3 → Equiv.Perm (Fin 5))
    (hz : ∀ (j : Fin 3) (c : Fin 5), ((colMat (A 0))⁻¹ *ᵥ A j.succ (τ j c)) c = 0)
    (hne : ∀ (c : Fin 5) (j j' : Fin 3), j ≠ j' →
      (colMat (A 0))⁻¹ *ᵥ A j.succ (τ j c) ≠ (colMat (A 0))⁻¹ *ᵥ A j'.succ (τ j' c))
    (hcov : ∀ t, ∃ (j : Fin 3) (c : Fin 5), t ≠ c ∧ ((colMat (A 0))⁻¹ *ᵥ A j.succ (τ j c)) t = 0) :
    ∃ σ : Fin 4 → Equiv.Perm (Fin 5), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨hP, hA0⟩ := colMat_inv_coord (A 0) h0
  obtain ⟨g, hg, σ, hz', hli⟩ := twoZero_coord_placement A _ hP hA0 hW τ hz hne hcov
  exact ⟨σ, (linearIndependent_columnNormal_iff_coord A σ).2 ⟨hli, g, hg, hz'⟩⟩

end RotaBinary
