import ConwayThrackle.GenEight

set_option autoImplicit false

/-!
# The general two-cycle identity, and the theta law

Filković (arXiv:2612.01414v1), Lemma 3.3 (c) (after Lovász, Pach and Szegedy, Lemma 2.3): for a
theta graph with path lengths `a, b, c` and rotation system `ρ`, `ab + bc + ca + [ρ = ρ₀] ≡ 0 (mod
2)`, where in `ρ₀` the three paths leave the two vertices of degree 3 in the same cyclic order.
Proved here for abstract patterns from (K1) and (K2), uniformly in `a, b, c`, when one of the paths
has at least three edges.

* `psi_self`: for `e ∈ I(r)`, the sum of `F` over the four pairs of legs of `e` with itself is `1`.
* `not_indep_split`, `sum_not_indep`: for two cycles `C`, `D`, the number of non-independent pairs
  `(C.a k, D.a m)` is congruent to the number of equal pairs (every vertex of `C` has two edges of
  `C`).
* `cycle_pair_identity`: for a (K2)-pattern, two cycles `C`, `D` (lengths `p, q ≥ 3`) and an edge `r
  = C.a k₀` independent of every edge of `D`, `pq = Σ_{C.v k = D.v m off r} phi(k, m)` in `ZMod 2`.
  No condition on common edges: the pairs of equal edges and the pairs of adjacent edges cancel.
* `theta_law`: Filković's Lemma 3.3 (c) for abstract (K)-patterns, cut along an edge interior to the
  path of length `c ≥ 3`.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (bz ind ind_pos ind_neg ind_and ind_congr zmod2_add_self nxt nxt_val
  prv prv_val nxt_prv prv_ne_self sum_ind_eq)

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E} {p q : ℕ}

/-! ## The diagonal pairs of edges -/

/-- The two legs of `e ∈ I(r)` against themselves: `psi(e, e) = 1`. -/
theorem psi_self (P : Pattern G) {r e : E} (he : G.Indep e r) : psi P r e e = 1 := by
  have hm : ∀ z w, mi P r e z e w = 0 := fun z w => ind_neg (fun h => h.1.1 rfl)
  have inner : ∀ X : LegEnd E,
      endsSum G (Off G r) e (fun w => bz (prec P r X (legEnd P r e w)))
        = bz (prec P r X (.left e)) + bz (prec P r X (.right e)) := by
    intro X
    rw [endsSum_indep he]
    exact legEnd_pair P he (fun Y => bz (prec P r X Y))
  unfold psi
  simp only [F, pc, hm, zero_add]
  simp only [inner]
  rw [endsSum_indep he,
    legEnd_pair P he (fun X => bz (prec P r X (.left e)) + bz (prec P r X (.right e)))]
  have o1 : prec P r (.left e) (.left e) = false := P.lt_irrefl r e
  have o2 : prec P r (.left e) (.right e) = true := rfl
  have o3 : prec P r (.right e) (.left e) = false := rfl
  have o4 : prec P r (.right e) (.right e) = false := P.lt_irrefl r e
  rw [o1, o2, o3, o4]
  rfl

omit [DecidableEq V] [DecidableEq E] in
/-- Two edges with two different common ends are equal (`G` is simple). -/
theorem eq_of_two_ends {e f : E} {x y : V} (hxy : x ≠ y) (hex : G.Incident e x)
    (hey : G.Incident e y) (hfx : G.Incident f x) (hfy : G.Incident f y) : e = f := by
  apply G.simple
  unfold DGraph.Incident at hex hey hfx hfy
  rcases hex with h1 | h1 <;> rcases hey with h2 | h2 <;> rcases hfx with h3 | h3 <;>
    rcases hfy with h4 | h4
  all_goals first
    | exact absurd (h1.trans h2.symm) hxy
    | exact absurd (h3.trans h4.symm) hxy
    | exact Or.inl ⟨h1.symm.trans h3, h2.symm.trans h4⟩
    | exact Or.inr ⟨h1.symm.trans h3, h2.symm.trans h4⟩
    | exact Or.inl ⟨h2.symm.trans h4, h1.symm.trans h3⟩
    | exact Or.inr ⟨h2.symm.trans h4, h1.symm.trans h3⟩

/-- `[¬ Indep (C.a k) f] = [C.a k = f] + [f ∋ C.v k] + [f ∋ C.v (k+1)]` in `ZMod 2`. -/
theorem not_indep_split (C : GCycle G p) (hp : 3 ≤ p) (k : Fin p) (f : E) :
    ind (¬ G.Indep (C.a k) f) =
      ind (C.a k = f) + ind (G.Incident f (C.v k)) + ind (G.Incident f (C.v (nxt k))) := by
  have hk1 : G.Incident (C.a k) (C.v (nxt k)) := (C.incident_iff k _).mpr (Or.inr rfl)
  have hvv : C.v k ≠ C.v (nxt k) := fun h => nxt_ne_self (by omega) k (C.v_inj h).symm
  by_cases hef : C.a k = f
  · subst hef
    rw [ind_pos (show ¬ G.Indep (C.a k) (C.a k) from fun h => h.1 rfl), ind_pos rfl,
      ind_pos (C.inc_v k), ind_pos hk1]
    rfl
  · rw [ind_neg hef, zero_add]
    by_cases h1 : G.Incident f (C.v k)
    · have h2 : ¬ G.Incident f (C.v (nxt k)) :=
        fun h2 => hef (eq_of_two_ends hvv (C.inc_v k) hk1 h1 h2)
      rw [ind_pos (not_indep_of_common (C.inc_v k) h1), ind_pos h1, ind_neg h2, add_zero]
    · by_cases h2 : G.Incident f (C.v (nxt k))
      · rw [ind_pos (not_indep_of_common hk1 h2), ind_neg h1, ind_pos h2, zero_add]
      · rw [ind_neg h1, ind_neg h2, add_zero, ind_neg]
        rw [not_not]
        apply indep_of hef
        intro x hx1 hx2
        rcases (C.incident_iff k x).mp hx1 with rfl | rfl
        · exact h1 hx2
        · exact h2 hx2

/-- The non-independent pairs of edges of two cycles are, modulo 2, the equal pairs. -/
theorem sum_not_indep (hp : 3 ≤ p) (C : GCycle G p) (D : GCycle G q) :
    ∑ k, ∑ m, ind (¬ G.Indep (C.a k) (D.a m)) = ∑ k, ∑ m, ind (C.a k = D.a m) := by
  simp only [not_indep_split C hp, Finset.sum_add_distrib]
  have h : ∑ k, ∑ m, ind (G.Incident (D.a m) (C.v (nxt k))) =
      ∑ k, ∑ m, ind (G.Incident (D.a m) (C.v k)) :=
    nxt_bijective.sum_comp (fun k => ∑ m, ind (G.Incident (D.a m) (C.v k)))
  rw [h]
  linear_combination zmod2_add_self (∑ k, ∑ m, ind (G.Incident (D.a m) (C.v k)))

/-- The edge sum, cut along the edge `a k₀` of `C`, with no condition on common edges. -/
theorem esum_gen (P : Pattern G) (hp : 3 ≤ p) (C : GCycle G p) (D : GCycle G q) (k₀ : Fin p)
    (hDr : ∀ m, G.Indep (D.a m) (C.a k₀)) :
    ∑ k, ∑ m, psi P (C.a k₀) (C.a k) (D.a m) =
      (p : ZMod 2) * q + ∑ k, ∑ m, ind (¬ G.Indep (C.a k) (D.a m))
        + ∑ k, ∑ m, ind (C.a k = D.a m) := by
  have step : ∀ k m, psi P (C.a k₀) (C.a k) (D.a m) =
      ind (k ≠ k₀) * (1 + ind (G.Incident (C.a k) (G.hd (C.a k₀))))
        + ind (¬ G.Indep (C.a k) (D.a m)) + ind (C.a k = D.a m) := by
    intro k m
    by_cases hk : k = k₀
    · subst hk
      have hI : G.Indep (C.a k) (D.a m) := indep_comm.mp (hDr m)
      unfold psi
      rw [endsSum_self, ind_neg (fun h => h rfl), ind_neg (not_not.mpr hI), ind_neg hI.1]
      ring
    · have her : C.a k ≠ C.a k₀ := fun h => hk (C.a_inj hp h)
      by_cases hef : C.a k = D.a m
      · have hI := hDr m
        have hy : ¬ G.Incident (D.a m) (G.hd (C.a k₀)) := by
          rintro (h | h)
          · exact hI.2.2.1 h.symm
          · exact hI.2.2.2.2 h.symm
        rw [hef, psi_self P hI, ind_pos hk, ind_neg hy,
          ind_pos (show ¬ G.Indep (D.a m) (D.a m) from fun h => h.1 rfl), ind_pos rfl]
        rfl
      · rw [psi_eq P (hDr m) her hef, ind_pos hk, ind_not, ind_neg hef]
        linear_combination -(zmod2_add_self 1)
  simp only [step, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h1 : ∑ k : Fin p, (q : ZMod 2) * (ind (k ≠ k₀) * (1 + ind (G.Incident (C.a k)
      (G.hd (C.a k₀))))) = (q : ZMod 2) * ((p : ZMod 2) + 1 + 1) := by
    have e : ∑ k : Fin p, ind (k ≠ k₀) * (1 + ind (G.Incident (C.a k) (G.hd (C.a k₀)))) =
        ∑ k : Fin p, ind (k ≠ k₀)
          + ∑ k, ind (G.Incident (C.a k) (G.hd (C.a k₀))) * ind (k ≠ k₀) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [← Finset.mul_sum, e, sum_ne k₀, sum_at_head hp C k₀]
  rw [h1]
  linear_combination (q : ZMod 2) * zmod2_add_self 1

/-- **The two-cycle identity, general form.** For a (K2)-pattern, cycles `C`, `D` of lengths
`p, q ≥ 3` and an edge `r = C.a k₀` of `C` independent of every edge of `D` (the cycles may share
edges): `pq = Σ_{C.v k = D.v m} [off r] [off r] phi(k, m)` in `ZMod 2`. -/
theorem cycle_pair_identity (P : Pattern G) (hK : CondK2 P) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (C : GCycle G p) (D : GCycle G q) (k₀ : Fin p) (hDr : ∀ m, G.Indep (D.a m) (C.a k₀)) :
    (p : ZMod 2) * q =
      ∑ k, ∑ m, ind (C.v k = D.v m) * (ind (Off G (C.a k₀) (C.v k)) *
        (ind (Off G (C.a k₀) (D.v m)) * phi P (C.a k₀) C D k m)) := by
  rw [← vsum_diag P hK hp hq, vsum_eq_esum, esum_gen P hp C D k₀ hDr, sum_not_indep hp C D]
  linear_combination -(zmod2_add_self (∑ k, ∑ m, ind (C.a k = D.a m)))

/-! ## The theta law -/

omit [DecidableEq V] [DecidableEq E] in
/-- Two different leg ends are ordered one way or the other: `[X ≺ Y] + [Y ≺ X] = 1`. -/
theorem pc_pair (P : Pattern G) (r : E) {X Y : LegEnd E} (hX : Valid G r X) (hY : Valid G r Y)
    (h : X ≠ Y) : bz (prec P r X Y) + bz (prec P r Y X) = 1 := by
  rcases prec_total P r hX hY h with h1 | h1 <;> rw [h1, prec_asymm P r h1] <;> rfl

theorem ind_bool_eq (x y : Bool) : ind (x = y) = 1 + bz x + bz y := by
  cases x <;> cases y <;> rfl

theorem zmod2_sq (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

/-- `#{k < n : 0 < k < a} = a - 1` for `a ≤ n`. -/
theorem count_interior {n a : ℕ} (h : a ≤ n) :
    ∑ k : Fin n, ind (0 < k.val ∧ k.val < a) = ((a - 1 : ℕ) : ZMod 2) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ind (0 < i ∧ i < a)) n]
  unfold ind
  rw [Finset.sum_boole]
  have e : (Finset.range n).filter (fun i => 0 < i ∧ i < a) = Finset.Ioo 0 a := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
    omega
  rw [e, Nat.card_Ioo, Nat.sub_zero]

/-- The four pairs of legs at a common vertex `z` of two cycles, all four edges at `z`: only the
order of the leg ends counts. -/
theorem F_common (P : Pattern G) {r e f : E} {z : V} (he : G.Incident e z) (hf : G.Incident f z) :
    F P r e z f z = bz (prec P r (legEnd P r e z) (legEnd P r f z)) := by
  unfold F pc
  rw [mi_common P he hf, zero_add]

/-- **Theta law (Filković, Lemma 3.3 (c); Lovász–Pach–Szegedy, Lemma 2.3), for abstract
(K)-patterns, when one path has at least three edges.**

A theta graph is given by two cycles `X` (length `a + c`) and `Y` (length `a + b`) that share
exactly the path `A = X.v 0, …, X.v a` (the vertices `X.v k = Y.v k`, `k ≤ a`, and the edges
`X.a k = Y.a k`, `k < a`); the path `C = X.v a, …, X.v (a + c - 1), X.v 0` has `c ≥ 3` edges and
the path `B = Y.v a, …, Y.v (a + b - 1), Y.v 0` has `b ≥ 1` edges. At `u = X.v 0` the three paths
leave by `A_u = X.a 0`, `B_u = Y.a (a + b - 1)`, `C_u = X.a (a + c - 1)`; at `v = X.v a` they arrive
by `A_v = X.a (a - 1)`, `B_v = Y.a a`, `C_v = X.a a`. Then
`ab + bc + ca + [rot(u) on (A_u, B_u, C_u) = rot(v) on (A_v, B_v, C_v)] ≡ 0 (mod 2)`;
the indicator is `[ρ = ρ₀]` (the paths leave `u` and `v` in the same cyclic order). -/
theorem theta_law (P : Pattern G) (hK : CondK P) {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 3 ≤ c) (hab : 3 ≤ a + b) (X : GCycle G (a + c)) (Y : GCycle G (a + b))
    (hv : ∀ k m, X.v k = Y.v m ↔ (k.val = m.val ∧ k.val ≤ a))
    (he : ∀ (k : Fin (a + c)) (m : Fin (a + b)), k.val = m.val → k.val < a → X.a k = Y.a m) :
    ((a * b + b * c + c * a : ℕ) : ZMod 2) +
      ind (P.rot (X.v ⟨0, by omega⟩) (X.a ⟨0, by omega⟩) (Y.a ⟨a + b - 1, by omega⟩)
          (X.a ⟨a + c - 1, by omega⟩) =
        P.rot (X.v ⟨a, by omega⟩) (X.a ⟨a - 1, by omega⟩) (Y.a ⟨a, by omega⟩)
          (X.a ⟨a, by omega⟩)) = 0 := by
  have hp : 3 ≤ a + c := by omega
  -- the cut edge, interior to the path `C`
  set k₀ : Fin (a + c) := ⟨a + 1, by omega⟩ with hk₀
  have hnk : nxt k₀ = ⟨a + 2, by omega⟩ := by
    apply Fin.ext
    rw [nxt_val]
    split_ifs with h
    · simp only [hk₀] at h
      omega
    · rfl
  set r := X.a k₀ with hr
  have hnotY : ∀ j : Fin (a + c), a < j.val → ∀ m, X.v j ≠ Y.v m := by
    intro j hj m h
    have := ((hv j m).mp h).2
    omega
  have hDr : ∀ m, G.Indep (Y.a m) r := by
    intro m
    have hne : ∀ x, G.Incident (Y.a m) x → G.Incident r x → False := by
      intro x h1 h2
      obtain ⟨i, hi⟩ := Y.ends_in m h1
      rcases (X.incident_iff k₀ x).mp h2 with hx | hx
      · exact hnotY k₀ (by simp only [hk₀]; omega) i (hx.symm.trans hi)
      · exact hnotY (nxt k₀) (by rw [hnk]; simp only; omega) i (hx.symm.trans hi)
    exact indep_of (fun h => hne _ (Y.inc_v m) (h ▸ Y.inc_v m)) hne
  have key := cycle_pair_identity P hK.2 hp hab X Y k₀ hDr
  -- the vertices of `A` are off `r`
  have hoffX : ∀ k : Fin (a + c), k.val ≤ a → Off G r (X.v k) := by
    intro k hk
    apply X.off_of
    · intro h
      have := congrArg Fin.val h
      simp only [hk₀] at this
      omega
    · intro h
      have := congrArg Fin.val h
      rw [hnk] at this
      simp only at this
      omega
  -- the named indices
  set iu : Fin (a + c) := ⟨0, by omega⟩ with hiu
  set ju : Fin (a + b) := ⟨0, by omega⟩ with hju
  set iv : Fin (a + c) := ⟨a, by omega⟩ with hiv
  set jv : Fin (a + b) := ⟨a, by omega⟩ with hjv
  have hpiu : prv iu = ⟨a + c - 1, by omega⟩ := Fin.ext (by rw [prv_val]; simp [hiu])
  have hpju : prv ju = ⟨a + b - 1, by omega⟩ := Fin.ext (by rw [prv_val]; simp [hju])
  have hpiv : prv iv = ⟨a - 1, by omega⟩ := by
    apply Fin.ext
    rw [prv_val]
    simp only [hiv]
    split_ifs <;> omega
  have hpjv : prv jv = ⟨a - 1, by omega⟩ := by
    apply Fin.ext
    rw [prv_val]
    simp only [hjv]
    split_ifs <;> omega
  set ru := P.rot (X.v iu) (X.a iu) (Y.a ⟨a + b - 1, by omega⟩) (X.a ⟨a + c - 1, by omega⟩)
    with hru
  set rv := P.rot (X.v iv) (X.a ⟨a - 1, by omega⟩) (Y.a jv) (X.a iv) with hrv
  -- the hub terms and the interior terms
  have hphi : ∀ k : Fin (a + c), ∀ hk : k.val ≤ a,
      phi P r X Y k ⟨k.val, by omega⟩ =
        ind (k = iu) * bz ru + ind (k = iv) * bz rv + ind (0 < k.val ∧ k.val < a) := by
    intro k hk
    set m : Fin (a + b) := ⟨k.val, by omega⟩ with hm
    have hzm : Y.v m = X.v k := ((hv k m).mpr ⟨rfl, hk⟩).symm
    have hz := hoffX k hk
    have e1 : G.Incident (X.a (prv k)) (X.v k) := X.inc_prv k
    have e2 : G.Incident (X.a k) (X.v k) := X.inc_v k
    have f1 : G.Incident (Y.a (prv m)) (X.v k) := hzm ▸ Y.inc_prv m
    have f2 : G.Incident (Y.a m) (X.v k) := hzm ▸ Y.inc_v m
    have v1 := legEnd_valid P (r := r) e1 hz
    have v2 := legEnd_valid P (r := r) e2 hz
    have w1 := legEnd_valid P (r := r) f1 hz
    have w2 := legEnd_valid P (r := r) f2 hz
    have n12 : X.a (prv k) ≠ X.a k := X.a_prv_ne hp k
    have m12 : Y.a (prv m) ≠ Y.a m := Y.a_prv_ne hab m
    unfold phi
    rw [hzm, F_common P e1 f1, F_common P e1 f2, F_common P e2 f1, F_common P e2 f2]
    rcases Nat.eq_zero_or_pos k.val with h0 | h0
    · -- the vertex `u`
      have hk' : k = iu := Fin.ext h0
      have hm' : m = ju := Fin.ext (by simp only [hm, hju]; exact h0)
      have hA : Y.a m = X.a k := (he k m rfl (by omega)).symm
      have hkv : k ≠ iv := fun h => by
        have := congrArg Fin.val h
        simp only [hiv] at this
        omega
      rw [ind_pos hk', ind_neg hkv, ind_neg (by omega), one_mul, zero_mul, add_zero, add_zero]
      -- `C_u = X.a (prv k)`, `B_u = Y.a (prv m)`, `A_u = X.a k = Y.a m`
      have hBC : Y.a (prv m) ≠ X.a (prv k) := by
        intro h
        have hx : G.Incident (Y.a (prv m)) (X.v (prv k)) := by
          rw [h]; exact X.inc_v (prv k)
        obtain ⟨i, hi⟩ := Y.ends_in _ hx
        apply hnotY (prv k) _ i hi
        rw [hk', hpiu]
        simp only
        omega
      have hAB : X.a k ≠ Y.a (prv m) := by rw [← hA]; exact m12.symm
      have hru' : ru = P.rot (X.v k) (X.a k) (Y.a (prv m)) (X.a (prv k)) := by
        rw [hru, hk', hm', hpju, hpiu]
      have hk1 := k1_between P hK.1 hz e2 f1 e1 hAB hBC n12.symm
      rw [hA, hru', ← hk1, between_bz P r w1 v2 v1 (legEnd_ne_lab P hAB.symm)
        (legEnd_ne_lab P hBC) (legEnd_ne_lab P n12.symm), prec_irrefl, RankParity.bz_false]
      ring
    · have hkm : (prv k).val = (prv m).val := by
        rw [prv_val, prv_val, if_neg (by omega), if_neg (by simp only [hm]; omega)]
      have hpk : (prv k).val = k.val - 1 := by rw [prv_val, if_neg (by omega)]
      have hku : k ≠ iu := fun h => by
        have := congrArg Fin.val h
        simp only [hiu] at this
        omega
      have hA1 : X.a (prv k) = Y.a (prv m) := he _ _ hkm (by omega)
      rcases Nat.lt_or_ge k.val a with hlt | hge
      · -- an interior vertex of `A`
        have hA2 : X.a k = Y.a m := he _ _ rfl hlt
        have hkv : k ≠ iv := fun h => by
          have := congrArg Fin.val h
          simp only [hiv] at this
          omega
        rw [ind_neg hku, ind_neg hkv, ind_pos ⟨h0, hlt⟩, ← hA1, ← hA2, prec_irrefl, prec_irrefl,
          RankParity.bz_false]
        have := pc_pair P r v1 v2 (legEnd_ne_lab P n12)
        linear_combination this
      · -- the vertex `v`
        have hka : k.val = a := by omega
        have hk' : k = iv := Fin.ext hka
        have hm' : m = jv := Fin.ext (by simp only [hm, hjv]; exact hka)
        have hBC : Y.a m ≠ X.a k := by
          intro h
          have hx : G.Incident (Y.a m) (X.v (nxt k)) := by
            rw [h]; exact (X.incident_iff _ _).mpr (Or.inr rfl)
          obtain ⟨i, hi⟩ := Y.ends_in _ hx
          apply hnotY (nxt k) _ i hi
          rw [nxt_val]
          split_ifs <;> omega
        have hAB : X.a (prv k) ≠ Y.a m := by rw [hA1]; exact m12
        have hrv' : rv = P.rot (X.v k) (X.a (prv k)) (Y.a m) (X.a k) := by
          rw [hrv, hk', hm', hpiv]
        have hk1 := k1_between P hK.1 hz e1 f2 e2 hAB hBC n12
        rw [ind_neg hku, ind_pos hk', ind_neg (by omega), zero_mul, one_mul, zero_add, add_zero,
          ← hA1, hrv', ← hk1, between_bz P r w2 v1 v2 (legEnd_ne_lab P hAB.symm)
          (legEnd_ne_lab P hBC) (legEnd_ne_lab P n12), prec_irrefl, RankParity.bz_false]
        ring
  -- the rows of the vertex sum
  have hrow : ∀ k : Fin (a + c), ∑ m, ind (X.v k = Y.v m) * (ind (Off G r (X.v k)) *
      (ind (Off G r (Y.v m)) * phi P r X Y k m)) =
        ind (k = iu) * bz ru + ind (k = iv) * bz rv + ind (0 < k.val ∧ k.val < a) := by
    intro k
    by_cases hk : k.val ≤ a
    · set m₀ : Fin (a + b) := ⟨k.val, by omega⟩ with hm₀
      have hind : ∀ m, ind (X.v k = Y.v m) = ind (m = m₀) := by
        intro m
        apply ind_congr
        rw [hv]
        constructor
        · rintro ⟨h1, -⟩
          exact Fin.ext h1.symm
        · rintro rfl
          exact ⟨rfl, hk⟩
      have hzm : Y.v m₀ = X.v k := ((hv k m₀).mpr ⟨rfl, hk⟩).symm
      simp only [hind]
      rw [sum_ind_eq, hzm, ind_pos (hoffX k hk), one_mul, one_mul]
      exact hphi k hk
    · have hind : ∀ m, ind (X.v k = Y.v m) = 0 := fun m => ind_neg (fun h => hk ((hv k m).mp h).2)
      simp only [hind, zero_mul, Finset.sum_const_zero]
      have hku : k ≠ iu := fun h => hk (by rw [h, hiu]; exact Nat.zero_le a)
      have hkv : k ≠ iv := fun h => hk (by rw [h, hiv])
      rw [ind_neg hku, ind_neg hkv, ind_neg (by omega)]
      ring
  rw [← hr] at key
  simp only [hrow, Finset.sum_add_distrib, sum_ind_eq] at key
  rw [count_interior (by omega : a ≤ a + c)] at key
  rw [ind_bool_eq]
  push_cast at key ⊢
  rw [Nat.cast_sub ha] at key
  push_cast at key
  linear_combination key + zmod2_add_self (bz ru) + zmod2_add_self (bz rv)
    - zmod2_sq (a : ZMod 2)

end ConwayThrackle.Gen
