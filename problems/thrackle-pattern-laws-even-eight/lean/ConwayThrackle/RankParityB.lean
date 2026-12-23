import ConwayThrackle.RankParityA

set_option autoImplicit false

/-!
# The order part of the double sum

For independent `aᵢ, aⱼ`, `i < j`, cut along `r = aᵢ`: the order part of the double sum of (K2) over
`S × S'` is (`sumB_eq`)

`Σ_{g ∈ G} [g <ᵣ aⱼ] + Σ_{h ∈ H} [h <ᵣ aⱼ] + #H`

in `ZMod 2`, where `G` is the set of `S`-edges independent of `r` (`a_{i+2}, …, a_{j-1}`) and `H`
the set of `S'`-edges independent of `r` (`a_{j+1}, …, a_{i-2}`). The two ends of an edge `g` of
`I(r)` act on a third leg end `X` together as the level function `lam g X` (`lam_left`,
`lam_right`): `[g <ᵣ h]` for a side end of `h`, `1` at the corner `y`, `0` at the corner `x`.
-/

namespace ConwayThrackle.RankParity

variable {n : ℕ}

/-- The joint action of the two ends of `g ∈ I(r)` on a leg end. -/
def lam (P : Pattern n) (r g : Fin n) : LegEnd n → ZMod 2
  | .left h => bz (P.lt r g h)
  | .cornerY _ => 1
  | .right h => bz (P.lt r g h)
  | .cornerX _ => 0

theorem lam_left (P : Pattern n) {r g : Fin n} {X : LegEnd n} (hg : Indep r g) (hX : Valid r X)
    (hXg : lab X ≠ g) :
    bz (prec P r (.left g) X) + bz (prec P r (.right g) X) = lam P r g X := by
  cases X with
  | left h =>
    change bz (P.lt r g h) + bz false = bz (P.lt r g h)
    rw [bz_false, add_zero]
  | cornerY h => rfl
  | right h =>
    change bz true + bz (P.lt r h g) = bz (P.lt r g h)
    rw [bz_lt_flip P hX hg hXg, bz_true]
  | cornerX h => rfl

theorem lam_right (P : Pattern n) {r g : Fin n} {X : LegEnd n} (hg : Indep r g) (hX : Valid r X)
    (hXg : lab X ≠ g) :
    bz (prec P r X (.left g)) + bz (prec P r X (.right g)) = lam P r g X := by
  cases X with
  | left h =>
    change bz (P.lt r h g) + bz true = bz (P.lt r g h)
    rw [bz_lt_flip P hX hg hXg, bz_true, add_comm]
  | cornerY h => rfl
  | right h =>
    change bz false + bz (P.lt r g h) = bz (P.lt r g h)
    rw [bz_false, zero_add]
  | cornerX h => rfl

/-- The two legs of an edge of `I(r)` end at its left end and its right end. -/
theorem legEnd_pair (P : Pattern n) (hn : 2 ≤ n) {r e : Fin n} (hi : Indep e r)
    (G : LegEnd n → ZMod 2) :
    G (legEnd P r e (tl e)) + G (legEnd P r e (hd e)) = G (.left e) + G (.right e) := by
  have hth := tl_ne_hd hn e
  unfold legEnd
  rw [if_pos hi, if_pos hi]
  by_cases hs : P.sgn e r = 1
  · simp [hs, hth.symm]
  · simp [hs, hth.symm, add_comm]

theorem lam_legEnd (P : Pattern n) {r s : Fin n} (hs : Indep s r) (g z : Fin n) :
    lam P r g (legEnd P r s z) = bz (P.lt r g s) := by
  unfold legEnd
  rw [if_pos hs]
  split_ifs <;> rfl

/-- The corner leg ends and the two ends of `aⱼ` cancel in pairs. -/
theorem corner_cancel (P : Pattern n) (hn : 2 ≤ n) {r s : Fin n} (hs : Indep s r) (c : Fin n) :
    bz (prec P r (.cornerY c) (legEnd P r s (hd s)))
      + bz (prec P r (legEnd P r s (tl s)) (legEnd P r s (hd s))) = 0 := by
  have hth := tl_ne_hd hn s
  unfold legEnd
  rw [if_pos hs, if_pos hs]
  by_cases h : P.sgn s r = 1
  · rw [if_pos (show decide (tl s = tl s) = decide (P.sgn s r = 1) by simp [h]),
      if_neg (show ¬ decide (hd s = tl s) = decide (P.sgn s r = 1) by simp [h, hth.symm])]
    rfl
  · rw [if_neg (show ¬ decide (tl s = tl s) = decide (P.sgn s r = 1) by simp [h]),
      if_pos (show decide (hd s = tl s) = decide (P.sgn s r = 1) by simp [h, hth.symm])]
    rfl

theorem legEnd_cy (P : Pattern n) (i : Fin n) :
    legEnd P i (hd i) (hd (hd i)) = .cornerY (hd i) := by
  unfold legEnd
  rw [if_neg (fun h => h.2.2.1 rfl), if_pos (show Incident (hd i) (hd i) from Or.inl rfl)]

theorem legEnd_cx (P : Pattern n) (hn : 3 ≤ n) (i : Fin n) :
    legEnd P i (prv i) (tl (prv i)) = .cornerX (prv i) := by
  have hx : hd (prv i) = tl i := nxt_prv i
  have hy : ¬ Incident (prv i) (hd i) := by
    rintro (h | h)
    · have h1 := congrArg Fin.val h
      have := nxt_spec i; have := prv_spec i
      simp only [tl, hd] at h1
      omega
    · rw [hx] at h
      exact tl_ne_hd (by omega) i h.symm
  unfold legEnd
  rw [if_neg (fun h => h.2.2.2.1 hx), if_neg hy]

section Sides

variable {i j : Fin n}

theorem v_cy (hn : 5 ≤ n) (hij : i < j) (hind : Indep i j) : eS i j (hd i) := by
  have := vals_of_indep hn hij hind; have := nxt_spec i; have := j.isLt
  cyc

theorem v_cx (hn : 5 ≤ n) (hij : i < j) (hind : Indep i j) : inT i j (prv i) := by
  have := vals_of_indep hn hij hind; have := prv_spec i; have := j.isLt
  cyc

theorem v_eS_indep (hn : 5 ≤ n) (hij : i < j) (hind : Indep i j) {e : Fin n} (he : eS i j e) :
    Indep e i ↔ e ≠ hd i := by
  have := vals_of_indep hn hij hind; have := nxt_spec e; have := nxt_spec i; have := j.isLt
  cyc

theorem v_inT_indep (hn : 5 ≤ n) (hij : i < j) (hind : Indep i j) {e : Fin n} (he : inT i j e) :
    Indep e i ↔ e ≠ prv i := by
  have := vals_of_indep hn hij hind; have := nxt_spec e; have := nxt_spec i; have := prv_spec i
  have := j.isLt
  cyc

theorem eS_ne_inT {e f : Fin n} (he : eS i j e) (hf : inT i j f) : e ≠ f := by
  rintro rfl
  exact eS_not_inT he hf

end Sides

/-- The number (mod 2) of leg ends of `S'` above the leg end `X`. -/
def Phi (P : Pattern n) (i j : Fin n) (X : LegEnd n) : ZMod 2 :=
  ∑ f : Fin n, ∑ w : Fin n, ind (inT i j w ∧ Incident f w) * bz (prec P i X (legEnd P i f w))

theorem sumB_Phi (P : Pattern n) (i j : Fin n) :
    sumB P i j = ∑ e : Fin n, ∑ z : Fin n,
      ind (inS i j z ∧ Incident e z) * Phi P i j (legEnd P i e z) := by
  unfold sumB Phi
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  unfold pc
  ring

theorem prec_side_cornerX (P : Pattern n) {r s : Fin n} (hs : Indep s r) (z c : Fin n) :
    prec P r (legEnd P r s z) (.cornerX c) = true := by
  unfold legEnd
  rw [if_pos hs]
  split_ifs <;> rfl

section Order

variable (P : Pattern n) {i j : Fin n} (hn : 5 ≤ n) (hij : i < j) (hind : Indep i j)
include hn hij hind

/-- The leg ends of `S'` above a leg end `X` whose edge is not an `S'`-edge. -/
theorem Phi_eq {X : LegEnd n} (hX : Valid i X) (hXl : ∀ f : Fin n, inT i j f → lab X ≠ f) :
    Phi P i j X = bz (prec P i X (legEnd P i j (hd j))) + bz (prec P i X (.cornerX (prv i)))
      + ∑ f : Fin n, ind (inT i j f ∧ f ≠ prv i) * lam P i f X := by
  have hcx := v_cx hn hij hind
  have hji : Indep j i := (indep_comm i j).mp hind
  unfold Phi
  have key : ∀ f : Fin n,
      ∑ w : Fin n, ind (inT i j w ∧ Incident f w) * bz (prec P i X (legEnd P i f w))
        = ind (f = j) * bz (prec P i X (legEnd P i j (hd j)))
          + ind (f = prv i) * bz (prec P i X (.cornerX (prv i)))
          + ind (inT i j f ∧ f ≠ prv i) * lam P i f X := by
    intro f
    rw [sum_legs (p := inT i j) (by omega)]
    rcases cls4 hij f with rfl | rfl | hf | hf
    · obtain ⟨-, -, h3, h4⟩ := v_r hn hij hind
      rw [ind_neg h3, ind_neg h4, ind_neg (ne_of_lt hij), ind_neg (prv_ne_self (by omega) f).symm,
        ind_neg (fun h => (v_inT_ne hij h.1).1 rfl)]
      ring
    · obtain ⟨-, h2, h3, -⟩ := v_j hn hij hind
      rw [ind_neg h2, ind_pos h3, ind_pos rfl, ind_neg (fun h => (v_inT_ne hij hcx).2 h.symm),
        ind_neg (fun h => (v_inT_ne hij h.1).2 rfl)]
      ring
    · obtain ⟨g1, g2⟩ := v_eS_notT hn hij hind hf
      rw [ind_neg g1, ind_neg g2, ind_neg (v_eS_ne hf).2, ind_neg (eS_ne_inT hf hcx),
        ind_neg (fun h => eS_not_inT hf h.1)]
      ring
    · by_cases hfx : f = prv i
      · subst hfx
        have hni : ¬ Indep (prv i) i := fun h => (v_inT_indep hn hij hind hf).mp h rfl
        rw [ind_pos (v_inT_tl hf), ind_neg (fun h => hni ((v_inT_hd hn hij hind hf).mp h)),
          legEnd_cx P (by omega), ind_neg (v_inT_ne hij hf).2, ind_pos rfl,
          ind_neg (fun h => h.2 rfl)]
        ring
      · have hfi : Indep f i := (v_inT_indep hn hij hind hf).mpr hfx
        rw [ind_pos (v_inT_tl hf), ind_pos ((v_inT_hd hn hij hind hf).mpr hfi), one_mul, one_mul,
          legEnd_pair P (by omega) hfi (fun Y => bz (prec P i X Y)),
          lam_right P ((indep_comm f i).mp hfi) hX (hXl f hf), ind_neg (v_inT_ne hij hf).2,
          ind_neg hfx, ind_pos ⟨hf, hfx⟩]
        ring
  rw [Finset.sum_congr rfl (fun f _ => key f), Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_ind_eq, sum_ind_eq]

theorem sumB_eq : sumB P i j = ∑ e : Fin n, ind (eS i j e ∧ e ≠ hd i) * bz (P.lt i e j)
    + ∑ f : Fin n, ind (inT i j f ∧ f ≠ prv i) * bz (P.lt i f j)
    + ∑ f : Fin n, ind (inT i j f ∧ f ≠ prv i) := by
  have hcy := v_cy hn hij hind
  have hcx := v_cx hn hij hind
  have hji : Indep j i := (indep_comm i j).mp hind
  obtain ⟨hj1, -, -, hj4⟩ := v_j hn hij hind
  have hjt1 : tl j ≠ tl i := fun h => (ne_of_lt hij) h.symm
  have hjt2 : tl j ≠ hd i := fun h => by
    have h1 := congrArg Fin.val h
    have h2 := hd_val_of_lt hij
    unfold inS at hj1
    omega
  rw [sumB_Phi]
  have key : ∀ e : Fin n,
      ∑ z : Fin n, ind (inS i j z ∧ Incident e z) * Phi P i j (legEnd P i e z)
        = ind (e = j) * Phi P i j (legEnd P i j (tl j))
          + ind (e = hd i) * Phi P i j (.cornerY (hd i))
          + ind (eS i j e ∧ e ≠ hd i) * (Phi P i j (.left e) + Phi P i j (.right e)) := by
    intro e
    rw [sum_legs (p := inS i j) (by omega)]
    rcases cls4 hij e with rfl | rfl | he | he
    · obtain ⟨h1, h2, -, -⟩ := v_r hn hij hind
      rw [ind_neg h1, ind_neg h2, ind_neg (ne_of_lt hij),
        ind_neg (show e ≠ hd e from tl_ne_hd (by omega) e),
        ind_neg (fun h => (v_eS_ne h.1).1 rfl)]
      ring
    · rw [ind_pos hj1, ind_neg hj4, ind_pos rfl, ind_neg (fun h => (v_eS_ne hcy).2 h.symm),
        ind_neg (fun h => (v_eS_ne h.1).2 rfl)]
      ring
    · by_cases hey : e = hd i
      · subst hey
        have hni : ¬ Indep (hd i) i := fun h => (v_eS_indep hn hij hind he).mp h rfl
        rw [ind_neg (fun h => hni ((v_eS_tl hn hij hind he).mp h)),
          ind_pos (v_eS_hd hn hij hind he), legEnd_cy P, ind_neg (v_eS_ne he).2, ind_pos rfl,
          ind_neg (fun h => h.2 rfl)]
        ring
      · have hei : Indep e i := (v_eS_indep hn hij hind he).mpr hey
        rw [ind_pos ((v_eS_tl hn hij hind he).mpr hei), ind_pos (v_eS_hd hn hij hind he),
          one_mul, one_mul, legEnd_pair P (by omega) hei (Phi P i j), ind_neg (v_eS_ne he).2,
          ind_neg hey, ind_pos ⟨he, hey⟩]
        ring
    · obtain ⟨h1, h2⟩ := v_inT_notS hn hij hind he
      rw [ind_neg h1, ind_neg h2, ind_neg (v_inT_ne hij he).2,
        ind_neg (fun h => eS_ne_inT hcy he h.symm), ind_neg (fun h => eS_not_inT h.1 he)]
      ring
  rw [Finset.sum_congr rfl (fun e _ => key e), Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_ind_eq, sum_ind_eq]
  -- the leg ends `t = E(aⱼ, vⱼ)`, `u = E(aⱼ, v_{j+1})`, the corners
  have hu : Valid i (legEnd P i j (hd j)) :=
    legEnd_valid P i (Or.inr rfl) (fun h => (v_r hn hij hind).2.2.1 (h ▸ (v_j hn hij hind).2.2.1))
      (fun h => (v_r hn hij hind).2.2.2 (h ▸ (v_j hn hij hind).2.2.1))
  have ht : Valid i (legEnd P i j (tl j)) := legEnd_valid P i (Or.inl rfl) hjt1 hjt2
  have hcxv : Valid i (.cornerX (prv i) : LegEnd n) := nxt_prv i
  have hG : ∀ e : Fin n,
      ind (eS i j e ∧ e ≠ hd i) * (Phi P i j (.left e) + Phi P i j (.right e))
        = ind (eS i j e ∧ e ≠ hd i) * bz (P.lt i e j) := by
    intro e
    by_cases he : eS i j e ∧ e ≠ hd i
    · have hie : Indep i e := (indep_comm e i).mp ((v_eS_indep hn hij hind he.1).mpr he.2)
      have hl : ∀ f : Fin n, inT i j f → lab (.left e : LegEnd n) ≠ f :=
        fun f hf => eS_ne_inT he.1 hf
      have hr : ∀ f : Fin n, inT i j f → lab (.right e : LegEnd n) ≠ f :=
        fun f hf => eS_ne_inT he.1 hf
      rw [Phi_eq P hn hij hind (X := .left e) hie hl, Phi_eq P hn hij hind (X := .right e) hie hr]
      have h1 := lam_left P hie hu (by rw [lab_legEnd]; exact fun h => (v_eS_ne he.1).2 h.symm)
      rw [lam_legEnd P hji] at h1
      have h2 : bz (prec P i (.left e) (.cornerX (prv i)))
          + bz (prec P i (.right e) (.cornerX (prv i))) = 0 :=
        lam_left P hie hcxv (fun h => eS_ne_inT he.1 hcx h.symm)
      have h3 : ∑ f : Fin n, ind (inT i j f ∧ f ≠ prv i) * lam P i f (.left e)
          = ∑ f : Fin n, ind (inT i j f ∧ f ≠ prv i) * lam P i f (.right e) := rfl
      rw [ind_pos he]
      linear_combination h1 + h2 + h3
        + zmod2_add_self (∑ f : Fin n, ind (inT i j f ∧ f ≠ prv i) * lam P i f (.right e))
    · rw [ind_neg he]; ring
  rw [Finset.sum_congr rfl (fun e _ => hG e)]
  rw [Phi_eq P hn hij hind ht (fun f hf => by rw [lab_legEnd]; exact (v_inT_ne hij hf).2.symm),
    Phi_eq P hn hij hind (X := .cornerY (hd i)) rfl (fun f hf => eS_ne_inT hcy hf),
    prec_side_cornerX P hji (tl j) (prv i)]
  have h4 : ∑ f : Fin n, ind (inT i j f ∧ f ≠ prv i) * lam P i f (legEnd P i j (tl j))
      = ∑ f : Fin n, ind (inT i j f ∧ f ≠ prv i) * bz (P.lt i f j) :=
    Finset.sum_congr rfl (fun f _ => by rw [lam_legEnd P hji])
  have h5 : ∑ f : Fin n, ind (inT i j f ∧ f ≠ prv i) * lam P i f (.cornerY (hd i))
      = ∑ f : Fin n, ind (inT i j f ∧ f ≠ prv i) := by
    simp [lam]
  have h6 : prec P i (.cornerY (hd i)) (.cornerX (prv i)) = true := rfl
  have hcc := corner_cancel P (by omega) hji (hd i)
  rw [h4, h5, h6, bz_true]
  linear_combination hcc + zmod2_add_self 1

end Order

end ConwayThrackle.RankParity
