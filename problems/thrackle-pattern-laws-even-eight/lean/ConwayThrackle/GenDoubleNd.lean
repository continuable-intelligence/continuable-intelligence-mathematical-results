import ConwayThrackle.GenDoubleK

set_option autoImplicit false

/-!
# Condition (K) of the doubled pattern at the non-degenerate instances

An instance `(r, z, w)` of `dbl P` on `C_{2k}` (`k` odd, `k ≥ 3`) is *non-degenerate* when `z` and
`w` are admissible for `r` (`Adm`: off the ends of `r`, with projections off the ends of `proj r`)
and `proj z ≠ proj w`; in offsets from `r` (`off`), `z - r, w - r ∉ {0, 1, k, k + 1}` and `z - r ≢ w
- r` mod `k`. The projection need not be faithful on the five edges of such an instance, and still
equation (1) for `dbl P` there is equation (1) for `P` at the projected instance, for every pattern
`P` (`k2R_dbl_nd`); (K) of `P` gives it (`k2R_dbl_nd_of_condK`).

Mechanism. A pair of edges of the instance on which the projection is not faithful contributes `0`
on both sides (`term_nd`). Among the side ends on `r`, the copy `sh (k + 1) r` crosses `r` last and
plays the corner `y` of `P`, the copy `sh (k - 1) r` crosses `r` right after the twin and plays the
corner `x` (`liftE`, `legEnd_lift`); the lift keeps the order of the ends (`prec_lift`, `prec_map`),
except that a left end at `sh (k - 1) r` moves from first to last, a rotation, which leaves cyclic
betweenness unchanged (`pair_rot`, `between_inst`).
-/

namespace ConwayThrackle.Double

open ConwayThrackle.RankParity

variable {k : ℕ}

theorem faith_of (hk : 3 ≤ k) {a b : Fin (2 * k)} (h0 : b ≠ sh k a) (h1 : b ≠ sh (k - 1) a)
    (h2 : b ≠ sh (k + 1) a) : Faith a b := by
  refine ⟨fun hp => ?_, ?_⟩
  · rw [proj_eq_iff] at hp
    rw [Ne, eq_sh_iff (by omega)] at h0
    have := a.isLt
    have := b.isLt
    exact Fin.ext (by omega)
  · rw [indep_proj_iff hk]
    exact ⟨fun h => ⟨h, h0, h1, h2⟩, fun h => h.1⟩

theorem not_faith (hk : 3 ≤ k) {a b : Fin (2 * k)} (h : ¬ Faith a b) :
    b = sh k a ∨ b = sh (k - 1) a ∨ b = sh (k + 1) a := by
  by_contra hc
  simp only [not_or] at hc
  exact h (faith_of hk hc.1 hc.2.1 hc.2.2)

theorem blk_eq_zero (s : Fin (2 * k)) : blk s (sh k s) = 0 := by
  unfold blk
  rw [if_pos rfl]

theorem blk_eq_one (hk : 3 ≤ k) (s : Fin (2 * k)) : blk s (sh (k - 1) s) = 1 := by
  unfold blk
  rw [if_neg, if_pos rfl]
  intro h
  rw [eq_sh_iff (by omega), sh_val (by omega)] at h
  have := s.isLt
  split_ifs at h <;> omega

theorem blk_eq_three (hk : 3 ≤ k) (s : Fin (2 * k)) : blk s (sh (k + 1) s) = 3 := by
  unfold blk
  rw [if_neg, if_neg, if_pos rfl]
  · intro h
    rw [eq_sh_iff (by omega), sh_val (by omega)] at h
    have := s.isLt
    split_ifs at h <;> omega
  · intro h
    rw [eq_sh_iff (by omega), sh_val (by omega)] at h
    have := s.isLt
    split_ifs at h <;> omega

theorem blk_ne_zero {s t : Fin (2 * k)} (h : t ≠ sh k s) : blk s t ≠ 0 := by
  unfold blk
  split_ifs <;> simp_all

theorem blk_ne_one {s t : Fin (2 * k)} (h : t ≠ sh (k - 1) s) : blk s t ≠ 1 := by
  unfold blk
  split_ifs <;> simp_all

theorem blk_ne_three {s t : Fin (2 * k)} (h : t ≠ sh (k + 1) s) : blk s t ≠ 3 := by
  unfold blk
  split_ifs <;> simp_all

theorem blk_le (s t : Fin (2 * k)) : blk s t ≤ 3 := by
  unfold blk
  split_ifs <;> omega

/-- Outside the middle block the doubled order compares blocks. -/
theorem dlt_eq_blk (P : Pattern k) {s t u : Fin (2 * k)} (h : blk s t ≠ 2 ∨ blk s u ≠ 2) :
    dlt P s t u = (decide (Indep s t) && decide (Indep s u) && decide (blk s t < blk s u)) := by
  unfold dlt
  rcases h with h | h <;> simp [h]

/-- An offset between `2` and `2k - 2` gives an independent pair. -/
theorem indep_sh (s : Fin (2 * k)) {m : ℕ} (h1 : 2 ≤ m) (h2 : m + 2 ≤ 2 * k) :
    Indep s (sh m s) := by
  rw [indep_val, sh_val (by omega)]
  have := s.isLt
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## Admissible vertices: off `r`, and the projection off `proj r` -/

/-- The vertex `v` of `C_{2k}` is admissible for the cut edge `r`: it is not an end of `r`, and
its projection is not an end of `proj r`. -/
def Adm (r v : Fin (2 * k)) : Prop :=
  v ≠ tl r ∧ v ≠ hd r ∧ proj v ≠ tl (proj r) ∧ proj v ≠ hd (proj r)

theorem adm_vals {r v : Fin (2 * k)} (h : Adm r v) :
    v.val ≠ r.val ∧ v.val ≠ (nxt r).val ∧ v.val ≠ r.val + k ∧ r.val ≠ v.val + k ∧
      v.val ≠ (nxt r).val + k ∧ (nxt r).val ≠ v.val + k := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold tl hd at *
  rw [← proj_nxt] at h4
  rw [Ne, proj_eq_iff] at h3 h4
  refine ⟨fun e => h1 (Fin.ext e), fun e => h2 (Fin.ext e), ?_, ?_, ?_, ?_⟩ <;> omega

theorem proj_ne_of_adm {r v e : Fin (2 * k)} (h : Adm r v) (hev : e = prv v ∨ e = v) :
    proj e ≠ proj r := by
  obtain ⟨_, _, h3, h4⟩ := h
  rcases hev with rfl | rfl
  · rw [proj_prv]
    intro h
    apply h4
    unfold hd
    rw [← h, nxt_prv]
  · exact h3

theorem ne_of_adm {r v e : Fin (2 * k)} (h : Adm r v) (hev : e = prv v ∨ e = v) : e ≠ r := by
  obtain ⟨h1, h2, _, _⟩ := h
  rcases hev with rfl | rfl
  · intro h
    apply h2
    unfold hd
    rw [← h, nxt_prv]
  · exact h1

/-! ## The leg of an edge at an admissible vertex -/

theorem meetsLeg_nd (hk : 3 ≤ k) (hodd : k % 2 = 1) (P : Pattern k) {r e z f : Fin (2 * k)}
    (hz : Adm r z) (hez : e = prv z ∨ e = z) (hef : Faith e f) (hie : Indep e f)
    (hfr : proj f ≠ proj r) :
    MeetsLeg (dbl hk hodd P) r e z f ↔ MeetsLeg P (proj r) (proj e) (proj z) (proj f) := by
  by_cases her : Faith e r
  · exact meetsLeg_dbl hk hodd P hez her hef hie hfr
  have hr := not_faith hk her
  have hip : ¬ Indep (proj e) (proj r) := by
    rw [indep_proj_iff hk]
    rintro ⟨_, h0, h1, h2⟩
    rcases hr with h | h | h
    · exact h0 h
    · exact h1 h
    · exact h2 h
  refine ⟨fun _ => Or.inl hip, fun _ => ?_⟩
  by_cases hi : Indep e r
  swap
  · exact Or.inl hi
  have hv := adm_vals hz
  have hnr := nxt_val r
  have hpz := prv_val z
  have := r.isLt
  have := z.isLt
  have hf2 : blk e f = 2 := blk_of_faith hk hef hie
  rcases hez with rfl | rfl
  · -- the edge entering `z`: `r` is its second crossing (`r = sh (k - 1) e`)
    have h1 : r = sh (k - 1) (prv z) := by
      rcases hr with h | h | h
      · exfalso
        rw [eq_sh_iff (by omega)] at h
        split_ifs at hpz hnr <;> omega
      · exact h
      · exfalso
        rw [eq_sh_iff (by omega)] at h
        split_ifs at hpz hnr <;> omega
    refine Or.inr (Or.inr ⟨(nxt_prv z).symm, ?_⟩)
    have hb : blk (prv z) r = 1 := by rw [h1]; exact blk_eq_one hk _
    change dlt P (prv z) r f = true
    rw [dlt_eq_blk (s := prv z) (t := r) (u := f) P (by omega), hb, hf2]
    simp [hi, hie]
  · -- the edge leaving `z`: `r` is its last crossing (`r = sh (k + 1) e`)
    have h1 : r = sh (k + 1) e := by
      rcases hr with h | h | h
      · exfalso
        rw [eq_sh_iff (by omega)] at h
        split_ifs at hnr <;> omega
      · exfalso
        rw [eq_sh_iff (by omega)] at h
        split_ifs at hnr <;> omega
      · exact h
    refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    have hb : blk e r = 3 := by rw [h1]; exact blk_eq_three hk _
    change dlt P e f r = true
    rw [dlt_eq_blk (s := e) (t := f) (u := r) P (by omega), hb, hf2]
    simp [hi, hie]

/-! ## Offsets from the cut edge -/

/-- The offset of `x` from `r` on `C_{2k}`: `x = sh (off r x) r`. -/
def off (r x : Fin (2 * k)) : ℕ := (x.val + (2 * k - r.val)) % (2 * k)

theorem off_val (r x : Fin (2 * k)) :
    off r x = if r.val ≤ x.val then x.val - r.val else x.val + 2 * k - r.val := by
  unfold off
  have := r.isLt
  have := x.isLt
  split_ifs with h
  · rw [show x.val + (2 * k - r.val) = (x.val - r.val) + 2 * k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem off_lt (r x : Fin (2 * k)) : off r x < 2 * k := by
  rw [off_val]
  have := r.isLt
  have := x.isLt
  split_ifs <;> omega

theorem off_inj (r : Fin (2 * k)) {x y : Fin (2 * k)} : x = y ↔ off r x = off r y := by
  rw [off_val, off_val, Fin.ext_iff]
  have := r.isLt
  have := x.isLt
  have := y.isLt
  split_ifs <;> omega

theorem off_nxt_self (r : Fin (2 * k)) : off r (nxt r) = 1 := by
  rw [off_val, nxt_val]
  have := r.isLt
  split_ifs <;> omega

theorem off_prv_self (r : Fin (2 * k)) : off r (prv r) = 2 * k - 1 := by
  rw [off_val, prv_val]
  have := r.isLt
  split_ifs <;> omega

theorem off_prv (r x : Fin (2 * k)) (h : off r x ≠ 0) : off r (prv x) = off r x - 1 := by
  rw [off_val, off_val, prv_val] at *
  have := r.isLt
  have := x.isLt
  split_ifs at * <;> omega

theorem off_sh (r x : Fin (2 * k)) {c : ℕ} (hc : c ≤ 2 * k) :
    off r (sh c x) = off r x + c ∨ off r (sh c x) + 2 * k = off r x + c := by
  rw [off_val, off_val, sh_val hc]
  have := r.isLt
  have := x.isLt
  split_ifs <;> omega

theorem proj_eq_off (r x y : Fin (2 * k)) :
    proj x = proj y ↔ off r x = off r y ∨ off r x = off r y + k ∨ off r y = off r x + k := by
  rw [proj_eq_iff, off_val, off_val]
  have := r.isLt
  have := x.isLt
  have := y.isLt
  split_ifs <;> omega

theorem adm_off {r v : Fin (2 * k)} (h : Adm r v) :
    off r v ≠ 0 ∧ off r v ≠ 1 ∧ off r v ≠ k ∧ off r v ≠ k + 1 := by
  have hv := adm_vals h
  have hn := nxt_val r
  rw [off_val]
  have := r.isLt
  have := v.isLt
  split_ifs at hn ⊢ <;> omega

theorem proj_sh_k (s : Fin (2 * k)) : proj (sh k s) = proj s := by
  rw [proj_eq_iff]
  have := (eq_sh_iff (m := k) (by omega) s (sh k s)).mp rfl
  omega

theorem lt_blk_of_dlt (P : Pattern k) {s t u : Fin (2 * k)} (h : dlt P s t u = true)
    (h2 : blk s t ≠ 2 ∨ blk s u ≠ 2) : blk s t < blk s u := by
  rcases ((dlt_true_iff P s t u).mp h).2.2 with h' | ⟨h1, h3, _⟩
  · exact h'
  · omega

/-- The leg condition in block form, when `f` is outside the middle block of `e`. -/
theorem meetsLeg_blk (hk : 3 ≤ k) (hodd : k % 2 = 1) (P : Pattern k) {r e z f : Fin (2 * k)}
    (h2 : blk e f ≠ 2) (h : MeetsLeg (dbl hk hodd P) r e z f) :
    ¬ Indep e r ∨ (z = tl e ∧ blk e f < blk e r) ∨ (z = hd e ∧ blk e r < blk e f) := by
  rcases h with h | ⟨h1, h3⟩ | ⟨h1, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h1, lt_blk_of_dlt P h3 (Or.inl h2)⟩)
  · exact Or.inr (Or.inr ⟨h1, lt_blk_of_dlt P h3 (Or.inr h2)⟩)

theorem adj_of_adm (hk : 3 ≤ k) {r v e : Fin (2 * k)} (h : Adm r v) (hev : e = prv v ∨ e = v)
    (hi : ¬ Indep e r) : (e = prv v ∧ e = nxt r) ∨ (e = v ∧ e = prv r) := by
  have hne := ne_of_adm h hev
  obtain ⟨h1, h2, _, _⟩ := h
  rcases adj_cases (by omega) hne hi with h3 | h3 <;> rcases hev with h4 | h4
  · exfalso
    apply h1
    unfold tl
    rw [← nxt_prv v, ← h4, h3, nxt_prv]
  · exact Or.inr ⟨h4, h3⟩
  · exact Or.inl ⟨h4, h3⟩
  · exact absurd (h4 ▸ h3 : v = nxt r) h2

/-- The leg condition at the two roles of an edge at `v` (entering or leaving `v`), with the
first disjunct kept as non-independence and the order disjunct kept in block form. -/
theorem leg_role (hk : 3 ≤ k) {r v e f : Fin (2 * k)} (hev : e = prv v ∨ e = v)
    (h : ¬ Indep e r ∨ (v = tl e ∧ blk e f < blk e r) ∨ (v = hd e ∧ blk e r < blk e f)) :
    (¬ Indep e r ∧ (e = prv v ∨ e = v)) ∨ (e = v ∧ blk e f < blk e r) ∨
      (e = prv v ∧ blk e r < blk e f) := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h, hev⟩
  · rcases hev with h3 | h3
    · exfalso
      rw [h3] at h1
      exact prv_ne_self (by omega) _ (h1 : v = prv v).symm
    · exact Or.inr (Or.inl ⟨h3, h2⟩)
  · rcases hev with h3 | h3
    · exact Or.inr (Or.inr ⟨h3, h2⟩)
    · exfalso
      rw [h3] at h1
      exact nxt_ne (by omega) _ (h1 : v = nxt v).symm

/-- The arithmetic core of `term_nd`: a non-faithful pair at a non-degenerate instance lies on no
pair of legs. Offsets from `r`: `a`, `b` of `z`, `w`; `x`, `y` of the two edges; block numbers
of the pair and of `r` along each edge. -/
theorem nd_contra (k a b x y ber bfr bef bfe : ℕ) (hk : 3 ≤ k) (ha : a < 2 * k) (hb : b < 2 * k)
    (hx : x < 2 * k) (hy : y < 2 * k)
    (hA : a ≠ 0 ∧ a ≠ 1 ∧ a ≠ k ∧ a ≠ k + 1) (hB : b ≠ 0 ∧ b ≠ 1 ∧ b ≠ k ∧ b ≠ k + 1)
    (hzw : ¬ (a = b ∨ a = b + k ∨ b = a + k))
    (b1 : ber ≠ 0) (b3 : ber ≤ 3) (b2 : bfr ≠ 0) (b4 : bfr ≤ 3) (c1 : ber ≠ bef)
    (c2 : bfr ≠ bfe)
    (key : (bef = 0 ∧ bfe = 0 ∧ (y = x + k ∨ y + 2 * k = x + k)) ∨
      (bef = 1 ∧ bfe = 3 ∧ (y = x + (k - 1) ∨ y + 2 * k = x + (k - 1))) ∨
      (bef = 3 ∧ bfe = 1 ∧ (y = x + (k + 1) ∨ y + 2 * k = x + (k + 1))))
    (r1 : ((x = a - 1 ∧ x = 1) ∨ (x = a ∧ x = 2 * k - 1)) ∨ (x = a ∧ bef < ber) ∨
      (x = a - 1 ∧ ber < bef))
    (r2 : ((y = b - 1 ∧ y = 1) ∨ (y = b ∧ y = 2 * k - 1)) ∨ (y = b ∧ bfe < bfr) ∨
      (y = b - 1 ∧ bfr < bfe)) : False := by
  rcases key with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ <;>
    rcases r1 with (⟨x1, x2⟩ | ⟨x1, x2⟩) | ⟨x1, x2⟩ | ⟨x1, x2⟩ <;>
    rcases r2 with (⟨y1, y2⟩ | ⟨y1, y2⟩) | ⟨y1, y2⟩ | ⟨y1, y2⟩ <;>
    omega

/-! ## The four terms -/

/-- **The terms of (1) at a non-degenerate instance are the terms of the projected instance.** A
pair that is not faithful (twins, or copies of neighbouring edges that cross near a split vertex)
contributes `0` on both sides: in `P` the projections are not independent, and in `dbl P` the
crossing lies on no pair of legs at `z` and `w`. -/
theorem term_nd (hk : 3 ≤ k) (hodd : k % 2 = 1) (P : Pattern k) {r z w e f : Fin (2 * k)}
    (hz : Adm r z) (hw : Adm r w) (hzw : proj z ≠ proj w) (hez : e = prv z ∨ e = z)
    (hfw : f = prv w ∨ f = w) (εe εf : ℤ) :
    term (dbl hk hodd P) r z w e f εe εf =
      term P (proj r) (proj z) (proj w) (proj e) (proj f) εe εf := by
  have her := proj_ne_of_adm hz hez
  have hfr := proj_ne_of_adm hw hfw
  by_cases hef : Faith e f
  · unfold term
    by_cases hi : Indep e f
    · have hip := hef.2.mp hi
      have m1 := meetsLeg_nd hk hodd P hz hez hef hi hfr
      have m2 := meetsLeg_nd hk hodd P hw hfw hef.symm ((indep_comm e f).mp hi) her
      have hs : (dbl hk hodd P).sgn e f = P.sgn (proj e) (proj f) :=
        dsgn_mid P (blk_of_faith hk hef hi)
      by_cases hm : MeetsLeg (dbl hk hodd P) r e z f ∧ MeetsLeg (dbl hk hodd P) r f w e
      · rw [if_pos ⟨hi, hm⟩, if_pos ⟨hip, m1.mp hm.1, m2.mp hm.2⟩, hs]
      · rw [if_neg (fun h => hm ⟨h.2.1, h.2.2⟩),
          if_neg (fun h => hm ⟨m1.mpr h.2.1, m2.mpr h.2.2⟩)]
    · have hip : ¬ Indep (proj e) (proj f) := fun h => hi (hef.2.mpr h)
      simp [hi, hip]
  have hc := not_faith hk hef
  have hip : ¬ Indep (proj e) (proj f) := by
    rw [indep_proj_iff hk]
    rintro ⟨_, h0, h1, h2⟩
    rcases hc with h | h | h
    · exact h0 h
    · exact h1 h
    · exact h2 h
  suffices hq : ¬ (Indep e f ∧ MeetsLeg (dbl hk hodd P) r e z f ∧
      MeetsLeg (dbl hk hodd P) r f w e) by
    unfold term
    simp [hq, hip]
  rintro ⟨_, m1, m2⟩
  have er : r ≠ sh k e := fun h => her (by rw [h, proj_sh_k])
  have fr : r ≠ sh k f := fun h => hfr (by rw [h, proj_sh_k])
  have ne1 : r ≠ e := (ne_of_adm hz hez).symm
  have ne2 : r ≠ f := (ne_of_adm hw hfw).symm
  have b1 := blk_ne_zero er
  have b2 := blk_ne_zero fr
  have b3 := blk_le e r
  have b4 := blk_le f r
  -- the blocks of the pair, and the leg conditions in block form
  have key : (blk e f = 0 ∧ blk f e = 0 ∧ f = sh k e) ∨
      (blk e f = 1 ∧ blk f e = 3 ∧ f = sh (k - 1) e) ∨
      (blk e f = 3 ∧ blk f e = 1 ∧ f = sh (k + 1) e) := by
    rcases hc with h | h | h
    · refine Or.inl ⟨by rw [h]; exact blk_eq_zero e, ?_, h⟩
      rw [twin_symm e f h]
      exact blk_eq_zero f
    · refine Or.inr (Or.inl ⟨by rw [h]; exact blk_eq_one hk e, ?_, h⟩)
      rw [(pre_iff_post e f).mp h]
      exact blk_eq_three hk f
    · refine Or.inr (Or.inr ⟨by rw [h]; exact blk_eq_three hk e, ?_, h⟩)
      rw [(pre_iff_post f e).mpr h]
      exact blk_eq_one hk f
  have c1 : blk e r ≠ blk e f := fun h => ne2 (eq_of_blk e r f h (by
    rcases key with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega))
  have c2 : blk f r ≠ blk f e := fun h => ne1 (eq_of_blk f r e h (by
    rcases key with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> omega))
  have l1 := meetsLeg_blk hk hodd P (by rcases key with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega) m1
  have l2 := meetsLeg_blk hk hodd P
    (by rcases key with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> omega) m2
  -- the legs in block form at the two roles, then everything in offsets from `r`
  have hA := adm_off hz
  have hB := adm_off hw
  rw [Ne, proj_eq_off r] at hzw
  have pz := off_prv r z hA.1
  have pw := off_prv r w hB.1
  have o1 := off_nxt_self r
  have o2 := off_prv_self r
  have := off_lt r e
  have := off_lt r f
  have := off_lt r z
  have := off_lt r w
  have r1 := (leg_role hk hez l1).imp_left (fun h => adj_of_adm hk hz hez h.1)
  have r2 := (leg_role hk hfw l2).imp_left (fun h => adj_of_adm hk hw hfw h.1)
  have r1' : ((off r e = off r z - 1 ∧ off r e = 1) ∨ (off r e = off r z ∧ off r e = 2 * k - 1)) ∨
      (off r e = off r z ∧ blk e f < blk e r) ∨ (off r e = off r z - 1 ∧ blk e r < blk e f) := by
    rcases r1 with (⟨x1, x2⟩ | ⟨x1, x2⟩) | ⟨x1, x2⟩ | ⟨x1, x2⟩
    · exact Or.inl (Or.inl ⟨by rw [x1, pz], by rw [x2, o1]⟩)
    · exact Or.inl (Or.inr ⟨by rw [x1], by rw [x2, o2]⟩)
    · exact Or.inr (Or.inl ⟨by rw [x1], x2⟩)
    · exact Or.inr (Or.inr ⟨by rw [x1, pz], x2⟩)
  have r2' : ((off r f = off r w - 1 ∧ off r f = 1) ∨ (off r f = off r w ∧ off r f = 2 * k - 1)) ∨
      (off r f = off r w ∧ blk f e < blk f r) ∨ (off r f = off r w - 1 ∧ blk f r < blk f e) := by
    rcases r2 with (⟨x1, x2⟩ | ⟨x1, x2⟩) | ⟨x1, x2⟩ | ⟨x1, x2⟩
    · exact Or.inl (Or.inl ⟨by rw [x1, pw], by rw [x2, o1]⟩)
    · exact Or.inl (Or.inr ⟨by rw [x1], by rw [x2, o2]⟩)
    · exact Or.inr (Or.inl ⟨by rw [x1], x2⟩)
    · exact Or.inr (Or.inr ⟨by rw [x1, pw], x2⟩)
  have key' : (blk e f = 0 ∧ blk f e = 0 ∧
        (off r f = off r e + k ∨ off r f + 2 * k = off r e + k)) ∨
      (blk e f = 1 ∧ blk f e = 3 ∧
        (off r f = off r e + (k - 1) ∨ off r f + 2 * k = off r e + (k - 1))) ∨
      (blk e f = 3 ∧ blk f e = 1 ∧
        (off r f = off r e + (k + 1) ∨ off r f + 2 * k = off r e + (k + 1))) := by
    rcases key with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
    · exact Or.inl ⟨k1, k2, by rw [k3]; exact off_sh r e (by omega)⟩
    · exact Or.inr (Or.inl ⟨k1, k2, by rw [k3]; exact off_sh r e (by omega)⟩)
    · exact Or.inr (Or.inr ⟨k1, k2, by rw [k3]; exact off_sh r e (by omega)⟩)
  exact nd_contra k _ _ _ _ _ _ _ _ hk (off_lt r z) (off_lt r w) (off_lt r e) (off_lt r f) hA hB
    hzw b1 b3 b2 b4 c1 c2 key' r1' r2'

/-! ## The order of leg ends along `r` -/

theorem indep_sh_kp (hk : 3 ≤ k) (r : Fin (2 * k)) : Indep r (sh (k + 1) r) :=
  indep_sh r (by omega) (by omega)

theorem indep_sh_km (hk : 3 ≤ k) (r : Fin (2 * k)) : Indep r (sh (k - 1) r) :=
  indep_sh r (by omega) (by omega)

/-- Along `r`, the copy `sh (k + 1) r` comes last. -/
theorem dlt_to_last (hk : 3 ≤ k) (P : Pattern k) {r l : Fin (2 * k)} (hl : Indep r l)
    (hne : l ≠ sh (k + 1) r) : dlt P r l (sh (k + 1) r) = true := by
  have h3 := blk_eq_three hk r
  have h4 := blk_ne_three hne
  have h5 := blk_le r l
  rw [dlt_eq_blk P (Or.inr (by omega)), h3]
  simp [hl, indep_sh_kp hk r]
  omega

theorem dlt_from_last (hk : 3 ≤ k) (P : Pattern k) (r l : Fin (2 * k)) :
    dlt P r (sh (k + 1) r) l = false := by
  have h3 := blk_eq_three hk r
  have h5 := blk_le r l
  rw [dlt_eq_blk P (Or.inl (by omega)), h3]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  omega

/-- Along `r`, the copy `sh (k - 1) r` comes right after the twin `sh k r`. -/
theorem dlt_from_x (hk : 3 ≤ k) (P : Pattern k) {r l : Fin (2 * k)} (hl : Indep r l)
    (h1 : l ≠ sh (k - 1) r) (h0 : l ≠ sh k r) : dlt P r (sh (k - 1) r) l = true := by
  have e1 := blk_eq_one hk r
  have n0 := blk_ne_zero h0
  have n1 := blk_ne_one h1
  rw [dlt_eq_blk P (Or.inl (by omega)), e1]
  simp [hl, indep_sh_km hk r]
  omega

theorem dlt_to_x (hk : 3 ≤ k) (P : Pattern k) {r l : Fin (2 * k)} (h0 : l ≠ sh k r) :
    dlt P r l (sh (k - 1) r) = false := by
  have e1 := blk_eq_one hk r
  have n0 := blk_ne_zero h0
  rw [dlt_eq_blk P (Or.inr (by omega)), e1]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  omega

/-- The lift of a leg end of `dbl P` cut along `r`: the side end of `sh (k + 1) r` (the copy of the
edge after `proj r`, crossing `r` last) goes to the corner `y`, the side end of `sh (k - 1) r` (the
copy of the edge before `proj r`, crossing `r` right after the twin) to the corner `x`. In `P`
these edges are the neighbours of `proj r`, whose legs end at the corners. -/
def liftE (r : Fin (2 * k)) : LegEnd (2 * k) → LegEnd (2 * k)
  | .left e => if e = sh (k + 1) r then .cornerY e else if e = sh (k - 1) r then .cornerX e
      else .left e
  | .right e => if e = sh (k + 1) r then .cornerY e else if e = sh (k - 1) r then .cornerX e
      else .right e
  | .cornerY e => .cornerY e
  | .cornerX e => .cornerX e

/-- A leg end that may occur: side ends carry an edge independent of `r`, no end carries the
twin of `r`. -/
def SideOK (r : Fin (2 * k)) (E : LegEnd (2 * k)) : Prop :=
  lab E ≠ sh k r ∧ ∀ e, (E = .left e ∨ E = .right e) → Indep r e

/-- Two ends that may occur together: a corner end and the side end that the lift sends to the same
corner do not occur together, and an edge that the lift moves carries one end only. -/
def Compat (r : Fin (2 * k)) (E₁ E₂ : LegEnd (2 * k)) : Prop :=
  (∀ e, E₁ = .cornerY e → lab E₂ ≠ sh (k + 1) r) ∧ (∀ e, E₁ = .cornerX e → lab E₂ ≠ sh (k - 1) r) ∧
  (∀ e, E₂ = .cornerY e → lab E₁ ≠ sh (k + 1) r) ∧ (∀ e, E₂ = .cornerX e → lab E₁ ≠ sh (k - 1) r) ∧
  (lab E₁ = lab E₂ → E₁ = E₂ ∨ (lab E₁ ≠ sh (k + 1) r ∧ lab E₁ ≠ sh (k - 1) r))

/-- **The lift does not change the order of two ends**, unless one of them is the side end of
`sh (k - 1) r` on the left (which the lift moves from the first place to the last). -/
theorem prec_lift (hk : 3 ≤ k) (hodd : k % 2 = 1) (P : Pattern k) {r : Fin (2 * k)}
    {E₁ E₂ : LegEnd (2 * k)} (s₁ : SideOK r E₁) (s₂ : SideOK r E₂)
    (n₁ : E₁ ≠ .left (sh (k - 1) r)) (n₂ : E₂ ≠ .left (sh (k - 1) r)) (c : Compat r E₁ E₂) :
    prec (dbl hk hodd P) r E₁ E₂ = prec (dbl hk hodd P) r (liftE r E₁) (liftE r E₂) := by
  obtain ⟨t₁, i₁⟩ := s₁
  obtain ⟨t₂, i₂⟩ := s₂
  obtain ⟨c1, c2, c3, c4, c5⟩ := c
  have F1 : ∀ l, Indep r l → l ≠ sh (k + 1) r → (dbl hk hodd P).lt r l (sh (k + 1) r) = true :=
    fun _ hl hne => dlt_to_last hk P hl hne
  have F2 : ∀ l, (dbl hk hodd P).lt r (sh (k + 1) r) l = false := fun l => dlt_from_last hk P r l
  have F3 : ∀ l, Indep r l → l ≠ sh (k - 1) r → l ≠ sh k r →
      (dbl hk hodd P).lt r (sh (k - 1) r) l = true := fun _ hl h1 h0 => dlt_from_x hk P hl h1 h0
  have F4 : ∀ l, l ≠ sh k r → (dbl hk hodd P).lt r l (sh (k - 1) r) = false :=
    fun _ h0 => dlt_to_x hk P h0
  cases E₁ <;> cases E₂ <;> simp only [lab] at t₁ t₂ c5 <;>
    simp only [liftE] <;> split_ifs <;> subst_vars <;> simp only [prec, block] <;>
    first
    | rfl
    | simp_all [lab]

theorem off_self (r : Fin (2 * k)) : off r r = 0 := by
  rw [off_val, if_pos le_rfl, Nat.sub_self]

theorem proj_sh_kp (s : Fin (2 * k)) : proj (sh (k + 1) s) = nxt (proj s) := by
  apply Fin.ext
  have := s.isLt
  rw [proj_val, nxt_val, proj_val, sh_val (by omega)]
  split_ifs <;> omega

theorem proj_sh_km (hk : 3 ≤ k) (s : Fin (2 * k)) : proj (sh (k - 1) s) = prv (proj s) := by
  apply Fin.ext
  have := s.isLt
  rw [proj_val, prv_val, proj_val, sh_val (by omega)]
  split_ifs <;> omega

theorem liftE_id {r : Fin (2 * k)} {E : LegEnd (2 * k)} (h1 : lab E ≠ sh (k + 1) r)
    (h2 : lab E ≠ sh (k - 1) r) : liftE r E = E := by
  cases E <;> simp_all [liftE, lab]

theorem lab_liftE (r : Fin (2 * k)) (E : LegEnd (2 * k)) : lab (liftE r E) = lab E := by
  cases E <;> simp only [liftE] <;> split_ifs <;> rfl

/-- An edge at an admissible vertex that is not faithful with `r`: the copy `sh (k + 1) r`
entering its vertex, or the copy `sh (k - 1) r` leaving it. -/
theorem type_of_not_faith (hk : 3 ≤ k) {r v l : Fin (2 * k)} (hv : Adm r v)
    (hl : l = prv v ∨ l = v) (h : ¬ Faith l r) :
    (l = prv v ∧ l = sh (k + 1) r) ∨ (l = v ∧ l = sh (k - 1) r) := by
  have hA := adm_off hv
  have pv := off_prv r v hA.1
  have o0 := off_self r
  have ol := off_lt r l
  have q1 := off_sh r r (c := k + 1) (by omega)
  have q2 := off_sh r r (c := k - 1) (by omega)
  have hc : off r l = k ∨ off r l = k - 1 ∨ off r l = k + 1 := by
    have s0 := off_sh r l (c := k) (by omega)
    have s1 := off_sh r l (c := k - 1) (by omega)
    have s2 := off_sh r l (c := k + 1) (by omega)
    rcases not_faith hk h with e | e | e <;> have := congrArg (off r) e <;> omega
  rw [off_inj r (x := l) (y := sh (k + 1) r), off_inj r (x := l) (y := sh (k - 1) r)]
  rcases hl with e | e
  · rw [e] at hc ⊢
    left
    exact ⟨rfl, by omega⟩
  · rw [e] at hc ⊢
    right
    exact ⟨rfl, by omega⟩

/-- **Leg ends of `dbl P` at an admissible vertex, lifted, are the leg ends of `P`.** -/
theorem legEnd_lift (hk : 3 ≤ k) (hodd : k % 2 = 1) (P : Pattern k) {r v l : Fin (2 * k)}
    (hv : Adm r v) (hl : l = prv v ∨ l = v) :
    mapE (liftE r (legEnd (dbl hk hodd P) r l v)) = legEnd P (proj r) (proj l) (proj v) := by
  have hne := ne_of_adm hv hl
  by_cases hf : Faith l r
  · have n1 : l ≠ sh (k + 1) r := fun e => by
      have := (indep_proj_iff hk l r).not.mpr (fun h => h.2.2.1 ((pre_iff_post l r).mpr e))
      exact this (hf.2.mp (by rw [e]; exact (indep_comm _ _).mp (indep_sh_kp hk r)))
    have n2 : l ≠ sh (k - 1) r := fun e => by
      have := (indep_proj_iff hk l r).not.mpr (fun h => h.2.2.2 ((pre_iff_post r l).mp e))
      exact this (hf.2.mp (by rw [e]; exact (indep_comm _ _).mp (indep_sh_km hk r)))
    rw [liftE_id (by rw [lab_legEnd]; exact n1) (by rw [lab_legEnd]; exact n2)]
    exact legEnd_dbl hk hodd P hl hf hne
  rcases type_of_not_faith hk hv hl hf with ⟨_, e⟩ | ⟨_, e⟩
  · have hi : Indep l r := by rw [e]; exact (indep_comm _ _).mp (indep_sh_kp hk r)
    have hp : proj l = nxt (proj r) := by rw [e, proj_sh_kp]
    have hip : ¬ Indep (proj l) (proj r) := by
      rw [hp]
      intro h
      exact h.2.2.1 rfl
    have hq : liftE r (legEnd (dbl hk hodd P) r l v) = .cornerY l := by
      unfold legEnd
      rw [if_pos hi]
      split_ifs <;> simp [liftE, e]
    rw [hq]
    unfold legEnd
    rw [if_neg hip, if_pos (by rw [hp]; exact Or.inl rfl)]
    rfl
  · have hi : Indep l r := by rw [e]; exact (indep_comm _ _).mp (indep_sh_km hk r)
    have hp : proj l = prv (proj r) := by rw [e, proj_sh_km hk]
    have hip : ¬ Indep (proj l) (proj r) := by
      rw [hp]
      intro h
      exact h.2.2.2.1 (nxt_prv _)
    have n1 : l ≠ sh (k + 1) r := by
      rw [e, Ne, off_inj r]
      have q1 := off_sh r r (c := k + 1) (by omega)
      have q2 := off_sh r r (c := k - 1) (by omega)
      have := off_self r
      omega
    have hq : liftE r (legEnd (dbl hk hodd P) r l v) = .cornerX l := by
      unfold legEnd
      rw [if_pos hi]
      split_ifs <;> simp [liftE, e] <;> simp_all
    rw [hq]
    unfold legEnd
    rw [if_neg hip, if_neg (by rw [hp]; exact not_inc_prv_hd hk _)]
    rfl

/-- After the lift, the order of two ends of `dbl P` is the order of their projections in `P`. -/
theorem prec_map (hk : 3 ≤ k) (hodd : k % 2 = 1) (P : Pattern k) {r : Fin (2 * k)}
    {L₁ L₂ : LegEnd (2 * k)} (f₁ : ∀ e, (L₁ = .left e ∨ L₁ = .right e) → Faith r e)
    (f₂ : ∀ e, (L₂ = .left e ∨ L₂ = .right e) → Faith r e)
    (tw : block L₁ = block L₂ → lab L₁ = lab L₂ ∨ proj (lab L₁) ≠ proj (lab L₂)) :
    prec (dbl hk hodd P) r L₁ L₂ = prec P (proj r) (mapE L₁) (mapE L₂) := by
  cases L₁ <;> cases L₂ <;> first
    | rfl
    | exact lt_dbl hk hodd P (f₁ _ (Or.inl rfl)) (f₂ _ (Or.inl rfl)) (tw rfl)
    | exact lt_dbl hk hodd P (f₂ _ (Or.inr rfl)) (f₁ _ (Or.inr rfl))
        ((tw rfl).imp Eq.symm Ne.symm)

theorem legEnd_side {n : ℕ} (P : Pattern n) {r l v e : Fin n}
    (h : legEnd P r l v = .left e ∨ legEnd P r l v = .right e) : e = l ∧ Indep l r := by
  unfold legEnd at h
  split_ifs at h <;> simp_all

theorem legEnd_cornerY {n : ℕ} (P : Pattern n) {r l v e : Fin n}
    (h : legEnd P r l v = .cornerY e) : e = l ∧ ¬ Indep l r ∧ Incident l (hd r) := by
  unfold legEnd at h
  split_ifs at h
  simp_all

theorem legEnd_cornerX {n : ℕ} (P : Pattern n) {r l v e : Fin n}
    (h : legEnd P r l v = .cornerX e) : e = l ∧ ¬ Indep l r ∧ ¬ Incident l (hd r) := by
  unfold legEnd at h
  split_ifs at h
  simp_all

/-! ## Rotation of the cyclic order -/

theorem between_congr {n m : ℕ} (P : Pattern n) (P' : Pattern m) {r : Fin n} {r' : Fin m}
    {X A B : LegEnd n} {X' A' B' : LegEnd m} (h1 : prec P r A B = prec P' r' A' B')
    (h2 : prec P r A X = prec P' r' A' X') (h3 : prec P r X B = prec P' r' X' B') :
    between P r X A B = between P' r' X' A' B' := by
  unfold between
  rw [h1, h2, h3]

/-- Moving the first end `A` to the last place keeps the cyclic order. -/
theorem between_rotA {n m : ℕ} (P : Pattern n) (P' : Pattern m) {r : Fin n} {r' : Fin m}
    {X A B : LegEnd n} {X' A' B' : LegEnd m} (h1 : prec P r A B = true)
    (h2 : prec P r A X = true) (h1' : prec P' r' A' B' = false) (h2' : prec P' r' A' X' = false)
    (h3 : prec P r X B = prec P' r' X' B') :
    between P r X A B = between P' r' X' A' B' := by
  unfold between
  rw [h1, h2, h1', h2', h3]
  simp

theorem between_rotB {n m : ℕ} (P : Pattern n) (P' : Pattern m) {r : Fin n} {r' : Fin m}
    {X A B : LegEnd n} {X' A' B' : LegEnd m} (h1 : prec P r A B = false)
    (h3 : prec P r X B = false) (h1' : prec P' r' A' B' = true) (h3' : prec P' r' X' B' = true)
    (h2 : prec P r A X = prec P' r' A' X') :
    between P r X A B = between P' r' X' A' B' := by
  unfold between
  rw [h1, h3, h1', h3', h2]
  simp

theorem between_rotX {n m : ℕ} (P : Pattern n) (P' : Pattern m) {r : Fin n} {r' : Fin m}
    {X A B : LegEnd n} {X' A' B' : LegEnd m} (h2 : prec P r A X = false)
    (h3 : prec P r X B = true) (h2' : prec P' r' A' X' = true) (h3' : prec P' r' X' B' = false)
    (h1 : prec P r A B = prec P' r' A' B') :
    between P r X A B = between P' r' X' A' B' := by
  unfold between
  rw [h2, h3, h2', h3', h1]
  cases prec P' r' A' B' <;> rfl

/-- The side end of `sh (k - 1) r` on the left is first in `dbl P` and, lifted, last in `P`. -/
theorem pair_rot (hk : 3 ≤ k) (hodd : k % 2 = 1) (P : Pattern k) {r : Fin (2 * k)}
    {E : LegEnd (2 * k)} (s : SideOK r E) (hne : E ≠ .left (sh (k - 1) r))
    (c : Compat r (.left (sh (k - 1) r)) E) :
    prec (dbl hk hodd P) r (.left (sh (k - 1) r)) E = true ∧
      prec (dbl hk hodd P) r E (.left (sh (k - 1) r)) = false ∧
      prec P (proj r) (mapE (liftE r (.left (sh (k - 1) r)))) (mapE (liftE r E)) = false ∧
      prec P (proj r) (mapE (liftE r E)) (mapE (liftE r (.left (sh (k - 1) r)))) = true := by
  obtain ⟨t, i⟩ := s
  obtain ⟨_, c2, _, c4, c5⟩ := c
  have nyx : sh (k - 1) r ≠ sh (k + 1) r := by
    rw [Ne, off_inj r]
    have q1 := off_sh r r (c := k + 1) (by omega)
    have q2 := off_sh r r (c := k - 1) (by omega)
    have := off_self r
    omega
  have hl : liftE r (.left (sh (k - 1) r)) = .cornerX (sh (k - 1) r) := by
    simp [liftE, nyx]
  rw [hl]
  cases E with
  | left e =>
    have he : e ≠ sh (k - 1) r := fun h => hne (by rw [h])
    refine ⟨dlt_from_x hk P (i e (Or.inl rfl)) he t, dlt_to_x hk P t, ?_, ?_⟩ <;>
      simp only [liftE] <;> split_ifs <;> rfl
  | right e =>
    have he : e ≠ sh (k - 1) r := fun h => by
      rcases c5 h.symm with h' | ⟨_, h'⟩
      · exact absurd h' (by simp)
      · exact h' rfl
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only [liftE] <;> split_ifs <;> rfl
  | cornerY e => exact ⟨rfl, rfl, rfl, rfl⟩
  | cornerX e => exact absurd rfl (c4 e rfl)

/-! ## The ends of a non-degenerate instance -/

theorem liftE_side {r e : Fin (2 * k)} {E : LegEnd (2 * k)}
    (h : liftE r E = .left e ∨ liftE r E = .right e) :
    (E = .left e ∨ E = .right e) ∧ e ≠ sh (k + 1) r ∧ e ≠ sh (k - 1) r := by
  cases E <;> simp only [liftE] at h <;> (try split_ifs at h) <;> simp_all

theorem off_sh_self (r : Fin (2 * k)) {c : ℕ} (hc : c < 2 * k) : off r (sh c r) = c := by
  have := off_sh r r (c := c) (by omega)
  have := off_self r
  have := off_lt r (sh c r)
  omega

/-- The offset of the edge of an end at an admissible vertex. -/
theorem off_end {r v l : Fin (2 * k)} (hv : Adm r v) (hl : l = prv v ∨ l = v) :
    (l = prv v ∧ off r l = off r v - 1) ∨ (l = v ∧ off r l = off r v) := by
  rcases hl with e | e
  · exact Or.inl ⟨e, by rw [e]; exact off_prv r v (adm_off hv).1⟩
  · exact Or.inr ⟨e, by rw [e]⟩

theorem sideOK_inst (hk : 3 ≤ k) (hodd : k % 2 = 1) (P : Pattern k) {r v l : Fin (2 * k)}
    (hv : Adm r v) (hl : l = prv v ∨ l = v) : SideOK r (legEnd (dbl hk hodd P) r l v) := by
  refine ⟨?_, fun e he => ?_⟩
  · rw [lab_legEnd, Ne, off_inj r, off_sh_self r (by omega)]
    have := adm_off hv
    rcases off_end hv hl with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · obtain ⟨rfl, hi⟩ := legEnd_side _ he
    exact (indep_comm _ _).mp hi

theorem faith_inst (hk : 3 ≤ k) (hodd : k % 2 = 1) (P : Pattern k) {r v l : Fin (2 * k)}
    (hv : Adm r v) (hl : l = prv v ∨ l = v) (e : Fin (2 * k))
    (h : liftE r (legEnd (dbl hk hodd P) r l v) = .left e ∨
      liftE r (legEnd (dbl hk hodd P) r l v) = .right e) : Faith r e := by
  obtain ⟨h1, h2, h3⟩ := liftE_side h
  obtain ⟨rfl, _⟩ := legEnd_side _ h1
  have t := (sideOK_inst hk hodd P hv hl).1
  rw [lab_legEnd] at t
  exact faith_of hk t h3 h2

/-- At an admissible vertex, a corner end is `nxt r` entering `v` (corner `y`) or `prv r`
leaving `v` (corner `x`). -/
theorem corner_inst (hk : 3 ≤ k) {r v l : Fin (2 * k)} (hv : Adm r v)
    (hl : l = prv v ∨ l = v) (hi : ¬ Indep l r) :
    (l = prv v ∧ off r l = 1 ∧ Incident l (hd r)) ∨
      (l = v ∧ off r l = 2 * k - 1 ∧ ¬ Incident l (hd r)) := by
  rcases adj_of_adm hk hv hl hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨h1, by rw [h2]; exact off_nxt_self r, ?_⟩
    rw [h2]
    exact Or.inl rfl
  · refine Or.inr ⟨h1, by rw [h2]; exact off_prv_self r, ?_⟩
    rw [h2]
    exact not_inc_prv_hd (by omega) r

theorem indep_of_off {r l : Fin (2 * k)} (h0 : off r l ≠ 0) (h1 : off r l ≠ 1)
    (h2 : off r l ≠ 2 * k - 1) : Indep l r := by
  rw [off_val] at h0 h1 h2
  rw [indep_val]
  have := r.isLt
  have := l.isLt
  split_ifs at h0 h1 h2 <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem faith_of_off (hk : 3 ≤ k) {r l : Fin (2 * k)} (h0 : off r l ≠ k) (h1 : off r l ≠ k - 1)
    (h2 : off r l ≠ k + 1) : Faith l r := by
  have o := off_self r
  have ol := off_lt r l
  refine faith_of hk (fun e => ?_) (fun e => ?_) (fun e => ?_) <;>
    have := congrArg (off r) e
  · have := off_sh r l (c := k) (by omega)
    omega
  · have := off_sh r l (c := k - 1) (by omega)
    omega
  · have := off_sh r l (c := k + 1) (by omega)
    omega

/-- Two side ends whose edges have the same sign against `r`, one at a tail and one at a head, lie
on opposite sides of `r`. -/
theorem sides_differ {n : ℕ} (P : Pattern n) {r l₁ l₂ v₁ v₂ : Fin n} (h₁ : Indep l₁ r)
    (h₂ : Indep l₂ r) (hs : P.sgn l₁ r = P.sgn l₂ r) (hv : v₁ = tl l₁ ↔ ¬ v₂ = tl l₂) :
    block (legEnd P r l₁ v₁) ≠ block (legEnd P r l₂ v₂) := by
  unfold legEnd
  rw [if_pos h₁, if_pos h₂, hs]
  by_cases a : v₁ = tl l₁ <;> by_cases b : P.sgn l₂ r = 1 <;> simp_all [block]

theorem hvv_off {r v₁ v₂ : Fin (2 * k)} (h : v₁ = v₂ ∨ proj v₁ ≠ proj v₂) :
    off r v₁ = off r v₂ ∨
      ¬ (off r v₁ = off r v₂ ∨ off r v₁ = off r v₂ + k ∨ off r v₂ = off r v₁ + k) := by
  rcases h with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rwa [Ne, proj_eq_off r] at h)

theorem compat_inst (hk : 3 ≤ k) (hodd : k % 2 = 1) (P : Pattern k) {r v₁ v₂ l₁ l₂ : Fin (2 * k)}
    (hv₁ : Adm r v₁) (hv₂ : Adm r v₂) (hl₁ : l₁ = prv v₁ ∨ l₁ = v₁) (hl₂ : l₂ = prv v₂ ∨ l₂ = v₂)
    (hvv : v₁ = v₂ ∨ proj v₁ ≠ proj v₂) :
    Compat r (legEnd (dbl hk hodd P) r l₁ v₁) (legEnd (dbl hk hodd P) r l₂ v₂) := by
  have A1 := adm_off hv₁
  have A2 := adm_off hv₂
  have o1 := off_end hv₁ hl₁
  have o2 := off_end hv₂ hl₂
  have hy := off_sh_self r (c := k + 1) (by omega)
  have hx := off_sh_self r (c := k - 1) (by omega)
  have hw := hvv_off (r := r) hvv
  have cY : ∀ {l v e : Fin (2 * k)}, Adm r v → (l = prv v ∨ l = v) →
      legEnd (dbl hk hodd P) r l v = .cornerY e → off r l = 1 ∧ off r l = off r v - 1 := by
    intro l v e hv hl h
    obtain ⟨_, hi, hin⟩ := legEnd_cornerY _ h
    rcases corner_inst hk hv hl hi with ⟨h1, h2, _⟩ | ⟨_, _, h3⟩
    · exact ⟨h2, by rw [h1]; exact off_prv r v (adm_off hv).1⟩
    · exact absurd hin h3
  have cX : ∀ {l v e : Fin (2 * k)}, Adm r v → (l = prv v ∨ l = v) →
      legEnd (dbl hk hodd P) r l v = .cornerX e → off r l = 2 * k - 1 ∧ off r l = off r v := by
    intro l v e hv hl h
    obtain ⟨_, hi, hin⟩ := legEnd_cornerX _ h
    rcases corner_inst hk hv hl hi with ⟨_, _, h3⟩ | ⟨h1, h2, _⟩
    · exact absurd h3 hin
    · exact ⟨h2, by rw [h1]⟩
  refine ⟨fun e h => ?_, fun e h => ?_, fun e h => ?_, fun e h => ?_, fun h => ?_⟩
  · have c := cY hv₁ hl₁ h
    rw [lab_legEnd, Ne, off_inj r, hy]
    omega
  · have c := cX hv₁ hl₁ h
    rw [lab_legEnd, Ne, off_inj r, hx]
    omega
  · have c := cY hv₂ hl₂ h
    rw [lab_legEnd, Ne, off_inj r, hy]
    omega
  · have c := cX hv₂ hl₂ h
    rw [lab_legEnd, Ne, off_inj r, hx]
    omega
  · rw [lab_legEnd, lab_legEnd] at h
    subst h
    by_cases hxy : l₁ ≠ sh (k + 1) r ∧ l₁ ≠ sh (k - 1) r
    · exact Or.inr (by rw [lab_legEnd]; exact hxy)
    · left
      rw [Ne, Ne, off_inj r, off_inj r, hy, hx] at hxy
      have : v₁ = v₂ := by
        rw [off_inj r]
        omega
      rw [this]

theorem ne_inst (hk : 3 ≤ k) (hodd : k % 2 = 1) (P : Pattern k) {r v₁ v₂ l₁ l₂ : Fin (2 * k)}
    (hv₁ : Adm r v₁) (hv₂ : Adm r v₂) (hl₁ : l₁ = prv v₁ ∨ l₁ = v₁) (hl₂ : l₂ = prv v₂ ∨ l₂ = v₂)
    (hd : l₁ ≠ l₂ ∨ v₁ ≠ v₂) :
    legEnd (dbl hk hodd P) r l₁ v₁ ≠ legEnd (dbl hk hodd P) r l₂ v₂ := by
  intro h
  have hl := congrArg lab h
  rw [lab_legEnd, lab_legEnd] at hl
  subst hl
  have hv : v₁ ≠ v₂ := by
    rcases hd with hd | hd
    · exact absurd rfl hd
    · exact hd
  have A1 := adm_off hv₁
  have A2 := adm_off hv₂
  have o1 := off_end hv₁ hl₁
  have o2 := off_end hv₂ hl₂
  rw [Ne, off_inj r] at hv
  by_cases hi : Indep l₁ r
  · apply sides_differ (dbl hk hodd P) hi hi rfl _ (congrArg block h)
    have p1 := prv_ne_self (n := 2 * k) (by omega) v₁
    have p2 := prv_ne_self (n := 2 * k) (by omega) v₂
    unfold tl
    rcases hl₁ with e1 | e1 <;> rcases hl₂ with e2 | e2
    · exfalso
      rw [e1] at e2
      apply hv
      rw [← nxt_prv v₁, e2, nxt_prv]
    · rw [e1] at e2 ⊢
      constructor
      · intro h'
        exact absurd h'.symm p1
      · intro h'
        exact absurd e2.symm h'
    · rw [e1] at e2 ⊢
      constructor
      · intro _ h'
        rw [h'] at e2
        exact p1 e2.symm
      · intro _
        rfl
    · exfalso
      exact hv (by rw [← e1, e2])
  · rcases corner_inst hk hv₁ hl₁ hi with ⟨_, c1, _⟩ | ⟨_, c1, _⟩ <;>
      rcases corner_inst hk hv₂ hl₂ hi with ⟨_, c2, _⟩ | ⟨_, c2, _⟩ <;> omega

/-- The arithmetic of twin edges at two admissible vertices (offsets from `r`). -/
theorem twin_arith (k a₁ a₂ x₁ x₂ : ℕ) (hk : 3 ≤ k) (h₁ : a₁ < 2 * k) (h₂ : a₂ < 2 * k)
    (A1 : a₁ ≠ 0 ∧ a₁ ≠ 1 ∧ a₁ ≠ k ∧ a₁ ≠ k + 1) (A2 : a₂ ≠ 0 ∧ a₂ ≠ 1 ∧ a₂ ≠ k ∧ a₂ ≠ k + 1)
    (q₁ : x₁ = a₁ - 1 ∨ x₁ = a₁) (q₂ : x₂ = a₂ - 1 ∨ x₂ = a₂)
    (hw : a₁ = a₂ ∨ ¬ (a₁ = a₂ ∨ a₁ = a₂ + k ∨ a₂ = a₁ + k)) (hne : x₁ ≠ x₂)
    (hp : x₁ = x₂ ∨ x₁ = x₂ + k ∨ x₂ = x₁ + k) :
    (x₁ ≠ 0 ∧ x₁ ≠ 1 ∧ x₁ ≠ 2 * k - 1 ∧ x₁ ≠ k ∧ x₁ ≠ k - 1 ∧ x₁ ≠ k + 1) ∧
      (x₂ ≠ 0 ∧ x₂ ≠ 1 ∧ x₂ ≠ 2 * k - 1 ∧ x₂ ≠ k ∧ x₂ ≠ k - 1 ∧ x₂ ≠ k + 1) ∧
      ¬ (x₁ = a₁ - 1 ∧ x₂ = a₂ - 1) ∧ ¬ (x₁ = a₁ ∧ x₂ = a₂) := by
  omega

/-- Twin edges at two admissible vertices: both independent of `r` and faithful with it, neither
moved by the lift, one entering its vertex and the other leaving it. -/
theorem twin_facts (hk : 3 ≤ k) {r v₁ v₂ l₁ l₂ : Fin (2 * k)}
    (hv₁ : Adm r v₁) (hv₂ : Adm r v₂) (hl₁ : l₁ = prv v₁ ∨ l₁ = v₁) (hl₂ : l₂ = prv v₂ ∨ l₂ = v₂)
    (hvv : v₁ = v₂ ∨ proj v₁ ≠ proj v₂) (hne : l₁ ≠ l₂) (hpp : proj l₁ = proj l₂) :
    Indep l₁ r ∧ Indep l₂ r ∧ Faith l₁ r ∧ Faith l₂ r ∧ l₁ ≠ sh (k + 1) r ∧ l₁ ≠ sh (k - 1) r ∧
      l₂ ≠ sh (k + 1) r ∧ l₂ ≠ sh (k - 1) r ∧ (v₁ = tl l₁ ↔ ¬ v₂ = tl l₂) := by
  have o1 := off_end hv₁ hl₁
  have o2 := off_end hv₂ hl₂
  have q₁ : off r l₁ = off r v₁ - 1 ∨ off r l₁ = off r v₁ :=
    o1.imp (fun h => h.2) (fun h => h.2)
  have q₂ : off r l₂ = off r v₂ - 1 ∨ off r l₂ = off r v₂ :=
    o2.imp (fun h => h.2) (fun h => h.2)
  have hne' : off r l₁ ≠ off r l₂ := fun h => hne ((off_inj r).mpr h)
  obtain ⟨n₁, n₂, nn, ns⟩ := twin_arith k _ _ _ _ hk (off_lt r v₁) (off_lt r v₂) (adm_off hv₁)
    (adm_off hv₂) q₁ q₂ (hvv_off hvv) hne' ((proj_eq_off r l₁ l₂).mp hpp)
  have hy := off_sh_self r (c := k + 1) (by omega)
  have hx := off_sh_self r (c := k - 1) (by omega)
  refine ⟨indep_of_off n₁.1 n₁.2.1 n₁.2.2.1, indep_of_off n₂.1 n₂.2.1 n₂.2.2.1,
    faith_of_off hk n₁.2.2.2.1 n₁.2.2.2.2.1 n₁.2.2.2.2.2,
    faith_of_off hk n₂.2.2.2.1 n₂.2.2.2.2.1 n₂.2.2.2.2.2,
    fun h => n₁.2.2.2.2.2 (by rw [h, hy]), fun h => n₁.2.2.2.2.1 (by rw [h, hx]),
    fun h => n₂.2.2.2.2.2 (by rw [h, hy]), fun h => n₂.2.2.2.2.1 (by rw [h, hx]), ?_⟩
  have p1 := prv_ne_self (n := 2 * k) (by omega) v₁
  have p2 := prv_ne_self (n := 2 * k) (by omega) v₂
  unfold tl
  rcases o1 with ⟨e1, r1⟩ | ⟨e1, r1⟩ <;> rcases o2 with ⟨e2, r2⟩ | ⟨e2, r2⟩
  · exact absurd ⟨r1, r2⟩ nn
  · rw [e1, e2]
    exact ⟨fun h => absurd h.symm p1, fun h => absurd rfl h⟩
  · rw [e1, e2]
    exact ⟨fun _ h => p2 h.symm, fun _ => rfl⟩
  · exact absurd ⟨r1, r2⟩ ns

theorem tw_inst (hk : 3 ≤ k) (hodd : k % 2 = 1) (P : Pattern k) {r v₁ v₂ l₁ l₂ : Fin (2 * k)}
    (hv₁ : Adm r v₁) (hv₂ : Adm r v₂) (hl₁ : l₁ = prv v₁ ∨ l₁ = v₁) (hl₂ : l₂ = prv v₂ ∨ l₂ = v₂)
    (hvv : v₁ = v₂ ∨ proj v₁ ≠ proj v₂)
    (hb : block (liftE r (legEnd (dbl hk hodd P) r l₁ v₁)) =
      block (liftE r (legEnd (dbl hk hodd P) r l₂ v₂))) :
    lab (liftE r (legEnd (dbl hk hodd P) r l₁ v₁)) =
        lab (liftE r (legEnd (dbl hk hodd P) r l₂ v₂)) ∨
      proj (lab (liftE r (legEnd (dbl hk hodd P) r l₁ v₁))) ≠
        proj (lab (liftE r (legEnd (dbl hk hodd P) r l₂ v₂))) := by
  rw [lab_liftE, lab_liftE, lab_legEnd, lab_legEnd]
  by_cases hc : l₁ = l₂ ∨ proj l₁ ≠ proj l₂
  · exact hc
  exfalso
  rw [not_or, not_not] at hc
  obtain ⟨i₁, i₂, f₁, f₂, y₁, x₁, y₂, x₂, hro⟩ :=
    twin_facts hk hv₁ hv₂ hl₁ hl₂ hvv hc.1 hc.2
  rw [liftE_id (by rw [lab_legEnd]; exact y₁) (by rw [lab_legEnd]; exact x₁),
    liftE_id (by rw [lab_legEnd]; exact y₂) (by rw [lab_legEnd]; exact x₂)] at hb
  have hs : (dbl hk hodd P).sgn l₁ r = (dbl hk hodd P).sgn l₂ r := by
    change dsgn P l₁ r = dsgn P l₂ r
    rw [dsgn_mid P (blk_of_faith hk f₁ i₁), dsgn_mid P (blk_of_faith hk f₂ i₂), hc.2]
  exact sides_differ (dbl hk hodd P) i₁ i₂ hs hro hb

theorem pair_agree_inst (hk : 3 ≤ k) (hodd : k % 2 = 1) (P : Pattern k)
    {r v₁ v₂ l₁ l₂ : Fin (2 * k)} (hv₁ : Adm r v₁) (hv₂ : Adm r v₂) (hl₁ : l₁ = prv v₁ ∨ l₁ = v₁)
    (hl₂ : l₂ = prv v₂ ∨ l₂ = v₂) (hvv : v₁ = v₂ ∨ proj v₁ ≠ proj v₂)
    (n₁ : legEnd (dbl hk hodd P) r l₁ v₁ ≠ .left (sh (k - 1) r))
    (n₂ : legEnd (dbl hk hodd P) r l₂ v₂ ≠ .left (sh (k - 1) r)) :
    prec (dbl hk hodd P) r (legEnd (dbl hk hodd P) r l₁ v₁) (legEnd (dbl hk hodd P) r l₂ v₂) =
      prec P (proj r) (legEnd P (proj r) (proj l₁) (proj v₁))
        (legEnd P (proj r) (proj l₂) (proj v₂)) := by
  rw [← legEnd_lift hk hodd P hv₁ hl₁, ← legEnd_lift hk hodd P hv₂ hl₂]
  exact (prec_lift hk hodd P (sideOK_inst hk hodd P hv₁ hl₁) (sideOK_inst hk hodd P hv₂ hl₂) n₁ n₂
    (compat_inst hk hodd P hv₁ hv₂ hl₁ hl₂ hvv)).trans
    (prec_map hk hodd P (faith_inst hk hodd P hv₁ hl₁) (faith_inst hk hodd P hv₂ hl₂)
      (tw_inst hk hodd P hv₁ hv₂ hl₁ hl₂ hvv))

theorem pair_rot_inst (hk : 3 ≤ k) (hodd : k % 2 = 1) (P : Pattern k)
    {r v₁ v₂ l₁ l₂ : Fin (2 * k)} (hv₁ : Adm r v₁) (hv₂ : Adm r v₂) (hl₁ : l₁ = prv v₁ ∨ l₁ = v₁)
    (hl₂ : l₂ = prv v₂ ∨ l₂ = v₂) (hvv : v₁ = v₂ ∨ proj v₁ ≠ proj v₂)
    (hd : l₁ ≠ l₂ ∨ v₁ ≠ v₂)
    (m : legEnd (dbl hk hodd P) r l₁ v₁ = .left (sh (k - 1) r)) :
    prec (dbl hk hodd P) r (legEnd (dbl hk hodd P) r l₁ v₁)
        (legEnd (dbl hk hodd P) r l₂ v₂) = true ∧
      prec (dbl hk hodd P) r (legEnd (dbl hk hodd P) r l₂ v₂)
        (legEnd (dbl hk hodd P) r l₁ v₁) = false ∧
      prec P (proj r) (legEnd P (proj r) (proj l₁) (proj v₁))
        (legEnd P (proj r) (proj l₂) (proj v₂)) = false ∧
      prec P (proj r) (legEnd P (proj r) (proj l₂) (proj v₂))
        (legEnd P (proj r) (proj l₁) (proj v₁)) = true := by
  rw [← legEnd_lift hk hodd P hv₁ hl₁, ← legEnd_lift hk hodd P hv₂ hl₂]
  have c := compat_inst hk hodd P hv₁ hv₂ hl₁ hl₂ hvv
  have hne := ne_inst hk hodd P hv₁ hv₂ hl₁ hl₂ hd
  rw [m] at c hne ⊢
  exact pair_rot hk hodd P (sideOK_inst hk hodd P hv₂ hl₂) (Ne.symm hne) c

theorem hvv_comm {v₁ v₂ : Fin (2 * k)} (h : v₁ = v₂ ∨ proj v₁ ≠ proj v₂) :
    v₂ = v₁ ∨ proj v₂ ≠ proj v₁ :=
  h.imp Eq.symm Ne.symm

theorem hd_comm {l₁ l₂ v₁ v₂ : Fin (2 * k)} (h : l₁ ≠ l₂ ∨ v₁ ≠ v₂) : l₂ ≠ l₁ ∨ v₂ ≠ v₁ :=
  h.imp Ne.symm Ne.symm

/-- **The cyclic order of three ends of a non-degenerate instance is the cyclic order of their
projections in `P`.** -/
theorem between_inst (hk : 3 ≤ k) (hodd : k % 2 = 1) (P : Pattern k)
    {r vx va vb lx la lb : Fin (2 * k)} (hx : Adm r vx) (ha : Adm r va) (hb : Adm r vb)
    (rx : lx = prv vx ∨ lx = vx) (ra : la = prv va ∨ la = va) (rb : lb = prv vb ∨ lb = vb)
    (pxa : vx = va ∨ proj vx ≠ proj va) (pxb : vx = vb ∨ proj vx ≠ proj vb)
    (pab : va = vb ∨ proj va ≠ proj vb) (dxa : lx ≠ la ∨ vx ≠ va) (dxb : lx ≠ lb ∨ vx ≠ vb)
    (dab : la ≠ lb ∨ va ≠ vb) :
    between (dbl hk hodd P) r (legEnd (dbl hk hodd P) r lx vx) (legEnd (dbl hk hodd P) r la va)
        (legEnd (dbl hk hodd P) r lb vb) =
      between P (proj r) (legEnd P (proj r) (proj lx) (proj vx))
        (legEnd P (proj r) (proj la) (proj va)) (legEnd P (proj r) (proj lb) (proj vb)) := by
  by_cases mA : legEnd (dbl hk hodd P) r la va = .left (sh (k - 1) r)
  · have nX : legEnd (dbl hk hodd P) r lx vx ≠ .left (sh (k - 1) r) := fun h =>
      ne_inst hk hodd P hx ha rx ra dxa (h.trans mA.symm)
    have nB : legEnd (dbl hk hodd P) r lb vb ≠ .left (sh (k - 1) r) := fun h =>
      ne_inst hk hodd P hb ha rb ra (hd_comm dab) (h.trans mA.symm)
    obtain ⟨a1, _, a3, _⟩ := pair_rot_inst hk hodd P ha hb ra rb pab dab mA
    obtain ⟨b1, _, b3, _⟩ := pair_rot_inst hk hodd P ha hx ra rx (hvv_comm pxa) (hd_comm dxa) mA
    exact between_rotA _ _ a1 b1 a3 b3 (pair_agree_inst hk hodd P hx hb rx rb pxb nX nB)
  by_cases mB : legEnd (dbl hk hodd P) r lb vb = .left (sh (k - 1) r)
  · have nX : legEnd (dbl hk hodd P) r lx vx ≠ .left (sh (k - 1) r) := fun h =>
      ne_inst hk hodd P hx hb rx rb dxb (h.trans mB.symm)
    obtain ⟨_, a2, _, a4⟩ :=
      pair_rot_inst hk hodd P hb ha rb ra (hvv_comm pab) (hd_comm dab) mB
    obtain ⟨_, b2, _, b4⟩ :=
      pair_rot_inst hk hodd P hb hx rb rx (hvv_comm pxb) (hd_comm dxb) mB
    exact between_rotB _ _ a2 b2 a4 b4
      (pair_agree_inst hk hodd P ha hx ra rx (hvv_comm pxa) mA nX)
  by_cases mX : legEnd (dbl hk hodd P) r lx vx = .left (sh (k - 1) r)
  · obtain ⟨_, a2, _, a4⟩ := pair_rot_inst hk hodd P hx ha rx ra pxa dxa mX
    obtain ⟨b1, _, b3, _⟩ := pair_rot_inst hk hodd P hx hb rx rb pxb dxb mX
    exact between_rotX _ _ a2 b1 a4 b3 (pair_agree_inst hk hodd P ha hb ra rb pab mA mB)
  exact between_congr _ _ (pair_agree_inst hk hodd P ha hb ra rb pab mA mB)
    (pair_agree_inst hk hodd P ha hx ra rx (hvv_comm pxa) mA mX)
    (pair_agree_inst hk hodd P hx hb rx rb pxb mX mB)

/-- **Transfer at a non-degenerate instance.** If `z`, `w` are admissible for `r` (off `r`, with
projections off `proj r`) and `proj z ≠ proj w`, then equation (1) for `dbl P` at `(r, z, w)` is
equation (1) for `P` at `(proj r, proj z, proj w)`, for every pattern `P` on `C_k`. This contains
`k2R_dbl_iff` and every residual instance whose projected instance is non-degenerate. -/
theorem k2R_dbl_nd (hk : 3 ≤ k) (hodd : k % 2 = 1) (P : Pattern k) {r z w : Fin (2 * k)}
    (hz : Adm r z) (hw : Adm r w) (hzw : proj z ≠ proj w) :
    K2R (dbl hk hodd P) r z w ↔ K2R P (proj r) (proj z) (proj w) := by
  have pz : prv z = prv z ∨ prv z = z := Or.inl rfl
  have zz : z = prv z ∨ z = z := Or.inr rfl
  have pw : prv w = prv w ∨ prv w = w := Or.inl rfl
  have ww : w = prv w ∨ w = w := Or.inr rfl
  have hzw' : z = w ∨ proj z ≠ proj w := Or.inr hzw
  have hwz : w = z ∨ proj w ≠ proj z := Or.inr (Ne.symm hzw)
  have hzz : z = z ∨ proj z ≠ proj z := Or.inl rfl
  have nzw : z ≠ w := fun h => hzw (by rw [h])
  have d1 {a b : Fin (2 * k)} : a ≠ b ∨ w ≠ z := Or.inr (Ne.symm nzw)
  have d2 : prv z ≠ z ∨ z ≠ z := Or.inl (prv_ne_self (by omega) z)
  unfold K2R
  rw [term_nd hk hodd P hz hw hzw pz pw, term_nd hk hodd P hz hw hzw pz ww,
    term_nd hk hodd P hz hw hzw zz pw, term_nd hk hodd P hz hw hzw zz ww,
    between_inst hk hodd P hw hz hz pw pz zz hwz hwz hzz d1 d1 d2,
    between_inst hk hodd P hw hz hz ww pz zz hwz hwz hzz d1 d1 d2,
    proj_prv, proj_prv, epsIn_prv, epsIn_prv, epsOut_self, epsOut_self, epsIn_prv,
    epsIn_prv, epsOut_self, epsOut_self]

/-- **(K) of `P` gives (1) for `dbl P` at every non-degenerate instance**, uniformly in odd
`k ≥ 3`. -/
theorem k2R_dbl_nd_of_condK (hk : 3 ≤ k) (hodd : k % 2 = 1) (P : Pattern k) (hP : CondK P)
    {r z w : Fin (2 * k)} (hz : Adm r z) (hw : Adm r w) (hzw : proj z ≠ proj w) :
    K2R (dbl hk hodd P) r z w :=
  (k2R_dbl_nd hk hodd P hz hw hzw).mpr
    (k2R_of_condK hk P hP _ _ _ hzw hz.2.2.1 hz.2.2.2 hw.2.2.1 hw.2.2.2)

end ConwayThrackle.Double
