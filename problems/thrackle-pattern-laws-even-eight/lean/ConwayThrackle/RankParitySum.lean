import ConwayThrackle.RankParityK2

set_option autoImplicit false

/-!
# The double sum of (K2) over `S × S'`

Cut along `r = aᵢ` (tail `x = vᵢ`, head `y = v_{i+1}`) for independent `aᵢ, aⱼ`, `i < j`. The
vertices off `r` split into `S = {v_{i+2}, …, vⱼ}` (`inS`) and `S' = {v_{j+1}, …, v_{i-1}}`
(`inT`). Summing `K2_mod2` over `z ∈ S`, `w ∈ S'` gives `0` (`total_eq_zero`); exchanging the
order of summation turns the sum into a sum over pairs of edges (`total_eq_edges`).
-/

namespace ConwayThrackle.RankParity

variable {n : ℕ}

/-! ## Indicators -/

/-- The indicator of a proposition in `ZMod 2`. -/
def ind (p : Prop) [Decidable p] : ZMod 2 := if p then 1 else 0

theorem ind_pos {p : Prop} [Decidable p] (h : p) : ind p = 1 := if_pos h

theorem ind_neg {p : Prop} [Decidable p] (h : ¬ p) : ind p = 0 := if_neg h

theorem ind_and (p q : Prop) [Decidable p] [Decidable q] : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]

theorem ind_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : ind p = ind q := by
  by_cases hp : p
  · rw [ind_pos hp, ind_pos (h.mp hp)]
  · rw [ind_neg hp, ind_neg (fun hq => hp (h.mpr hq))]

theorem sum_ind_eq (a : Fin n) (G : Fin n → ZMod 2) : ∑ e : Fin n, ind (e = a) * G e = G a := by
  simp [ind]

theorem sum_ind_eq' (a : Fin n) (G : Fin n → ZMod 2) : ∑ e : Fin n, ind (a = e) * G e = G a := by
  simp [ind]

/-- The edges at `z` are `prv z` and `z`. -/
theorem sum_at (hn : 2 ≤ n) (z : Fin n) (G : Fin n → ZMod 2) :
    ∑ e : Fin n, ind (Incident e z) * G e = G (prv z) + G z := by
  have hne := prv_ne_self hn z
  have : ∀ e : Fin n, ind (Incident e z) * G e = ind (e = prv z) * G e + ind (e = z) * G e := by
    intro e
    rw [ind_congr (incident_iff e z)]
    by_cases h1 : e = z
    · subst h1
      simp [ind, hne.symm]
    · by_cases h2 : e = prv z
      · subst h2
        simp [ind, hne]
      · simp [ind, h1, h2]
  rw [Finset.sum_congr rfl (fun e _ => this e), Finset.sum_add_distrib, sum_ind_eq, sum_ind_eq]

/-- The legs of `e` at vertices with property `p`. -/
theorem sum_legs (hn : 2 ≤ n) (p : Fin n → Prop) [DecidablePred p] (e : Fin n)
    (G : Fin n → ZMod 2) :
    ∑ z : Fin n, ind (p z ∧ Incident e z) * G z
      = ind (p (tl e)) * G (tl e) + ind (p (hd e)) * G (hd e) := by
  have hne := tl_ne_hd hn e
  have : ∀ z : Fin n, ind (p z ∧ Incident e z) * G z
      = ind (tl e = z) * (ind (p (tl e)) * G (tl e))
        + ind (hd e = z) * (ind (p (hd e)) * G (hd e)) := by
    intro z
    by_cases h1 : tl e = z
    · subst h1
      have h2 : hd e ≠ tl e := fun h => hne h.symm
      simp [ind, Incident, h2]
    · by_cases h2 : hd e = z
      · subst h2
        simp [ind, Incident, h1, Ne.symm h1]
      · have h3 : ¬ Incident e z := by
          rintro (h | h)
          · exact h1 h.symm
          · exact h2 h.symm
        simp [ind, h1, h2, h3]
  rw [Finset.sum_congr rfl (fun z _ => this z), Finset.sum_add_distrib, sum_ind_eq', sum_ind_eq']

/-! ## The sides of the cut -/

/-- `z ∈ S = {v_{i+2}, …, vⱼ}`. -/
def inS (i j z : Fin n) : Prop := i.val + 2 ≤ z.val ∧ z.val ≤ j.val

/-- `z ∈ S' = {v_{j+1}, …, v_{i-1}}`; for an edge `e = aₖ`, the edges `a_{j+1}, …, a_{i-1}`. -/
def inT (i j z : Fin n) : Prop := j.val < z.val ∨ z.val < i.val

/-- The edges `a_{i+1}, …, a_{j-1}`. -/
def eS (i j e : Fin n) : Prop := i.val < e.val ∧ e.val < j.val

instance (i j z : Fin n) : Decidable (inS i j z) := by unfold inS; infer_instance
instance (i j z : Fin n) : Decidable (inT i j z) := by unfold inT; infer_instance
instance (i j z : Fin n) : Decidable (eS i j z) := by unfold eS; infer_instance

/-- The summand of (K2) modulo 2 for a pair of legs. -/
def F (P : Pattern n) (r e z f w : Fin n) : ZMod 2 := mi P r e z f w + pc P r e z f w

/-- The double sum of (K2) over `z ∈ S`, `w ∈ S'`, written over legs `(e, z)`, `(f, w)`. -/
def total (P : Pattern n) (i j : Fin n) : ZMod 2 :=
  ∑ z : Fin n, ∑ w : Fin n, ∑ e : Fin n, ∑ f : Fin n,
    ind (inS i j z ∧ Incident e z) * ind (inT i j w ∧ Incident f w) * F P i e z f w

/-- The values of the ends of `r = aᵢ`: `x = i`, `y = i + 1` (no wrap, since `i < j`). -/
theorem hd_val_of_lt {i j : Fin n} (hij : i < j) : (hd i).val = i.val + 1 := by
  have := j.isLt
  have h : i.val < j.val := hij
  rw [hd, nxt_val, if_neg (by omega)]

theorem total_eq_zero (P : Pattern n) (hK : CondK P) (hn : 5 ≤ n) {i j : Fin n} (hij : i < j) :
    total P i j = 0 := by
  have hy := hd_val_of_lt hij
  unfold total
  apply Finset.sum_eq_zero
  intro z _
  apply Finset.sum_eq_zero
  intro w _
  by_cases hz : inS i j z
  · by_cases hw : inT i j w
    · have hz' : ∀ e : Fin n, ind (inS i j z ∧ Incident e z) = ind (Incident e z) := fun e => by
        rw [ind_and, ind_pos hz, one_mul]
      have hw' : ∀ f : Fin n, ind (inT i j w ∧ Incident f w) = ind (Incident f w) := fun f => by
        rw [ind_and, ind_pos hw, one_mul]
      simp only [hz', hw', mul_assoc, ← Finset.mul_sum]
      rw [sum_at (by omega) z]
      rw [sum_at (by omega) w, sum_at (by omega) w]
      unfold inS at hz
      unfold inT at hw
      have hzw : z ≠ w := fun h => by rw [h] at hz; omega
      have hz1 : z ≠ tl i := fun h => by rw [h] at hz; simp only [tl] at hz; omega
      have hz2 : z ≠ hd i := fun h => by rw [h] at hz; omega
      have hw1 : w ≠ tl i := fun h => by rw [h] at hw; simp only [tl] at hw; omega
      have hw2 : w ≠ hd i := fun h => by rw [h] at hw; omega
      have := K2_mod2 P hK (by omega) hzw hz1 hz2 hw1 hw2
      unfold F
      linear_combination this
    · have : ∀ f : Fin n, ind (inT i j w ∧ Incident f w) = 0 := fun f =>
        ind_neg (fun h => hw h.1)
      simp [this]
  · have : ∀ e : Fin n, ind (inS i j z ∧ Incident e z) = 0 := fun e =>
      ind_neg (fun h => hz h.1)
    simp [this]

/-! ## Exchanging the order of summation -/

theorem sum4_comm (X : Fin n → Fin n → Fin n → Fin n → ZMod 2) :
    ∑ z : Fin n, ∑ w : Fin n, ∑ e : Fin n, ∑ f : Fin n, X z w e f
      = ∑ e : Fin n, ∑ f : Fin n, ∑ z : Fin n, ∑ w : Fin n, X z w e f := by
  calc ∑ z : Fin n, ∑ w : Fin n, ∑ e : Fin n, ∑ f : Fin n, X z w e f
      = ∑ z : Fin n, ∑ e : Fin n, ∑ w : Fin n, ∑ f : Fin n, X z w e f :=
        Finset.sum_congr rfl (fun z _ => Finset.sum_comm)
    _ = ∑ e : Fin n, ∑ z : Fin n, ∑ w : Fin n, ∑ f : Fin n, X z w e f := Finset.sum_comm
    _ = ∑ e : Fin n, ∑ z : Fin n, ∑ f : Fin n, ∑ w : Fin n, X z w e f :=
        Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun z _ => Finset.sum_comm))
    _ = ∑ e : Fin n, ∑ f : Fin n, ∑ z : Fin n, ∑ w : Fin n, X z w e f :=
        Finset.sum_congr rfl (fun e _ => Finset.sum_comm)

/-- The crossing part of the double sum, over pairs of edges. -/
def sumA (P : Pattern n) (i j : Fin n) : ZMod 2 :=
  ∑ e : Fin n, ∑ f : Fin n, ∑ z : Fin n, ∑ w : Fin n,
    ind (inS i j z ∧ Incident e z) * ind (inT i j w ∧ Incident f w) * mi P i e z f w

/-- The order part of the double sum, over pairs of edges. -/
def sumB (P : Pattern n) (i j : Fin n) : ZMod 2 :=
  ∑ e : Fin n, ∑ f : Fin n, ∑ z : Fin n, ∑ w : Fin n,
    ind (inS i j z ∧ Incident e z) * ind (inT i j w ∧ Incident f w) * pc P i e z f w

theorem total_eq_edges (P : Pattern n) (i j : Fin n) : total P i j = sumA P i j + sumB P i j := by
  unfold total sumA sumB F
  rw [sum4_comm]
  simp only [mul_add, Finset.sum_add_distrib]

/-! ## Values on the cycle -/

/-- The value facts of independent `aᵢ, aⱼ`, `i < j`: `i + 2 ≤ j`, and `i ≠ 0` when `j = n - 1`. -/
theorem vals_of_indep (hn : 5 ≤ n) {i j : Fin n} (hij : i < j) (hind : Indep i j) :
    i.val + 2 ≤ j.val ∧ (j.val + 1 = n → 0 < i.val) := by
  have h := (indep_iff (by omega) i j hij).mp hind
  have : i.val < j.val := hij
  have := j.isLt
  omega

/-- Every edge is `aᵢ`, `aⱼ`, one of `a_{i+1}, …, a_{j-1}`, or one of `a_{j+1}, …, a_{i-1}`. -/
theorem sum_split {i j : Fin n} (hij : i < j) (G : Fin n → ZMod 2) :
    ∑ e : Fin n, G e = G i + G j + ∑ e : Fin n, ind (eS i j e) * G e
      + ∑ e : Fin n, ind (inT i j e) * G e := by
  have hlt : i.val < j.val := hij
  have : ∀ e : Fin n, G e = ind (e = i) * G e + ind (e = j) * G e + ind (eS i j e) * G e
      + ind (inT i j e) * G e := by
    intro e
    have hc : e.val = i.val ∨ e.val = j.val ∨ (i.val < e.val ∧ e.val < j.val)
        ∨ (j.val < e.val ∨ e.val < i.val) := by omega
    rcases hc with h | h | h | h
    · have h1 : e = i := Fin.ext h
      rw [ind_pos h1, ind_neg (fun x : e = j => by rw [x] at h; omega),
        ind_neg (fun x : eS i j e => by unfold eS at x; omega),
        ind_neg (fun x : inT i j e => by unfold inT at x; omega)]
      ring
    · have h1 : e = j := Fin.ext h
      rw [ind_neg (fun x : e = i => by rw [x] at h; omega), ind_pos h1,
        ind_neg (fun x : eS i j e => by unfold eS at x; omega),
        ind_neg (fun x : inT i j e => by unfold inT at x; omega)]
      ring
    · rw [ind_neg (fun x : e = i => by rw [x] at h; omega),
        ind_neg (fun x : e = j => by rw [x] at h; omega), ind_pos (show eS i j e from h),
        ind_neg (fun x : inT i j e => by unfold inT at x; omega)]
      ring
    · rw [ind_neg (fun x : e = i => by rw [x] at h; omega),
        ind_neg (fun x : e = j => by rw [x] at h; omega),
        ind_neg (fun x : eS i j e => by unfold eS at x; omega), ind_pos (show inT i j e from h)]
      ring
  rw [Finset.sum_congr rfl (fun e _ => this e)]
  simp only [Finset.sum_add_distrib, sum_ind_eq]

theorem nxt_spec (k : Fin n) :
    (k.val + 1 < n ∧ (nxt k).val = k.val + 1) ∨ (k.val + 1 = n ∧ (nxt k).val = 0) := by
  have := k.isLt
  rw [nxt_val]
  split_ifs <;> omega

theorem prv_spec (k : Fin n) :
    (k.val = 0 ∧ (prv k).val = n - 1) ∨ (0 < k.val ∧ (prv k).val = k.val - 1) := by
  rw [prv_val]
  split_ifs <;> omega

/-- Close a goal about values on the cycle (linear arithmetic after unfolding; the successor
values enter through `nxt_spec`, added by the caller). -/
macro "cyc" : tactic => `(tactic|
  (simp only [Indep, inS, inT, eS, tl, hd, ne_eq, Fin.ext_iff] at *
   omega))

section Sides

variable {i j : Fin n}

theorem v_inT_notS (hn : 5 ≤ n) (hij : i < j) (hind : Indep i j) {e : Fin n} (he : inT i j e) :
    ¬ inS i j (tl e) ∧ ¬ inS i j (hd e) := by
  have := vals_of_indep hn hij hind; have := nxt_spec e; have := j.isLt
  constructor <;> cyc

theorem v_r (hn : 5 ≤ n) (hij : i < j) (hind : Indep i j) :
    ¬ inS i j (tl i) ∧ ¬ inS i j (hd i) ∧ ¬ inT i j (tl i) ∧ ¬ inT i j (hd i) := by
  have := vals_of_indep hn hij hind; have := nxt_spec i; have := j.isLt
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cyc

theorem v_eS_notT (hn : 5 ≤ n) (hij : i < j) (hind : Indep i j) {e : Fin n} (he : eS i j e) :
    ¬ inT i j (tl e) ∧ ¬ inT i j (hd e) := by
  have := vals_of_indep hn hij hind; have := nxt_spec e; have := j.isLt
  constructor <;> cyc

theorem v_eS_hd (hn : 5 ≤ n) (hij : i < j) (hind : Indep i j) {e : Fin n} (he : eS i j e) :
    inS i j (hd e) := by
  have := vals_of_indep hn hij hind; have := nxt_spec e; have := j.isLt
  cyc

theorem v_eS_tl (hn : 5 ≤ n) (hij : i < j) (hind : Indep i j) {e : Fin n} (he : eS i j e) :
    inS i j (tl e) ↔ Indep e i := by
  have := vals_of_indep hn hij hind; have := nxt_spec e; have := nxt_spec i; have := j.isLt
  cyc

theorem v_inT_tl {e : Fin n} (he : inT i j e) : inT i j (tl e) := he

theorem v_inT_hd (hn : 5 ≤ n) (hij : i < j) (hind : Indep i j) {e : Fin n} (he : inT i j e) :
    inT i j (hd e) ↔ Indep e i := by
  have := vals_of_indep hn hij hind; have := nxt_spec e; have := nxt_spec i; have := j.isLt
  cyc

theorem v_cross (hn : 5 ≤ n) (hij : i < j) (hind : Indep i j) {e f : Fin n} (he : eS i j e)
    (hf : inT i j f) : Indep e f := by
  have := vals_of_indep hn hij hind; have := nxt_spec e; have := nxt_spec f; have := j.isLt
  cyc

theorem v_j (hn : 5 ≤ n) (hij : i < j) (hind : Indep i j) :
    inS i j (tl j) ∧ ¬ inT i j (tl j) ∧ inT i j (hd j) ∧ ¬ inS i j (hd j) := by
  have := vals_of_indep hn hij hind; have := nxt_spec j
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cyc

theorem v_eS_ne {e : Fin n} (he : eS i j e) : e ≠ i ∧ e ≠ j := by
  unfold eS at he
  exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩

theorem v_inT_ne (hij : i < j) {e : Fin n} (he : inT i j e) : e ≠ i ∧ e ≠ j := by
  have h' : i.val < j.val := hij
  unfold inT at he
  exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩

end Sides

/-! ## Legs met by an edge -/

theorem meets_tl (P : Pattern n) (hn : 2 ≤ n) {r e f : Fin n} (hi : Indep e r) :
    MeetsLeg P r e (tl e) f ↔ P.lt e f r = true := by
  simp [MeetsLeg, hi, tl_ne_hd hn e]

theorem meets_hd (P : Pattern n) (hn : 2 ≤ n) {r e f : Fin n} (hi : Indep e r) :
    MeetsLeg P r e (hd e) f ↔ P.lt e r f = true := by
  simp [MeetsLeg, hi, (tl_ne_hd hn e).symm]

/-- The number (mod 2) of legs of `e` at vertices of `S` met by `f`. -/
def mS (P : Pattern n) (i j e f : Fin n) : ZMod 2 :=
  ∑ z : Fin n, ind (inS i j z ∧ Incident e z) * ind (MeetsLeg P i e z f)

/-- The number (mod 2) of legs of `f` at vertices of `S'` met by `e`. -/
def mT (P : Pattern n) (i j f e : Fin n) : ZMod 2 :=
  ∑ w : Fin n, ind (inT i j w ∧ Incident f w) * ind (MeetsLeg P i f w e)

theorem mi_eq (P : Pattern n) (r e z f w : Fin n) :
    mi P r e z f w = ind (Indep e f) * ind (MeetsLeg P r e z f) * ind (MeetsLeg P r f w e) := by
  unfold mi
  change ind (_ ∧ _ ∧ _) = _
  rw [ind_and, ind_and, mul_assoc]

/-- The crossing part for one pair of edges. -/
theorem pairA (P : Pattern n) (i j e f : Fin n) :
    ∑ z : Fin n, ∑ w : Fin n,
      ind (inS i j z ∧ Incident e z) * ind (inT i j w ∧ Incident f w) * mi P i e z f w
      = ind (Indep e f) * mS P i j e f * mT P i j f e := by
  unfold mS mT
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [mi_eq]
  ring

end ConwayThrackle.RankParity
