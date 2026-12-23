import ConwayThrackle.RankParitySum

set_option autoImplicit false

/-!
# The crossing part of the double sum

For independent `aᵢ, aⱼ`, `i < j`, cut along `r = aᵢ`: the crossing part of the double sum of (K2)
over `S × S'` is (`sumA_eq`)

`Σ_{f ∈ S'-edges} [f <_{aⱼ} aᵢ] + Σ_{e ∈ S-edges} [aᵢ <_{aⱼ} e] + #(S-edges) · #(S'-edges)`

in `ZMod 2`, where the `S`-edges are `a_{i+1}, …, a_{j-1}` and the `S'`-edges are `a_{j+1}, …,
a_{i-1}`: every edge of `S` crosses every edge of `S'` on exactly one pair of legs
(`meets_one_leg`), and `aⱼ`, the only edge with a leg on each side, contributes the rest.
-/

namespace ConwayThrackle.RankParity

variable {n : ℕ}

section Legs

variable (P : Pattern n) {i j : Fin n}

theorem mS_zero (hn : 5 ≤ n) {e : Fin n} (f : Fin n) (h1 : ¬ inS i j (tl e))
    (h2 : ¬ inS i j (hd e)) : mS P i j e f = 0 := by
  unfold mS
  rw [sum_legs (p := inS i j) (by omega), ind_neg h1, ind_neg h2]
  ring

theorem mT_zero (hn : 5 ≤ n) {f : Fin n} (e : Fin n) (h1 : ¬ inT i j (tl f))
    (h2 : ¬ inT i j (hd f)) : mT P i j f e = 0 := by
  unfold mT
  rw [sum_legs (p := inT i j) (by omega), ind_neg h1, ind_neg h2]
  ring

theorem mS_eS (hn : 5 ≤ n) (hij : i < j) (hind : Indep i j) {e f : Fin n} (he : eS i j e)
    (hf : Indep e f) (hfr : f ≠ i) : mS P i j e f = 1 := by
  unfold mS
  rw [sum_legs (p := inS i j) (by omega), ind_pos (v_eS_hd hn hij hind he)]
  by_cases hi : Indep e i
  · rw [ind_pos ((v_eS_tl hn hij hind he).mpr hi), one_mul, one_mul]
    exact meets_one_leg P (by omega) hi hf hfr
  · rw [ind_neg (fun h => hi ((v_eS_tl hn hij hind he).mp h)),
      ind_pos (meets_adj P (z := hd e) (f := f) hi)]
    ring

theorem mT_inT (hn : 5 ≤ n) (hij : i < j) (hind : Indep i j) {f e : Fin n} (hf : inT i j f)
    (he : Indep f e) (her : e ≠ i) : mT P i j f e = 1 := by
  unfold mT
  rw [sum_legs (p := inT i j) (by omega), ind_pos (v_inT_tl hf)]
  by_cases hi : Indep f i
  · rw [ind_pos ((v_inT_hd hn hij hind hf).mpr hi), one_mul, one_mul]
    exact meets_one_leg P (by omega) hi he her
  · rw [ind_neg (fun h => hi ((v_inT_hd hn hij hind hf).mp h)),
      ind_pos (meets_adj P (z := tl f) (f := e) hi)]
    ring

theorem mS_j (hn : 5 ≤ n) (hij : i < j) (hind : Indep i j) (f : Fin n) :
    mS P i j j f = bz (P.lt j f i) := by
  obtain ⟨h1, -, -, h4⟩ := v_j hn hij hind
  unfold mS
  rw [sum_legs (p := inS i j) (by omega), ind_pos h1, ind_neg h4,
    ind_congr (meets_tl P (by omega) ((indep_comm i j).mp hind))]
  simp only [one_mul, zero_mul, add_zero]
  rfl

theorem mT_j (hn : 5 ≤ n) (hij : i < j) (hind : Indep i j) (e : Fin n) :
    mT P i j j e = bz (P.lt j i e) := by
  obtain ⟨-, h2, h3, -⟩ := v_j hn hij hind
  unfold mT
  rw [sum_legs (p := inT i j) (by omega), ind_neg h2, ind_pos h3,
    ind_congr (meets_hd P (by omega) ((indep_comm i j).mp hind))]
  simp only [one_mul, zero_mul, zero_add]
  rfl

end Legs

/-- Every edge is `aᵢ`, `aⱼ`, an `S`-edge or an `S'`-edge. -/
theorem cls4 {i j : Fin n} (hij : i < j) (e : Fin n) :
    e = i ∨ e = j ∨ eS i j e ∨ inT i j e := by
  have h : i.val < j.val := hij
  have hc : e.val = i.val ∨ e.val = j.val ∨ (i.val < e.val ∧ e.val < j.val)
      ∨ (j.val < e.val ∨ e.val < i.val) := by omega
  rcases hc with h1 | h1 | h1 | h1
  · exact Or.inl (Fin.ext h1)
  · exact Or.inr (Or.inl (Fin.ext h1))
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr h1))

theorem eS_not_inT {i j e : Fin n} (he : eS i j e) (h : inT i j e) : False := by
  unfold eS at he; unfold inT at h; omega

/-- `[f <ₑ g]` forces `f ∈ I(e)`. -/
theorem bz_lt_indep (P : Pattern n) (e f g : Fin n) :
    ind (Indep e f) * bz (P.lt e f g) = bz (P.lt e f g) := by
  cases h : P.lt e f g
  · simp
  · rw [ind_pos (P.lt_dom e f g h).1, one_mul]

/-- The row of the crossing part at the edge `e`. -/
def rowA (P : Pattern n) (i j e : Fin n) : ZMod 2 :=
  ∑ f : Fin n, ind (Indep e f) * mS P i j e f * mT P i j f e

theorem sumA_rows (P : Pattern n) (i j : Fin n) : sumA P i j = ∑ e : Fin n, rowA P i j e := by
  unfold sumA rowA
  exact Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun f _ => pairA P i j e f))

section Rows

variable (P : Pattern n) {i j : Fin n} (hn : 5 ≤ n) (hij : i < j) (hind : Indep i j)
include hn hij hind

theorem rowA_i : rowA P i j i = 0 := by
  obtain ⟨h1, h2, -, -⟩ := v_r hn hij hind
  unfold rowA
  exact Finset.sum_eq_zero (fun f _ => by rw [mS_zero P hn f h1 h2]; ring)

theorem rowA_inT {e : Fin n} (he : inT i j e) : rowA P i j e = 0 := by
  obtain ⟨h1, h2⟩ := v_inT_notS hn hij hind he
  unfold rowA
  exact Finset.sum_eq_zero (fun f _ => by rw [mS_zero P hn f h1 h2]; ring)

theorem rowA_j : rowA P i j j = ∑ f : Fin n, ind (inT i j f) * bz (P.lt j f i) := by
  have hji : j ≠ i := fun h => by rw [h] at hij; exact lt_irrefl _ hij
  unfold rowA
  apply Finset.sum_congr rfl
  intro f _
  rcases cls4 hij f with rfl | rfl | hf | hf
  · obtain ⟨-, -, h3, h4⟩ := v_r hn hij hind
    rw [mT_zero P hn j h3 h4, ind_neg (fun h => (v_inT_ne hij h).1 rfl)]
    ring
  · rw [ind_neg (not_indep_self f), ind_neg (fun h => (v_inT_ne hij h).2 rfl)]
    ring
  · obtain ⟨g1, g2⟩ := v_eS_notT hn hij hind hf
    rw [mT_zero P hn j g1 g2, ind_neg (fun h => eS_not_inT hf h)]
    ring
  · rw [ind_pos hf, mS_j P hn hij hind, one_mul]
    cases h : P.lt j f i
    · simp
    · have hjf := (P.lt_dom j f i h).1
      rw [ind_pos hjf, mT_inT P hn hij hind hf ((indep_comm j f).mp hjf) hji]
      rfl

theorem rowA_eS {e : Fin n} (he : eS i j e) :
    rowA P i j e = bz (P.lt j i e) + ∑ f : Fin n, ind (inT i j f) := by
  have hji : j ≠ i := fun h => by rw [h] at hij; exact lt_irrefl _ hij
  have hei := (v_eS_ne he).1
  unfold rowA
  have key : ∀ f : Fin n, ind (Indep e f) * mS P i j e f * mT P i j f e
      = ind (f = j) * bz (P.lt j i e) + ind (inT i j f) := by
    intro f
    rcases cls4 hij f with rfl | rfl | hf | hf
    · obtain ⟨-, -, h3, h4⟩ := v_r hn hij hind
      rw [mT_zero P hn e h3 h4, ind_neg (fun h => (v_inT_ne hij h).1 rfl), ind_neg hji.symm]
      ring
    · rw [mT_j P hn hij hind, ind_pos rfl, ind_neg (fun h => (v_inT_ne hij h).2 rfl)]
      cases h : P.lt f i e
      · simp
      · have hfe := (P.lt_dom f i e h).2
        rw [ind_pos ((indep_comm f e).mp hfe), mS_eS P hn hij hind he ((indep_comm f e).mp hfe) hji]
        rfl
    · obtain ⟨g1, g2⟩ := v_eS_notT hn hij hind hf
      rw [mT_zero P hn e g1 g2, ind_neg (v_eS_ne hf).2, ind_neg (fun h => eS_not_inT hf h)]
      ring
    · have hef := v_cross hn hij hind he hf
      rw [ind_pos hef, mS_eS P hn hij hind he hef (v_inT_ne hij hf).1,
        mT_inT P hn hij hind hf ((indep_comm e f).mp hef) hei, ind_neg (v_inT_ne hij hf).2,
        ind_pos hf]
      ring
  rw [Finset.sum_congr rfl (fun f _ => key f), Finset.sum_add_distrib, sum_ind_eq]

theorem sumA_eq : sumA P i j = ∑ f : Fin n, ind (inT i j f) * bz (P.lt j f i)
    + ∑ e : Fin n, ind (eS i j e) * bz (P.lt j i e)
    + (∑ e : Fin n, ind (eS i j e)) * (∑ f : Fin n, ind (inT i j f)) := by
  rw [sumA_rows, sum_split hij, rowA_i P hn hij hind, rowA_j P hn hij hind]
  have h1 : ∀ e : Fin n, ind (eS i j e) * rowA P i j e
      = ind (eS i j e) * bz (P.lt j i e) + ind (eS i j e) * ∑ f : Fin n, ind (inT i j f) := by
    intro e
    by_cases he : eS i j e
    · rw [rowA_eS P hn hij hind he]; ring
    · rw [ind_neg he]; ring
  have h2 : ∀ e : Fin n, ind (inT i j e) * rowA P i j e = 0 := by
    intro e
    by_cases he : inT i j e
    · rw [rowA_inT P hn hij hind he]; ring
    · rw [ind_neg he]; ring
  rw [Finset.sum_congr rfl (fun e _ => h1 e), Finset.sum_congr rfl (fun e _ => h2 e),
    Finset.sum_add_distrib, ← Finset.sum_mul]
  simp only [Finset.sum_const_zero]
  ring

end Rows

end ConwayThrackle.RankParity
