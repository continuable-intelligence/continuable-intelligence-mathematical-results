import ConwayThrackle.RankParityB

set_option autoImplicit false

/-!
`rankParity : RankParityStatement`. For `n ≥ 5`, a pattern `P` on `Cₙ` with (K), and independent
`aᵢ, aⱼ`, `i < j`, `d = j - i`: the double sum of (K2) over `S × S'` vanishes (`total_eq_zero`); its
crossing part is `rank_{aⱼ}(aᵢ) + (d - 2) + (d - 1)(n - d - 1)` and its order part is `rank_{aᵢ}(aⱼ)
+ (n - d - 2)` in `ZMod 2` (`sumA_eq`, `sumB_eq` and the counts below), so `rank_{aᵢ}(aⱼ) +
rank_{aⱼ}(aᵢ) = (d - 1)(n - d - 1) + n` in `ZMod 2`. The argument is uniform in `n`; no pattern is
enumerated.
-/

namespace ConwayThrackle.RankParity

variable {n : ℕ}

/-! ## Counting edges by their values -/

theorem card_vals (a b : ℕ) (hb : b ≤ n) :
    (Finset.univ.filter (fun e : Fin n => a ≤ e.val ∧ e.val < b)).card = b - a := by
  rw [← Nat.card_Ico a b]
  apply Finset.card_bij (fun e _ => e.val)
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp [Finset.mem_Ico, he]
  · intro e₁ _ e₂ _ h
    exact Fin.ext h
  · intro k hk
    rw [Finset.mem_Ico] at hk
    exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩

theorem sum_ind_vals (a b : ℕ) (hb : b ≤ n) :
    ∑ e : Fin n, ind (a ≤ e.val ∧ e.val < b) = ((b - a : ℕ) : ZMod 2) := by
  rw [← card_vals a b hb, Finset.natCast_card_filter]
  rfl

/-- The rank as a sum of order indicators. -/
theorem rank_cast (P : Pattern n) (e f : Fin n) :
    ((rank P e f : ℕ) : ZMod 2) = ∑ g : Fin n, bz (P.lt e g f) := by
  unfold rank
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro g _
  cases h : P.lt e g f
  · simp [bz]
  · simp [bz, (P.lt_dom e g f h).1]

theorem bz_lt_of_not_indep (P : Pattern n) {e g f : Fin n} (h : ¬ Indep e g) :
    bz (P.lt e g f) = 0 := by
  cases h' : P.lt e g f
  · rfl
  · exact absurd (P.lt_dom e g f h').1 h

section Main

variable {i j : Fin n}

theorem rank_ij_split (P : Pattern n) (hij : i < j) : ((rank P i j : ℕ) : ZMod 2)
    = ∑ e : Fin n, ind (eS i j e ∧ e ≠ hd i) * bz (P.lt i e j)
      + ∑ f : Fin n, ind (inT i j f ∧ f ≠ prv i) * bz (P.lt i f j) := by
  rw [rank_cast, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  rcases cls4 hij g with rfl | rfl | hg | hg
  · rw [bz_lt_of_not_indep P (not_indep_self g)]; ring
  · rw [P.lt_irrefl]; simp
  · by_cases hgy : g = hd i
    · subst hgy
      rw [bz_lt_of_not_indep P (e := i) (g := hd i) (f := j) (fun h => h.2.2.2.1 rfl)]; ring
    · rw [ind_pos ⟨hg, hgy⟩, ind_neg (fun h => eS_not_inT hg h.1)]; ring
  · by_cases hgx : g = prv i
    · subst hgx
      rw [bz_lt_of_not_indep P (e := i) (g := prv i) (f := j)
        (fun h => h.2.2.1 (nxt_prv i).symm)]
      ring
    · rw [ind_neg (fun h => eS_not_inT h.1 hg), ind_pos ⟨hg, hgx⟩]; ring

theorem rank_ji_split (P : Pattern n) (hij : i < j) : ((rank P j i : ℕ) : ZMod 2)
    = ∑ e : Fin n, ind (eS i j e) * bz (P.lt j e i)
      + ∑ f : Fin n, ind (inT i j f) * bz (P.lt j f i) := by
  rw [rank_cast, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  rcases cls4 hij g with rfl | rfl | hg | hg
  · rw [P.lt_irrefl, ind_neg (fun h => (v_eS_ne h).1 rfl),
      ind_neg (fun h => (v_inT_ne hij h).1 rfl)]
    simp
  · rw [bz_lt_of_not_indep P (not_indep_self g)]; ring
  · rw [ind_pos hg, ind_neg (fun h => eS_not_inT hg h)]; ring
  · rw [ind_neg (fun h => eS_not_inT h hg), ind_pos hg]; ring

theorem flip_sum (P : Pattern n) (hind : Indep i j) :
    ∑ e : Fin n, ind (eS i j e) * bz (P.lt j i e)
      = ∑ e : Fin n, ind (eS i j e ∧ Indep j e)
        + ∑ e : Fin n, ind (eS i j e) * bz (P.lt j e i) := by
  have hji : Indep j i := (indep_comm i j).mp hind
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : eS i j e
  · rw [bz_lt_flip' P hji (v_eS_ne he).1, ind_and, ind_pos he]
    unfold ind
    ring
  · rw [ind_neg he, ind_neg (fun h => he h.1)]; ring

theorem count_eS : ∑ e : Fin n, ind (eS i j e) = ((j.val - (i.val + 1) : ℕ) : ZMod 2) := by
  have := j.isLt
  rw [← sum_ind_vals (n := n) (i.val + 1) j.val (by omega)]
  apply Finset.sum_congr rfl
  intro e _
  apply ind_congr
  unfold eS
  omega

theorem count_inT (hij : i < j) : ∑ e : Fin n, ind (inT i j e)
    = ((n - (j.val + 1) : ℕ) : ZMod 2) + ((i.val - 0 : ℕ) : ZMod 2) := by
  have := i.isLt
  rw [← sum_ind_vals (n := n) (j.val + 1) n le_rfl, ← sum_ind_vals (n := n) 0 i.val (by omega),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have := e.isLt
  have : i.val < j.val := hij
  by_cases h1 : j.val + 1 ≤ e.val
  · rw [ind_pos (show inT i j e by unfold inT; omega), ind_pos ⟨h1, e.isLt⟩,
      ind_neg (fun h => by omega)]
    ring
  · by_cases h2 : e.val < i.val
    · rw [ind_pos (show inT i j e by unfold inT; omega), ind_neg (fun h => h1 h.1),
        ind_pos ⟨Nat.zero_le _, h2⟩]
      ring
    · rw [ind_neg (fun h => by unfold inT at h; omega), ind_neg (fun h => h1 h.1),
        ind_neg (fun h => h2 h.2)]
      ring

theorem count_eS_indep (hn : 5 ≤ n) (hij : i < j) (hind : Indep i j) :
    ∑ e : Fin n, ind (eS i j e ∧ Indep j e) = ((j.val - 1 - (i.val + 1) : ℕ) : ZMod 2) := by
  have := j.isLt
  rw [← sum_ind_vals (n := n) (i.val + 1) (j.val - 1) (by omega)]
  apply Finset.sum_congr rfl
  intro e _
  apply ind_congr
  have := vals_of_indep hn hij hind; have := nxt_spec e; have := nxt_spec j
  cyc

theorem count_H (hn : 5 ≤ n) (hij : i < j) (hind : Indep i j) :
    ∑ e : Fin n, ind (inT i j e) = ∑ e : Fin n, ind (inT i j e ∧ e ≠ prv i) + 1 := by
  have hcx := v_cx hn hij hind
  rw [← sum_ind_eq (prv i) (fun _ => (1 : ZMod 2)), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : e = prv i
  · subst h
    rw [ind_pos hcx, ind_neg (fun h => h.2 rfl), ind_pos rfl]
    ring
  · rw [ind_neg h]
    by_cases ht : inT i j e
    · rw [ind_pos ht, ind_pos ⟨ht, h⟩]; ring
    · rw [ind_neg ht, ind_neg (fun h' => ht h'.1)]; ring

end Main

theorem rankParity : RankParityStatement := by
  intro n hn P hK i j hij hind
  have hj := j.isLt
  have hlt : i.val < j.val := hij
  have hv := vals_of_indep hn hij hind
  have h0 : sumA P i j + sumB P i j = 0 := by
    rw [← total_eq_edges]; exact total_eq_zero P hK hn hij
  rw [sumA_eq P hn hij hind, sumB_eq P hn hij hind, flip_sum P hind,
    count_eS, count_inT hij, count_eS_indep hn hij hind] at h0
  have hH := count_H hn hij hind
  rw [count_inT hij] at hH
  have hnat : (j.val - 1 - (i.val + 1)) + (j.val - (i.val + 1)) * ((n - (j.val + 1)) + (i.val - 0))
      + ((n - (j.val + 1)) + (i.val - 0)) + 1 + 2
      = (j.val - i.val - 1) * (n - (j.val - i.val) - 1) + n := by
    have e1 : j.val - (i.val + 1) = j.val - i.val - 1 := by omega
    have e2 : (n - (j.val + 1)) + (i.val - 0) = n - (j.val - i.val) - 1 := by omega
    rw [e1, e2]
    generalize (j.val - i.val - 1) * (n - (j.val - i.val) - 1) = M
    omega
  have hcast := congrArg (Nat.cast : ℕ → ZMod 2) hnat
  push_cast at hcast ⊢
  rw [rank_ij_split P hij, rank_ji_split P hij]
  have two : (2 : ZMod 2) = 0 := rfl
  linear_combination (-1 : ZMod 2) * h0 + hcast - hH
    + (-((j.val - 1 - (i.val + 1) : ℕ) : ZMod 2)
        - ((j.val - (i.val + 1) : ℕ) : ZMod 2)
          * (((n - (j.val + 1) : ℕ) : ZMod 2) + ((i.val - 0 : ℕ) : ZMod 2))
        - ∑ e : Fin n, ind (inT i j e ∧ e ≠ prv i) - 2
        + ∑ e : Fin n, ind (eS i j e ∧ e ≠ hd i) * bz (P.lt i e j)
        + ∑ f : Fin n, ind (inT i j f ∧ f ≠ prv i) * bz (P.lt i f j)
        + ∑ e : Fin n, ind (eS i j e) * bz (P.lt j e i)
        + ∑ f : Fin n, ind (inT i j f) * bz (P.lt j f i)
        + ((j.val - i.val - 1 : ℕ) : ZMod 2) * ((n - (j.val + 1) : ℕ) : ZMod 2)
        + ((j.val - i.val - 1 : ℕ) : ZMod 2) * ((i.val - 0 : ℕ) : ZMod 2)
        + ((j.val - 1 - (i.val + 1) : ℕ) : ZMod 2)
        + ∑ e : Fin n, ind (inT i j e ∧ e ≠ prv i)) * two

end ConwayThrackle.RankParity
