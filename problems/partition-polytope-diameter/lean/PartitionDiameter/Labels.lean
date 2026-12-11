import PartitionDiameter.Stage

/-!
# Labels of three families of layers

`F`, `G`, `S` are families of `b` permutations of `Fin n`, completed by four copies of the identity.
The arcs of `F` and `G` get labels that are increasing for a linear order. The slots of `S` are
tokens whose types are complementary to the labels, and the numbers of hosts are chosen such that
the numbers of tokens and hosts of every type agree.
-/

set_option autoImplicit false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace PartitionPolytope

open Finset Equiv

/-- A family of layers with four more identities. -/
def hat {β : Type*} {b : ℕ} (F : Fin b → Perm β) : Fin b ⊕ (Bool × Bool) → Perm β :=
  Sum.elim F fun _ => 1

/-- The indicator. -/
def ind (x : Bool) : ℤ := if x then 1 else 0

/-- The sign of a type. -/
def sg (c : Bool × Bool) : ℤ := if c.1 = c.2 then 1 else -1

/-- The order `t-1, …, 0, t, …, n-1`. -/
def key (t v : ℕ) : ℤ := if v < t then -(v : ℤ) - 1 else v

theorem key_ne {t v w : ℕ} (h : v ≠ w) : key t v ≠ key t w := by
  unfold key
  split_ifs <;> omega

theorem key_succ {t v : ℕ} (h : v ≠ t) : key (t + 1) v = key t v := by
  unfold key
  split_ifs <;> omega

theorem ind_card {X : Type*} [Fintype X] (q : X → Bool) : ((#{x | q x = true} : ℕ) : ℤ) =
    ∑ x, ind (q x) := by
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun x _ => by unfold ind; rfl

theorem ind_card' {X : Type*} [Fintype X] (f : X → Bool × Bool) (c : Bool × Bool) :
    ((#{x | f x = c} : ℕ) : ℤ) = ∑ x, ind (decide (f x = c)) := by
  rw [← ind_card]
  simp

/-- The labels of the second family at time `t`. -/
def labY {n b : ℕ} (G : Fin b → Perm (Fin n)) (t : ℕ) : Fin b ⊕ (Bool × Bool) → Fin n → Bool
  | Sum.inl l, u => if G l u = u then decide ((u : ℕ) < t) else decide (key t u < key t (G l u))
  | Sum.inr c, _ => !c.2

theorem exists_labels {n b : ℕ} (hn : 2 * b ≤ n) (F G S : Fin b → Perm (Fin n)) :
    ∃ (X Y : Fin b ⊕ (Bool × Bool) → Fin n → Bool) (m : Fin n → Bool × Bool → ℕ),
      (∀ c, #{e : (Fin b ⊕ (Bool × Bool)) × Fin n |
        (!X e.1 e.2, !Y e.1 ((hat G e.1)⁻¹ (hat S e.1 e.2))) = c} = ∑ v, m v c) ∧
      (∀ v i, m v (i, true) + m v (i, false) = #{l | (!X l ((hat F l)⁻¹ v)) = i}) ∧
      (∀ v i, m v (true, i) + m v (false, i) = #{l | (!Y l v) = i}) ∧
      (∀ c v, X (Sum.inr c) v = !c.1) ∧ (∀ c v, Y (Sum.inr c) v = !c.2) ∧
      (∀ i, ∃ k : Fin n → ℤ, ∀ l v, hat F l v ≠ v → X l v = i → k v < k (hat F l v)) ∧
      ∀ i, ∃ k : Fin n → ℤ, ∀ l v, hat G l v ≠ v → Y l v = i → k v < k (hat G l v) := by
  classical
  let Λ := Fin b ⊕ (Bool × Bool)
  let X : Λ → Fin n → Bool := fun l v => Sum.elim (fun l => decide (v < F l v)) (fun c => !c.1) l
  let A : Λ → Fin n → Bool := fun l v => !X l ((hat F l)⁻¹ v)
  let A' : Λ → Fin n → Bool := fun l w => !X l ((hat S l)⁻¹ (hat G l w))
  let cc : Λ → Fin n → ℤ := fun l w => ind (A' l w) - ind (A l w)
  have hcc : ∀ l, ∑ w, cc l w = 0 := by
    intro l
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    have h1 : ∑ w, ind (A' l w) = ∑ w, ind (!X l w) :=
      Equiv.sum_comp ((hat S l)⁻¹ * hat G l) fun w => ind (!X l w)
    have h2 : ∑ w, ind (A l w) = ∑ w, ind (!X l w) :=
      Equiv.sum_comp ((hat F l)⁻¹) fun w => ind (!X l w)
    rw [h1, h2]
  have hcc0 : ∀ c w, cc (Sum.inr c) w = 0 := fun c w => sub_self _
  have hcc1 : ∀ l w, |cc l w| ≤ 1 := by
    intro l w
    simp only [cc, ind]
    split_ifs <;> simp
  let M : ℕ → ℤ := fun t => ∑ l, ∑ w, ind (!labY G t l w) * cc l w
  obtain ⟨t, ht⟩ : ∃ t, |M t| ≤ 2 * b := by
    refine exists_small M n (2 * b) (by positivity) ?_ ?_
    · intro t ht
      simp only [M]
      rw [← Finset.sum_sub_distrib]
      have hl : ∀ l : Fin b, |∑ w, ind (!labY G (t + 1) (Sum.inl l) w) * cc (Sum.inl l) w -
          ∑ w, ind (!labY G t (Sum.inl l) w) * cc (Sum.inl l) w| ≤ 2 := by
        intro l
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ w : Fin n, |ind (!labY G (t + 1) (Sum.inl l) w) * cc (Sum.inl l) w -
            ind (!labY G t (Sum.inl l) w) * cc (Sum.inl l) w| ≤
            (if w = ⟨t, ht⟩ then 1 else 0) + if G l w = ⟨t, ht⟩ then 1 else 0 := by
          intro w
          by_cases h1 : w = ⟨t, ht⟩ ∨ G l w = ⟨t, ht⟩
          · have h2 : (1 : ℤ) ≤ (if w = ⟨t, ht⟩ then 1 else 0) +
                if G l w = ⟨t, ht⟩ then 1 else 0 := by
              rcases h1 with h | h
              · rw [if_pos h]
                split_ifs <;> omega
              · rw [if_pos h]
                split_ifs <;> omega
            refine le_trans ?_ h2
            rw [← sub_mul, abs_mul]
            have h3 : |ind (!labY G (t + 1) (Sum.inl l) w) - ind (!labY G t (Sum.inl l) w)| ≤
                1 := by
              simp only [ind]
              split_ifs <;> simp
            calc _ ≤ (1 : ℤ) * 1 := mul_le_mul h3 (hcc1 _ _) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          · rw [not_or] at h1
            have e1 : (w : ℕ) ≠ t := fun h => h1.1 (Fin.ext h)
            have e2 : (G l w : ℕ) ≠ t := fun h => h1.2 (Fin.ext h)
            have e3 : labY G (t + 1) (Sum.inl l) w = labY G t (Sum.inl l) w := by
              simp only [labY, key_succ e1, key_succ e2]
              have e4 : ((w : ℕ) < t + 1) = ((w : ℕ) < t) := propext (by omega)
              simp only [e4]
            rw [e3, sub_self, abs_zero]
            split_ifs <;> simp
        refine (Finset.sum_le_sum fun w _ => hterm w).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ (⟨t, ht⟩ : Fin n),
          if_pos (Finset.mem_univ _)]
        have h4 : ∑ w, (if G l w = ⟨t, ht⟩ then (1 : ℤ) else 0) = 1 := by
          rw [Equiv.sum_comp (G l) fun w => if w = ⟨t, ht⟩ then (1 : ℤ) else 0,
            Finset.sum_ite_eq' univ (⟨t, ht⟩ : Fin n), if_pos (Finset.mem_univ _)]
        rw [h4]
        norm_num
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Fintype.sum_sum_type]
      have h5 : ∑ c : Bool × Bool, |∑ w, ind (!labY G (t + 1) (Sum.inr c) w) * cc (Sum.inr c) w -
          ∑ w, ind (!labY G t (Sum.inr c) w) * cc (Sum.inr c) w| = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        simp only [hcc0, mul_zero, Finset.sum_const_zero, sub_zero, abs_zero]
      rw [h5, add_zero]
      refine (Finset.sum_le_sum fun l _ => hl l).trans ?_
      simp [mul_comm]
    · rw [eq_neg_iff_add_eq_zero]
      simp only [M]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← Finset.sum_add_distrib]
      cases l with
      | inr c => simp only [hcc0, mul_zero, add_zero, Finset.sum_const_zero]
      | inl l =>
        rw [← hcc (Sum.inl l)]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← add_mul]
        have h1 : ind (!labY G n (Sum.inl l) w) + ind (!labY G 0 (Sum.inl l) w) = 1 := by
          have hw : ∀ u : Fin n, key n u = -(u : ℤ) - 1 := fun u => by
            unfold key
            rw [if_pos u.2]
          have hw0 : ∀ u : Fin n, key 0 u = u := fun u => by
            unfold key
            rw [if_neg (by omega)]
          simp only [labY, hw, hw0]
          by_cases hG : G l w = w
          · simp [hG, ind]
          · rw [if_neg hG, if_neg hG]
            have hne : (w : ℕ) ≠ G l w := fun h => hG (Fin.ext h.symm)
            rcases Nat.lt_or_gt_of_ne hne with h | h
            · have e1 : ¬ (-(w : ℤ) - 1 < -((G l w : Fin n) : ℤ) - 1) := by omega
              have e2 : (w : ℤ) < ((G l w : Fin n) : ℤ) := by omega
              simp [e1, e2, ind]
            · have e1 : -(w : ℤ) - 1 < -((G l w : Fin n) : ℤ) - 1 := by omega
              have e2 : ¬ ((w : ℤ) < ((G l w : Fin n) : ℤ)) := by omega
              simp [e1, e2, ind]
        rw [h1, one_mul]
  let Y : Λ → Fin n → Bool := labY G t
  let pr : Fin n → Bool × Bool → ℕ := fun v c => #{l : Λ | (A l v, !Y l v) = c}
  have hpr : ∀ v c, 1 ≤ pr v c := by
    intro v c
    refine Finset.card_pos.2 ⟨Sum.inr c, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    change (! !c.1, ! !c.2) = c
    simp
  let ε : Fin n → ℤ := fun v => if (v : ℕ) < (M t).natAbs then (M t).sign else 0
  have hε : ∀ v, ε v = 0 ∨ ε v = 1 ∨ ε v = -1 := by
    intro v
    simp only [ε]
    split_ifs
    · rcases lt_trichotomy (M t) 0 with h | h | h
      · exact Or.inr (Or.inr (Int.sign_eq_neg_one_of_neg h))
      · exact Or.inl (by rw [h]; rfl)
      · exact Or.inr (Or.inl (Int.sign_eq_one_of_pos h))
    · exact Or.inl rfl
  have hεsum : ∑ v, ε v = M t := by
    have h1 : (M t).natAbs ≤ n := by
      have : ((M t).natAbs : ℤ) ≤ 2 * b := by rw [Int.natCast_natAbs]; exact ht
      omega
    have h2 : #{v : Fin n | (v : ℕ) < (M t).natAbs} = (M t).natAbs := by
      rw [Fin.card_filter_val_lt]
      omega
    simp only [ε]
    rw [← Finset.sum_filter, Finset.sum_const, h2, nsmul_eq_mul, mul_comm]
    exact Int.sign_mul_natAbs (M t)
  let m : Fin n → Bool × Bool → ℕ := fun v c => ((pr v c : ℤ) + ε v * sg c).toNat
  have hm : ∀ v c, (m v c : ℤ) = pr v c + ε v * sg c := by
    intro v c
    refine Int.toNat_of_nonneg ?_
    have h1 := hpr v c
    have h2 : sg c = 1 ∨ sg c = -1 := by
      unfold sg
      split_ifs <;> simp
    rcases hε v with h | h | h <;> rcases h2 with h2 | h2 <;> rw [h, h2] <;> omega
  refine ⟨X, Y, m, ?_, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro c
    have h1 : ((#{e : Λ × Fin n | (!X e.1 e.2, !Y e.1 ((hat G e.1)⁻¹ (hat S e.1 e.2))) = c} : ℕ) :
        ℤ) = ∑ l, ∑ w, ind (decide ((A' l w, !Y l w) = c)) := by
      rw [ind_card', Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Equiv.sum_comp ((hat S l)⁻¹ * hat G l)]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp [A']
    have h2 : ∀ v, (pr v c : ℤ) = ∑ l, ind (decide ((A l v, !Y l v) = c)) := fun v =>
      ind_card' (fun l : Λ => (A l v, !Y l v)) c
    have h3 : ∑ l, ∑ w, ind (decide ((A' l w, !Y l w) = c)) -
        ∑ l, ∑ w, ind (decide ((A l w, !Y l w) = c)) = M t * sg c := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_sub_distrib]
      have h4 : ∀ w, ind (decide ((A' l w, !Y l w) = c)) - ind (decide ((A l w, !Y l w) = c)) =
          ind (!Y l w) * cc l w * sg c + (if c.2 then 0 else if c.1 then cc l w else -cc l w) := by
        intro w
        simp only [cc, ind, sg]
        obtain ⟨c1, c2⟩ := c
        cases c1 <;> cases c2 <;> cases A' l w <;> cases A l w <;> cases Y l w <;> decide
      rw [Finset.sum_congr rfl fun w _ => h4 w, Finset.sum_add_distrib, Finset.sum_mul]
      have h5 : ∑ w, (if c.2 then 0 else if c.1 then cc l w else -cc l w) = 0 := by
        split_ifs
        · simp
        · exact hcc l
        · rw [Finset.sum_neg_distrib, hcc, neg_zero]
      rw [h5, add_zero]
    have h6 : ((∑ v, m v c : ℕ) : ℤ) = ∑ v, (pr v c : ℤ) + M t * sg c := by
      push_cast
      rw [Finset.sum_congr rfl fun v _ => hm v c, Finset.sum_add_distrib, ← Finset.sum_mul, hεsum]
    have h7 : ∑ v, (pr v c : ℤ) = ∑ l, ∑ w, ind (decide ((A l w, !Y l w) = c)) := by
      rw [Finset.sum_congr rfl fun v _ => h2 v, Finset.sum_comm]
    have h8 := h1.trans (sub_eq_iff_eq_add.1 h3)
    have : ((#{e : Λ × Fin n | (!X e.1 e.2, !Y e.1 ((hat G e.1)⁻¹ (hat S e.1 e.2))) = c} : ℕ) :
        ℤ) = ((∑ v, m v c : ℕ) : ℤ) := by rw [h8, h6, h7]; ring
    exact_mod_cast this
  · intro v i
    have h1 : pr v (i, true) + pr v (i, false) = #{l : Λ | A l v = i} := by
      rw [← Finset.card_filter_add_card_filter_not (s := ({l : Λ | A l v = i} : Finset Λ))
        (fun l => (!Y l v) = true), Finset.filter_filter, Finset.filter_filter]
      simp [pr, Prod.mk.injEq]
    have h2 := hm v (i, true)
    have h3 := hm v (i, false)
    have h4 : sg (i, true) = -sg (i, false) := by cases i <;> decide
    rw [h4] at h2
    have h5 : ((m v (i, true) + m v (i, false) : ℕ) : ℤ) =
        (pr v (i, true) + pr v (i, false) : ℕ) := by
      push_cast
      rw [h2, h3]
      ring
    rw [← h1]
    exact_mod_cast h5
  · intro v i
    have h1 : pr v (true, i) + pr v (false, i) = #{l : Λ | (!Y l v) = i} := by
      rw [← Finset.card_filter_add_card_filter_not (s := ({l : Λ | (!Y l v) = i} : Finset Λ))
        (fun l => A l v = true), Finset.filter_filter, Finset.filter_filter]
      simp [pr, Prod.mk.injEq, and_comm]
    have h2 := hm v (true, i)
    have h3 := hm v (false, i)
    have h4 : sg (true, i) = -sg (false, i) := by cases i <;> decide
    rw [h4] at h2
    have h5 : ((m v (true, i) + m v (false, i) : ℕ) : ℤ) =
        (pr v (true, i) + pr v (false, i) : ℕ) := by
      push_cast
      rw [h2, h3]
      ring
    rw [← h1]
    exact_mod_cast h5
  · intro i
    refine ⟨fun v => if i then (v : ℤ) else -(v : ℤ), fun l v hv hX => ?_⟩
    cases l with
    | inr c => exact absurd rfl hv
    | inl l =>
      have hne : (F l v : ℕ) ≠ v := fun h => hv (Fin.ext h)
      change decide (v < F l v) = i at hX
      change (if i then (v : ℤ) else -(v : ℤ)) <
        if i then ((F l v : Fin n) : ℤ) else -((F l v : Fin n) : ℤ)
      cases i with
      | true =>
        have := of_decide_eq_true hX
        simpa using this
      | false =>
        have := of_decide_eq_false hX
        rw [Fin.lt_def] at this
        simp
        omega
  · intro i
    refine ⟨fun v => if i then key t v else -key t v, fun l v hv hY => ?_⟩
    cases l with
    | inr c => exact absurd rfl hv
    | inl l =>
      have hne : key t v ≠ key t (G l v) := key_ne fun h => hv (Fin.ext h.symm)
      replace hv : G l v ≠ v := hv
      change (if G l v = v then _ else _) = i at hY
      rw [if_neg hv] at hY
      change (if i then key t v else -key t v) < if i then key t (G l v) else -key t (G l v)
      cases i with
      | true =>
        have := of_decide_eq_true hY
        simpa using this
      | false =>
        have := of_decide_eq_false hY
        simp
        omega

end PartitionPolytope
