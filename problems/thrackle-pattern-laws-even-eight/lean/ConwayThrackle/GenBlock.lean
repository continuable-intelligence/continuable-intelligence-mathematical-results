import ConwayThrackle.GenHubSwitch

set_option autoImplicit false

/-!
# Block tables: side constancy, cut transfer of the adjacent-pair law, the sign law at the hub-switch paths

* (BT1) `block_side`, `block_side'`: on `e ∈ S` every `T`-edge lies on the same side of a given
  `S`-edge `k` of `I(e)`.
* (BT2) `apl_cut_transfer`: the right side of the adjacent-pair law (`adjacent_pair_law`) at a
  directed path `a → b → c` takes the same value at two cuts `r`, `r'` that lie on the same sides of
  `c` along `a` and of `a` along `c`; `block_apl_transfer`: on a block table this holds for all cuts
  of the other family when `a, c ∈ S`.
* (BT3) `block_extreme`, `apl_block_c`, `apl_block_a`: on a block table a self edge of the cut is
  extreme against the two cross edges of the path, so the adjacent-pair law has a closed form at
  every cut of the other family; `block_hub_c`, `block_hub_a`: the hub-switch paths `A_{i₀-2} →
  A_{i₀-1} → B_{j₀}` (cut `r ∈ B`) and `A_{i₀-1} → B_{j₀} → B_{j₀+1}` (cut `r ∈ A`) of a
  figure-eight; the two other hub-switch paths are the same theorems with `A` and `B` exchanged.

All statements are laws for every pattern and every pair of families; no size parameter.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (nxt prv)

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E}

/-- Along every edge of `S`, no edge of `S` is crossed between two edges of `T`: the crossings with
`T` form one contiguous block of `<ₑ`. -/
def Block (P : Pattern G) (S T : E → Prop) : Prop :=
  ∀ e f g k, S e → T f → T g → S k → P.lt e f k = true → P.lt e k g = true → False

/-- A block table of two edge families: both are blocks along the edges of the other. -/
def BlockTable (P : Pattern G) (S T : E → Prop) : Prop := Block P S T ∧ Block P T S

section Side

variable (P : Pattern G) {S T : E → Prop}

omit [DecidableEq V] [DecidableEq E] in
/-- **(BT1) Side constancy.** On `e ∈ S`, two `T`-edges are on the same side of an `S`-edge `k`. -/
theorem block_side (hB : Block P S T) {e f g k : E} (he : S e) (hf : T f) (hg : T g)
    (hk : S k) (ief : G.Indep e f) (ieg : G.Indep e g) (iek : G.Indep e k) (hfk : f ≠ k)
    (hgk : g ≠ k) : P.lt e f k = P.lt e g k := by
  have key : ∀ x y, T x → T y → G.Indep e y → y ≠ k → P.lt e x k = true →
      P.lt e y k = true := by
    intro x y hx hy iey hyk h
    rcases P.lt_total e y k iey iek hyk with h' | h'
    · exact h'
    · exact (hB e x y k he hx hy hk h h').elim
  cases h1 : P.lt e f k <;> cases h2 : P.lt e g k
  · rfl
  · have := key g f hg hf ief hfk h2
    rw [h1] at this
    exact absurd this (by simp)
  · have := key f g hf hg ieg hgk h1
    rw [h2] at this
    exact absurd this (by simp)
  · rfl

omit [DecidableEq V] [DecidableEq E] in
/-- **(BT1), the other side.** -/
theorem block_side' (hB : Block P S T) {e f g k : E} (he : S e) (hf : T f) (hg : T g)
    (hk : S k) (ief : G.Indep e f) (ieg : G.Indep e g) (iek : G.Indep e k) (hfk : f ≠ k)
    (hgk : g ≠ k) : P.lt e k f = P.lt e k g := by
  rw [lt_flip P ief iek hfk, lt_flip P ieg iek hgk,
    block_side P hB he hf hg hk ief ieg iek hfk hgk]

end Side

section Transfer

variable (P : Pattern G) {a b c r r' : E} {u v : V}

/-- **(BT2) Cut transfer of the adjacent-pair law.** Two cuts on the same sides of `c` along `a` and of
 `a` along `c` give the same right side of the adjacent-pair law. -/
theorem apl_cut_transfer (hK : CondK2 P) (ha : G.hd a = u) (hb : G.tl b = u)
    (hb' : G.hd b = v) (hc : G.tl c = v) (ia : G.Indep a r) (ib : G.Indep b r)
    (ic : G.Indep c r) (ia' : G.Indep a r') (ib' : G.Indep b r') (ic' : G.Indep c r')
    (hac : a ≠ c) (h1 : P.lt a r c = P.lt a r' c) (h2 : P.lt c a r = P.lt c a r') :
    P.sgn b r * ((if P.sgn a r = P.sgn b r then beta P r b a c else 0) +
        (if P.sgn b r = P.sgn c r then beta P r b c a else 0)) =
      P.sgn b r' * ((if P.sgn a r' = P.sgn b r' then beta P r' b a c else 0) +
        (if P.sgn b r' = P.sgn c r' then beta P r' b c a else 0)) := by
  rw [← adjacent_pair_law P hK ha hb hb' hc ia ib ic hac,
    ← adjacent_pair_law P hK ha hb hb' hc ia' ib' ic' hac, h1, h2]

/-- **(BT2) on a block table.** For a directed path `a → b → c` with `a, c ∈ S` and two cuts `r, r' ∈
 T`, the right sides of the adjacent-pair law are equal. -/
theorem block_apl_transfer (hK : CondK2 P) {S T : E → Prop} (hB : Block P S T)
    (ha : G.hd a = u) (hb : G.tl b = u) (hb' : G.hd b = v) (hc : G.tl c = v)
    (sa : S a) (sc : S c) (tr : T r) (tr' : T r')
    (ia : G.Indep a r) (ib : G.Indep b r) (ic : G.Indep c r) (ia' : G.Indep a r')
    (ib' : G.Indep b r') (ic' : G.Indep c r') (hac : a ≠ c) :
    P.sgn b r * ((if P.sgn a r = P.sgn b r then beta P r b a c else 0) +
        (if P.sgn b r = P.sgn c r then beta P r b c a else 0)) =
      P.sgn b r' * ((if P.sgn a r' = P.sgn b r' then beta P r' b a c else 0) +
        (if P.sgn b r' = P.sgn c r' then beta P r' b c a else 0)) := by
  refine apl_cut_transfer P hK ha hb hb' hc ia ib ic ia' ib' ic' hac ?_ ?_
  · by_cases iac : G.Indep a c
    · exact block_side P hB sa tr tr' sc ia ia' iac (fun h => ic.1 h.symm)
        (fun h => ic'.1 h.symm)
    · have e1 : P.lt a r c = false := by
        cases h : P.lt a r c
        · rfl
        · exact absurd (P.lt_dom a r c h).2 iac
      have e2 : P.lt a r' c = false := by
        cases h : P.lt a r' c
        · rfl
        · exact absurd (P.lt_dom a r' c h).2 iac
      rw [e1, e2]
  · by_cases ica : G.Indep c a
    · exact block_side' P hB sc tr tr' sa ic ic' ica
        (fun h => ia.1 h.symm) (fun h => ia'.1 h.symm)
    · have e1 : P.lt c a r = false := by
        cases h : P.lt c a r
        · rfl
        · exact absurd (P.lt_dom c a r h).1 ica
      have e2 : P.lt c a r' = false := by
        cases h : P.lt c a r'
        · rfl
        · exact absurd (P.lt_dom c a r' h).1 ica
      rw [e1, e2]

end Transfer

section Extreme

variable (P : Pattern G) {S T : E → Prop} {a b c r : E} {u v : V}

omit [DecidableEq V] [DecidableEq E] in
/-- **(BT3) A self edge of the cut is extreme** against two cross edges. -/
theorem block_extreme (hB : Block P S T) (hr : S r) (hc : S c) (ha : T a) (hb : T b)
    (ia : G.Indep r a) (ib : G.Indep r b) (ic : G.Indep r c) (hac : a ≠ c) (hbc : b ≠ c) :
    (P.lt r c a = true ∧ P.lt r c b = true) ∨ (P.lt r a c = true ∧ P.lt r b c = true) := by
  have s := block_side P hB hr ha hb hc ia ib ic hac hbc
  rcases P.lt_total r a c ia ic hac with h | h
  · exact Or.inr ⟨h, by rw [← s]; exact h⟩
  · refine Or.inl ⟨h, ?_⟩
    have h1 : P.lt r a c = false := lt_asymm P h
    rcases P.lt_total r b c ib ic hbc with h2 | h2
    · rw [← s, h1] at h2
      exact absurd h2 (by simp)
    · exact h2

omit [DecidableEq V] [DecidableEq E] in
/-- `β` when `a` is crossed first along `r`. -/
theorem beta_a_first (hab : P.lt r a b = true) (hac : P.lt r a c = true) :
    beta P r b a c = 0 ∧ beta P r b c a = -(if P.lt r c b = true then 1 else 0) := by
  have h1 : P.lt r b a = false := lt_asymm P hab
  have h2 : P.lt r c a = false := lt_asymm P hac
  exact ⟨by simp [beta, h1, h2], by simp [beta, h2, hac]⟩

omit [DecidableEq V] [DecidableEq E] in
/-- `β` when `a` is crossed last along `r`. -/
theorem beta_a_last (hba : P.lt r b a = true) (hca : P.lt r c a = true) :
    beta P r b a c = 0 ∧ beta P r b c a = (if P.lt r b c = true then 1 else 0) := by
  have h1 : P.lt r a b = false := lt_asymm P hba
  have h2 : P.lt r a c = false := lt_asymm P hca
  exact ⟨by simp [beta, h1, h2], by simp [beta, h2, hca]⟩

/-- **(BT3) the adjacent-pair law with the self edge `c` of the cut** (`a, b` cross edges of `r`):
 closed form for every cut. -/
theorem apl_block_c (hK : CondK2 P) (hB : Block P S T) (hr : S r) (sc : S c) (ta : T a)
    (tb : T b) (ha : G.hd a = u) (hb : G.tl b = u) (hb' : G.hd b = v) (hc : G.tl c = v)
    (ia : G.Indep a r) (ib : G.Indep b r) (ic : G.Indep c r) (hac : a ≠ c) (hbc : b ≠ c) :
    (if G.Indep a c ∧ P.lt a r c = true ∧ P.lt c a r = true then P.sgn a c else 0) =
      if P.lt r c a = true then
        -(P.sgn b r * (if P.sgn a r = P.sgn b r then
          (if P.lt r a b = true then 1 else 0) else 0))
      else
        P.sgn b r * (if P.sgn a r = P.sgn b r then
          (if P.lt r b a = true then 1 else 0) else 0) := by
  rcases block_extreme P hB hr sc ta tb (indep_comm.mp ia) (indep_comm.mp ib)
      (indep_comm.mp ic) hac hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h1]
    exact apl_first P hK ha hb hb' hc ia ib ic hac h1 h2
  · simp only [lt_asymm P h1, Bool.false_eq_true, ↓reduceIte]
    exact apl_last P hK ha hb hb' hc ia ib ic hac h1 h2

/-- **(BT3) the adjacent-pair law with the self edge `a` of the cut** (`b, c` cross edges of `r`):
 closed form for every cut. -/
theorem apl_block_a (hK : CondK2 P) (hB : Block P S T) (hr : S r) (sa : S a) (tb : T b)
    (tc : T c) (ha : G.hd a = u) (hb : G.tl b = u) (hb' : G.hd b = v) (hc : G.tl c = v)
    (ia : G.Indep a r) (ib : G.Indep b r) (ic : G.Indep c r) (hab : a ≠ b) (hac : a ≠ c) :
    (if G.Indep a c ∧ P.lt a r c = true ∧ P.lt c a r = true then P.sgn a c else 0) =
      if P.lt r a b = true then
        -(P.sgn b r * (if P.sgn b r = P.sgn c r then
          (if P.lt r c b = true then 1 else 0) else 0))
      else
        P.sgn b r * (if P.sgn b r = P.sgn c r then
          (if P.lt r b c = true then 1 else 0) else 0) := by
  rw [adjacent_pair_law P hK ha hb hb' hc ia ib ic hac]
  rcases block_extreme P hB hr sa tb tc (indep_comm.mp ib) (indep_comm.mp ic)
      (indep_comm.mp ia) (Ne.symm hab) (Ne.symm hac) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h1]
    obtain ⟨e1, e2⟩ := beta_a_first P h1 h2
    rw [e1, e2]
    split_ifs <;> ring
  · simp only [lt_asymm P h1, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨e1, e2⟩ := beta_a_last P h1 h2
    rw [e1, e2]
    split_ifs <;> ring

end Extreme

section Hub

variable (P : Pattern G) {n m : ℕ} (A : GCycle G n) (B : GCycle G m) {i₀ : Fin n} {j₀ : Fin m}
  {r : E}

/-- **(BT3) at the hub-switch path `A_{i₀-2} → A_{i₀-1} → B_{j₀}`**, cut `r` an edge of `B`: on a block
 table the adjacent-pair law there has the closed form for every such cut. -/
theorem block_hub_c (hK : CondK2 P)
    (hBA : Block P (fun e => ∃ t, B.a t = e) (fun e => ∃ k, A.a k = e))
    (hA : Directed A) (hB : Directed B) (hAB : ∀ k t, A.a k ≠ B.a t) (hh : A.v i₀ = B.v j₀)
    (hr : ∃ t, B.a t = r) (ia : G.Indep (A.a (prv (prv i₀))) r)
    (ib : G.Indep (A.a (prv i₀)) r) (ic : G.Indep (B.a j₀) r) :
    (if G.Indep (A.a (prv (prv i₀))) (B.a j₀) ∧ P.lt (A.a (prv (prv i₀))) r (B.a j₀) = true ∧
        P.lt (B.a j₀) (A.a (prv (prv i₀))) r = true
      then P.sgn (A.a (prv (prv i₀))) (B.a j₀) else 0) =
      if P.lt r (B.a j₀) (A.a (prv (prv i₀))) = true then
        -(P.sgn (A.a (prv i₀)) r *
          (if P.sgn (A.a (prv (prv i₀))) r = P.sgn (A.a (prv i₀)) r then
            (if P.lt r (A.a (prv (prv i₀))) (A.a (prv i₀)) = true then 1 else 0) else 0))
      else
        P.sgn (A.a (prv i₀)) r *
          (if P.sgn (A.a (prv (prv i₀))) r = P.sgn (A.a (prv i₀)) r then
            (if P.lt r (A.a (prv i₀)) (A.a (prv (prv i₀))) = true then 1 else 0) else 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := hub_path A hA B hB hh
  exact apl_block_c P hK hBA hr ⟨j₀, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ h1 h2 h3 h4 ia ib ic (hAB _ _)
    (hAB _ _)

/-- **(BT3) at the hub-switch path `A_{i₀-1} → B_{j₀} → B_{j₀+1}`**, cut `r` an edge of `A`: on a block
 table the adjacent-pair law there has the closed form for every such cut. -/
theorem block_hub_a (hK : CondK2 P)
    (hAB' : Block P (fun e => ∃ k, A.a k = e) (fun e => ∃ t, B.a t = e))
    (hA : Directed A) (hB : Directed B) (hAB : ∀ k t, A.a k ≠ B.a t) (hh : A.v i₀ = B.v j₀)
    (hr : ∃ k, A.a k = r) (ia : G.Indep (A.a (prv i₀)) r) (ib : G.Indep (B.a j₀) r)
    (ic : G.Indep (B.a (nxt j₀)) r) :
    (if G.Indep (A.a (prv i₀)) (B.a (nxt j₀)) ∧ P.lt (A.a (prv i₀)) r (B.a (nxt j₀)) = true ∧
        P.lt (B.a (nxt j₀)) (A.a (prv i₀)) r = true
      then P.sgn (A.a (prv i₀)) (B.a (nxt j₀)) else 0) =
      if P.lt r (A.a (prv i₀)) (B.a j₀) = true then
        -(P.sgn (B.a j₀) r * (if P.sgn (B.a j₀) r = P.sgn (B.a (nxt j₀)) r then
          (if P.lt r (B.a (nxt j₀)) (B.a j₀) = true then 1 else 0) else 0))
      else
        P.sgn (B.a j₀) r * (if P.sgn (B.a j₀) r = P.sgn (B.a (nxt j₀)) r then
          (if P.lt r (B.a j₀) (B.a (nxt j₀)) = true then 1 else 0) else 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := hub_path' A hA B hB hh
  exact apl_block_a P hK hAB' hr ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ h1 h2 h3 h4 ia ib ic (hAB _ _)
    (hAB _ _)

end Hub

end ConwayThrackle.Gen
