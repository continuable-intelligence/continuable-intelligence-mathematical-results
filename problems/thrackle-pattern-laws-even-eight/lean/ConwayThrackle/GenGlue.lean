import ConwayThrackle.GenCrossLast
import ConwayThrackle.GenDoubleSanity

set_option autoImplicit false

/-!
# Two cycle patterns glued at a hub

The figure-eight `A ∨ B` of the cycles `A = C_m` and `B = C_n` (`m, n ≥ 3`) with the hub `h`:
vertices and edges are `Fin m ⊕ Fin n`; the edge `inl i` is `A_i : a_i → a_{i+1}` with `a_i = inl
i`, the edge `inr j` is `B_j : b_j → b_{j+1}` with `b_j = inr j` for `j ≠ 0` and `b_0 = a_0 = h =
inl 0` (the vertex `inr 0` carries no edge).

`glue_not_condK`: for all `m ≥ 3`, `n ≥ 4` and all cycle patterns `PA`, `PB` the glued pattern
violates (K2), at the cut edge `A_1` and the vertices `b_1, b_3`
(`Gen.not_condK2_of_cross_last_neg`). The first instance `dbl pentagram ∨ dbl pentagram` on `C₁₀ ∨
C₁₀` is the case `glue_dbl_pentagram_not_condK` (no `decide`).
-/

namespace ConwayThrackle.Glue

open ConwayThrackle.RankParity (nxt nxt_val)

variable {m n : ℕ}

/-- The edge with index `i` of a cycle `C_k` is at the vertex `0`. -/
def AtHub {k : ℕ} (i : Fin k) : Prop := i.val = 0 ∨ (nxt i).val = 0

instance {k : ℕ} (i : Fin k) : Decidable (AtHub i) := by unfold AtHub; infer_instance

/-- The cross pair `(A_i, B_j)` is independent: not both edges at the hub. -/
def CrossI (i : Fin m) (j : Fin n) : Prop := ¬ (AtHub i ∧ AtHub j)

instance (i : Fin m) (j : Fin n) : Decidable (CrossI i j) := by unfold CrossI; infer_instance

/-- The vertex `b_j` of `B`: the hub `inl 0` for `j = 0`, `inr j` otherwise. -/
def vB (hm : 0 < m) (j : Fin n) : Fin m ⊕ Fin n := if j.val = 0 then .inl ⟨0, hm⟩ else .inr j

theorem vB_injective (hm : 0 < m) : Function.Injective (vB (n := n) hm) := by
  intro j j' h
  unfold vB at h
  split_ifs at h with h1 h2 h2 <;>
    first
    | exact Fin.ext (h1.trans h2.symm)
    | exact (Sum.inl_ne_inr h).elim
    | exact (Sum.inr_ne_inl h).elim
    | exact Sum.inr.inj h

theorem inl_eq_vB (hm : 0 < m) (x : Fin m) (j : Fin n) :
    (Sum.inl x : Fin m ⊕ Fin n) = vB hm j ↔ x.val = 0 ∧ j.val = 0 := by
  by_cases h1 : j.val = 0 <;> simp [vB, h1, Fin.ext_iff]

theorem inr_eq_vB (hm : 0 < m) (y j : Fin n) :
    (Sum.inr y : Fin m ⊕ Fin n) = vB hm j ↔ j.val ≠ 0 ∧ y = j := by
  by_cases h1 : j.val = 0 <;> simp [vB, h1]

theorem vB_of_ne (hm : 0 < m) {j : Fin n} (h : j.val ≠ 0) : vB hm j = .inr j := by
  simp [vB, h]

/-- The tail of an edge of `A ∨ B`. -/
def tlE (hm : 0 < m) : Fin m ⊕ Fin n → Fin m ⊕ Fin n
  | .inl i => .inl i
  | .inr j => vB hm j

/-- The head of an edge of `A ∨ B`. -/
def hdE (hm : 0 < m) : Fin m ⊕ Fin n → Fin m ⊕ Fin n
  | .inl i => .inl (nxt i)
  | .inr j => vB hm (nxt j)

theorem nxt_ne_zero_of_zero {k : ℕ} (hk : 2 ≤ k) {j : Fin k} (h : j.val = 0) : (nxt j).val ≠ 0 := by
  rw [nxt_val]
  split_ifs <;> omega

/-- The figure-eight `C_m ∨ C_n` as a graph with directed edges. -/
def eight (hm : 3 ≤ m) (hn : 3 ≤ n) : Gen.DGraph (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) where
  tl := tlE (by omega)
  hd := hdE (by omega)
  tl_ne_hd := by
    rintro (i | j) h
    · exact Gen.nxt_ne_self (by omega) i (Sum.inl.inj h).symm
    · exact Gen.nxt_ne_self (by omega) j (vB_injective _ h).symm
  simple := by
    rintro (i | j) (i' | j') h <;> simp only [tlE, hdE, Sum.inl.injEq] at h
    · rcases h with ⟨h, -⟩ | ⟨h1, h2⟩
      · rw [h]
      · exact absurd (h1 ▸ h2) (Gen.nxt_nxt_ne hm i')
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd ((inl_eq_vB _ _ _).mp h2).2
          (nxt_ne_zero_of_zero (by omega) ((inl_eq_vB _ _ _).mp h1).2)
      · exact absurd ((inl_eq_vB _ _ _).mp h1).2
          (nxt_ne_zero_of_zero (by omega) ((inl_eq_vB _ _ _).mp h2).2)
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd ((inl_eq_vB _ _ _).mp h2.symm).2
          (nxt_ne_zero_of_zero (by omega) ((inl_eq_vB _ _ _).mp h1.symm).2)
      · exact absurd ((inl_eq_vB _ _ _).mp h2.symm).2
          (nxt_ne_zero_of_zero (by omega) ((inl_eq_vB _ _ _).mp h1.symm).2)
    · rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · rw [vB_injective _ h1]
      · have := vB_injective _ h1
        have h3 := vB_injective _ h2
        subst this
        exact absurd h3 (Gen.nxt_nxt_ne hn j')

section Lemmas

variable {hm : 3 ≤ m} {hn : 3 ≤ n}

theorem indep_ll (i j : Fin m) :
    (eight hm hn).Indep (.inl i) (.inl j) ↔ RankParity.Indep i j := by
  simp [Gen.DGraph.Indep, RankParity.Indep, eight, tlE, hdE, RankParity.tl, RankParity.hd]

theorem indep_rr (i j : Fin n) :
    (eight hm hn).Indep (.inr i) (.inr j) ↔ RankParity.Indep i j := by
  simp [Gen.DGraph.Indep, RankParity.Indep, eight, tlE, hdE, RankParity.tl, RankParity.hd,
    (vB_injective (n := n) (show 0 < m by omega)).ne_iff]

theorem indep_lr (i : Fin m) (j : Fin n) :
    (eight hm hn).Indep (.inl i) (.inr j) ↔ CrossI i j := by
  simp only [Gen.DGraph.Indep, eight, tlE, hdE, ne_eq, reduceCtorEq, not_false_eq_true,
    inl_eq_vB, CrossI, AtHub, true_and]
  tauto

theorem indep_rl (j : Fin n) (i : Fin m) :
    (eight hm hn).Indep (.inr j) (.inl i) ↔ CrossI i j :=
  Gen.indep_comm.trans (indep_lr i j)

/-- The signs of the glued pattern. -/
def gsgn (PA : RankParity.Pattern m) (PB : RankParity.Pattern n) :
    Fin m ⊕ Fin n → Fin m ⊕ Fin n → ℤ
  | .inl i, .inl j => PA.sgn i j
  | .inr i, .inr j => PB.sgn i j
  | .inl _, .inr _ => 1
  | .inr _, .inl _ => -1

/-- The orders of the glued pattern: on every edge the self crossings first (in the order of its
cycle's pattern), then the cross crossings in index order. -/
def glt (PA : RankParity.Pattern m) (PB : RankParity.Pattern n) :
    Fin m ⊕ Fin n → Fin m ⊕ Fin n → Fin m ⊕ Fin n → Bool
  | .inl i, .inl a, .inl b => PA.lt i a b
  | .inl i, .inl a, .inr b => decide (RankParity.Indep i a) && decide (CrossI i b)
  | .inl _, .inr _, .inl _ => false
  | .inl i, .inr a, .inr b => decide (CrossI i a) && decide (CrossI i b) && decide (a < b)
  | .inr j, .inr a, .inr b => PB.lt j a b
  | .inr j, .inr a, .inl b => decide (RankParity.Indep j a) && decide (CrossI b j)
  | .inr _, .inl _, .inr _ => false
  | .inr j, .inl a, .inl b => decide (CrossI a j) && decide (CrossI b j) && decide (a < b)

/-- The place of a hub edge in the rotation `(A_{m-1}, A_0, B_{n-1}, B_0)` at the hub; `4` for
an edge off the hub. -/
def pos : Fin m ⊕ Fin n → ℕ
  | .inl i => if (nxt i).val = 0 then 0 else if i.val = 0 then 1 else 4
  | .inr j => if (nxt j).val = 0 then 2 else if j.val = 0 then 3 else 4

/-- `x, y, z` in this cyclic order. -/
def Cyc (x y z : ℕ) : Prop := (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y)

instance (x y z : ℕ) : Decidable (Cyc x y z) := by unfold Cyc; infer_instance

/-- The rotation of the glued pattern: empty off the hub, `(A_{m-1}, A_0, B_{n-1}, B_0)` at it. -/
def grot (hm : 0 < m) (u : Fin m ⊕ Fin n) (a b c : Fin m ⊕ Fin n) : Bool :=
  decide (u = .inl ⟨0, hm⟩) &&
    decide (pos a < 4 ∧ pos b < 4 ∧ pos c < 4 ∧ Cyc (pos a) (pos b) (pos c))

theorem inc_hub (e : Fin m ⊕ Fin n) :
    (eight hm hn).Incident e (.inl ⟨0, by omega⟩) ↔ pos e < 4 := by
  rcases e with i | j
  · simp only [Gen.DGraph.Incident, eight, tlE, hdE, Sum.inl.injEq, Fin.ext_iff, pos]
    split_ifs <;> omega
  · simp only [Gen.DGraph.Incident, eight, tlE, hdE, inl_eq_vB, pos, true_and]
    split_ifs <;> omega

theorem nxt_zero_iff {k : ℕ} (i : Fin k) : (nxt i).val = 0 ↔ i.val + 1 = k := by
  rw [nxt_val]
  by_cases h : i.val + 1 = k <;> simp [h]

theorem pos_inj {a b : Fin m ⊕ Fin n} (ha : pos a < 4) (h : pos a = pos b) : a = b := by
  rcases a with i | j <;> rcases b with i' | j' <;>
    simp only [pos, nxt_zero_iff, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff,
      reduceCtorEq] at ha h ⊢ <;>
    split_ifs at ha h <;> omega

theorem inc_ll (i x : Fin m) : (eight hm hn).Incident (.inl i) (.inl x) ↔ x = i ∨ x = nxt i := by
  simp [Gen.DGraph.Incident, eight, tlE, hdE]

theorem inc_rl (j : Fin n) (x : Fin m) :
    (eight hm hn).Incident (.inr j) (.inl x) ↔ x.val = 0 ∧ (j.val = 0 ∨ (nxt j).val = 0) := by
  simp only [Gen.DGraph.Incident, eight, tlE, hdE, inl_eq_vB]
  tauto

theorem inc_lr (i : Fin m) (y : Fin n) : ¬ (eight hm hn).Incident (.inl i) (.inr y) := by
  simp [Gen.DGraph.Incident, eight, tlE, hdE]

theorem inc_rr (j y : Fin n) :
    (eight hm hn).Incident (.inr j) (.inr y) ↔
      (j.val ≠ 0 ∧ y = j) ∨ ((nxt j).val ≠ 0 ∧ y = nxt j) := by
  simp only [Gen.DGraph.Incident, eight, tlE, hdE, inr_eq_vB]

/-- Off the hub a vertex carries at most two edges. -/
theorem at_most_two {u : Fin m ⊕ Fin n} (hu : u ≠ .inl ⟨0, by omega⟩) {a b c : Fin m ⊕ Fin n}
    (ha : (eight hm hn).Incident a u) (hb : (eight hm hn).Incident b u)
    (hc : (eight hm hn).Incident c u) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : False := by
  rcases u with x | y
  · have hx : x.val ≠ 0 := fun h => hu (congrArg Sum.inl (Fin.ext h))
    rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂ <;> rcases c with i₃ | j₃ <;>
      simp only [inc_ll, inc_rl, Fin.ext_iff, nxt_val, ne_eq, Sum.inl.injEq,
        reduceCtorEq] at ha hb hc hab hbc hac <;>
      split_ifs at ha hb hc <;> omega
  · rcases a with i₁ | j₁
    · exact inc_lr i₁ y ha
    rcases b with i₂ | j₂
    · exact inc_lr i₂ y hb
    rcases c with i₃ | j₃
    · exact inc_lr i₃ y hc
    simp only [inc_rr, Fin.ext_iff, nxt_val, ne_eq, Sum.inr.injEq] at ha hb hc hab hbc hac
    split_ifs at ha hb hc <;> omega

end Lemmas

def glue (hm : 3 ≤ m) (hn : 3 ≤ n) (PA : RankParity.Pattern m) (PB : RankParity.Pattern n) :
    Gen.Pattern (eight hm hn) where
  sgn := gsgn PA PB
  lt := glt PA PB
  rot := grot (by omega)
  sgn_unit := by
    rintro (i | j) (i' | j') h
    · exact PA.sgn_unit i i' ((indep_ll i i').mp h)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact PB.sgn_unit j j' ((indep_rr j j').mp h)
  sgn_anti := by
    rintro (i | j) (i' | j') h
    · exact PA.sgn_anti i i' ((indep_ll i i').mp h)
    · rfl
    · simp [gsgn]
    · exact PB.sgn_anti j j' ((indep_rr j j').mp h)
  lt_dom := by
    rintro (i | j) (a | a) (b | b) h <;>
      simp only [glt, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    · exact ⟨(indep_ll i a).mpr (PA.lt_dom i a b h).1, (indep_ll i b).mpr (PA.lt_dom i a b h).2⟩
    · exact ⟨(indep_ll i a).mpr h.1, (indep_lr i b).mpr h.2⟩
    · exact ⟨(indep_lr i a).mpr h.1.1, (indep_lr i b).mpr h.1.2⟩
    · exact ⟨(indep_rl j a).mpr h.1.1, (indep_rl j b).mpr h.1.2⟩
    · exact ⟨(indep_rr j a).mpr h.1, (indep_rl j b).mpr h.2⟩
    · exact ⟨(indep_rr j a).mpr (PB.lt_dom j a b h).1, (indep_rr j b).mpr (PB.lt_dom j a b h).2⟩
  lt_irrefl := by
    rintro (i | j) (a | a) <;> simp [glt, PA.lt_irrefl, PB.lt_irrefl]
  lt_trans := by
    rintro (i | j) (a | a) (b | b) (c | c) h1 h2 <;>
      simp only [glt, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h1 h2 ⊢ <;>
      first
      | exact PA.lt_trans _ _ _ _ h1 h2
      | exact PB.lt_trans _ _ _ _ h1 h2
      | exact ⟨(PA.lt_dom _ _ _ h1).1, h2.2⟩
      | exact ⟨(PB.lt_dom _ _ _ h1).1, h2.2⟩
      | exact ⟨h1.1, h2.1.2⟩
      | exact ⟨⟨h1.1.1, h2.1.2⟩, h1.2.trans h2.2⟩
  lt_total := by
    rintro (i | j) (a | a) (b | b) hf hg hne
    · exact PA.lt_total i a b ((indep_ll i a).mp hf) ((indep_ll i b).mp hg)
        (fun h => hne (congrArg Sum.inl h))
    · left
      simp only [glt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(indep_ll i a).mp hf, (indep_lr i b).mp hg⟩
    · right
      simp only [glt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(indep_ll i b).mp hg, (indep_lr i a).mp hf⟩
    · rcases lt_or_gt_of_ne (fun h => hne (congrArg Sum.inr h)) with h | h
      · left
        simp only [glt, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨(indep_lr i a).mp hf, (indep_lr i b).mp hg⟩, h⟩
      · right
        simp only [glt, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨(indep_lr i b).mp hg, (indep_lr i a).mp hf⟩, h⟩
    · rcases lt_or_gt_of_ne (fun h => hne (congrArg Sum.inl h)) with h | h
      · left
        simp only [glt, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨(indep_rl j a).mp hf, (indep_rl j b).mp hg⟩, h⟩
      · right
        simp only [glt, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨(indep_rl j b).mp hg, (indep_rl j a).mp hf⟩, h⟩
    · right
      simp only [glt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(indep_rr j b).mp hg, (indep_rl j a).mp hf⟩
    · left
      simp only [glt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(indep_rr j a).mp hf, (indep_rl j b).mp hg⟩
    · exact PB.lt_total j a b ((indep_rr j a).mp hf) ((indep_rr j b).mp hg)
        (fun h => hne (congrArg Sum.inr h))
  rot_dom := by
    intro u a b c h
    simp only [grot, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, ha, hb, hc, hcyc⟩ := h
    unfold Cyc at hcyc
    refine ⟨(inc_hub a).mpr ha, (inc_hub b).mpr hb, (inc_hub c).mpr hc, ?_, ?_, ?_⟩ <;>
      rintro rfl <;> omega
  rot_cyc := by
    intro u a b c h
    simp only [grot, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨hu, ha, hb, hc, hcyc⟩ := h
    unfold Cyc at hcyc ⊢
    exact ⟨hu, hb, hc, ha, by omega⟩
  rot_asymm := by
    intro u a b c h
    simp only [grot, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, -, -, -, hcyc⟩ := h
    simp only [grot, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    right
    rintro ⟨-, -, -, h'⟩
    unfold Cyc at hcyc h'
    omega
  rot_trans := by
    intro u a b c d h1 h2
    simp only [grot, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
    obtain ⟨hu, ha, hb, hc, hc1⟩ := h1
    obtain ⟨-, -, -, hd, hc2⟩ := h2
    unfold Cyc at hc1 hc2 ⊢
    exact ⟨hu, ha, hb, hd, by omega⟩
  rot_total := by
    intro u a b c ha hb hc hab hbc hac
    by_cases hu : u = .inl ⟨0, by omega⟩
    · subst hu
      have pa := (inc_hub a).mp ha
      have pb := (inc_hub b).mp hb
      have pc := (inc_hub c).mp hc
      have nab : pos a ≠ pos b := fun h => hab (pos_inj pa h)
      have nbc : pos b ≠ pos c := fun h => hbc (pos_inj pb h)
      have nac : pos a ≠ pos c := fun h => hac (pos_inj pa h)
      simp only [grot, Bool.and_eq_true, decide_eq_true_eq, true_and]
      unfold Cyc
      omega
    · exact (at_most_two hu ha hb hc hab hbc hac).elim

/-- **The hub rotation of `glue` is `ρ₀`**: neither hub edge of `B` lies on the arc of the rotation
from `A_{m-1}` to `A_0` (the reading of `Gen.figureEight_law`). -/
theorem glue_rot_rho0 (hm : 3 ≤ m) (hn : 3 ≤ n) (PA : RankParity.Pattern m)
    (PB : RankParity.Pattern n) :
    (glue hm hn PA PB).rot (.inl ⟨0, by omega⟩) (.inl ⟨m - 1, by omega⟩) (.inr ⟨n - 1, by omega⟩)
        (.inl ⟨0, by omega⟩) = false ∧
      (glue hm hn PA PB).rot (.inl ⟨0, by omega⟩) (.inl ⟨m - 1, by omega⟩) (.inr ⟨0, by omega⟩)
        (.inl ⟨0, by omega⟩) = false := by
  simp only [glue, grot, pos, nxt_zero_iff, Cyc, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor <;> right <;> split_ifs <;> omega

/-- **The glue rule violates (K2)** at the cut edge `A_1`, the vertices `b_1, b_3`, the edges `B_0,
 B_1` at `b_1` and `B_2, B_3` at `b_3` (all four cross `A_1` with sign `-1`, are crossed by `A_1`
 after their own crossings, and `A_1` meets them in index order). -/
theorem not_condK2_glue (hm : 3 ≤ m) (hn : 3 ≤ n) (PA : RankParity.Pattern m)
    (PB : RankParity.Pattern n) (i₁ : Fin m) (j₀ j₁ j₂ j₃ : Fin n) (hi : i₁.val = 1)
    (h0 : j₀.val = 0) (h1 : j₁.val = 1) (h2 : j₂.val = 2) (h3 : j₃.val = 3) :
    ¬ Gen.CondK2 (glue hm hn PA PB) := by
  have l3 := j₃.isLt
  have hA : ¬ AtHub i₁ := by
    unfold AtHub
    rw [nxt_zero_iff]
    omega
  have hcr : ∀ j : Fin n, CrossI i₁ j := fun j h => hA h.1
  have n01 : nxt j₀ = j₁ := Fin.ext (by rw [nxt_val]; split_ifs <;> omega)
  have n23 : nxt j₂ = j₃ := Fin.ext (by rw [nxt_val]; split_ifs <;> omega)
  have key : ∀ j a : Fin n, (eight hm hn).Indep (.inr j) (.inr a) →
      glt PA PB (.inr j) (.inr a) (.inl i₁) = true := by
    intro j a h
    simp only [glt, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(indep_rr j a).mp h, hcr j⟩
  refine Gen.not_condK2_of_cross_last_neg (glue hm hn PA PB) (r := .inl i₁) (z := .inr j₁)
    (w := .inr j₃) (e₁ := .inr j₀) (e₂ := .inr j₁) (f₁ := .inr j₂) (f₂ := .inr j₃) ?_ ?_ ?_ ?_ ?_
    ((indep_rl _ _).mpr (hcr _)) ((indep_rl _ _).mpr (hcr _)) ((indep_rl _ _).mpr (hcr _))
    ((indep_rl _ _).mpr (hcr _)) rfl rfl rfl rfl ?_ ?_ ?_
  · intro h
    have := congrArg Fin.val (Sum.inr.inj h)
    omega
  · change vB _ (nxt j₀) = _
    rw [n01]
    exact vB_of_ne _ (by omega)
  · exact vB_of_ne _ (by omega)
  · change vB _ (nxt j₂) = _
    rw [n23]
    exact vB_of_ne _ (by omega)
  · exact vB_of_ne _ (by omega)
  · rintro e g (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) h <;> exact key _ _ h
  · change glt PA PB (.inl i₁) (.inr j₀) (.inr j₂) = glt PA PB (.inl i₁) (.inr j₁) (.inr j₃)
    have a : j₀ < j₂ := by rw [Fin.lt_def]; omega
    have b : j₁ < j₃ := by rw [Fin.lt_def]; omega
    simp only [glt, decide_eq_true (hcr _), decide_eq_true a, decide_eq_true b, Bool.and_self]
  · exact (indep_rr j₁ j₃).mpr ((Double.indep_val j₁ j₃).mpr
      ⟨by omega, by omega, by omega, by omega, by omega⟩)

/-- **The glue rule fails for all lengths**: for every `m ≥ 3`, `n ≥ 4` and all cycle patterns `PA`,
 `PB` the glued pattern does not satisfy (K). -/
theorem glue_not_condK (hm : 3 ≤ m) (hn : 4 ≤ n) (PA : RankParity.Pattern m)
    (PB : RankParity.Pattern n) : ¬ Gen.CondK (glue hm (by omega) PA PB) :=
  fun hK => not_condK2_glue hm _ PA PB ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    ⟨3, by omega⟩ rfl rfl rfl rfl rfl hK.2

/-- **The first instance** `dbl pentagram ∨ dbl pentagram` on `C₁₀ ∨ C₁₀` (`n = 19` vertices with an
 edge, `20` edges): the glued pattern of the glue rule does not satisfy (K). Both cycle patterns
 satisfy (K) (`Double.dbl_pentagram_condK`). -/
theorem glue_dbl_pentagram_not_condK :
    ¬ Gen.CondK (glue (m := 2 * 5) (n := 2 * 5) (by norm_num) (by norm_num)
      (Double.dbl (k := 5) (by norm_num) (by norm_num) RankParity.pentagram)
      (Double.dbl (k := 5) (by norm_num) (by norm_num) RankParity.pentagram)) :=
  glue_not_condK (by norm_num) (by norm_num) _ _

end ConwayThrackle.Glue
