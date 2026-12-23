import ConwayThrackle.GenRegime
import ConwayThrackle.GenDoubleK

set_option autoImplicit false

/-!
* `indep_phi`: an independent pair of the figure-eight is independent on `C_{m+n}`.
* `pinch`: the pattern, for every `m, n ≥ 3` and every pattern `P` on `C_{m+n}`.
* `heptagram`: the crossing pattern of the straight-line star `{7/3}` (`sgn(e_k, e_{k+d}) = -1` for
  `d ∈ {2, 4}`, `+1` for `d ∈ {3, 5}`; along `e_k` the order `e_{k+4}, e_{k+2}, e_{k+5}, e_{k+3}`),
  a fixed certificate; `heptagram_condK` and `dbl_heptagram_condK` check (K) of it and of its Conway
  double on `C₁₄`.
-/

namespace ConwayThrackle.Glue

open ConwayThrackle.RankParity (nxt nxt_val)

variable {m n : ℕ}

/-- The edge of `C_{m+n}` of an edge of `A ∨ B`: `A_i ↦ e_i`, `B_j ↦ e_{m+j}`. -/
def phi : Fin m ⊕ Fin n → Fin (m + n)
  | .inl i => ⟨i.val, by omega⟩
  | .inr j => ⟨m + j.val, by omega⟩

theorem phi_injective : Function.Injective (phi (m := m) (n := n)) := by
  rintro (i | j) (i' | j') h <;> simp only [phi, Fin.mk.injEq] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · exact absurd h (by have := i.isLt; omega)
  · exact absurd h (by have := i'.isLt; omega)
  · exact congrArg Sum.inr (Fin.ext (by omega))

/-- An independent pair of the figure-eight is an independent pair of `C_{m+n}`. -/
theorem indep_phi {hm : 3 ≤ m} {hn : 3 ≤ n} {a b : Fin m ⊕ Fin n}
    (h : (eight hm hn).Indep a b) : RankParity.Indep (phi a) (phi b) := by
  rw [Double.indep_val]
  rcases a with i | j <;> rcases b with i' | j'
  · have h' := (indep_ll i i').mp h
    rw [Double.indep_val] at h'
    have := i.isLt
    have := i'.isLt
    simp only [phi]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · have h' := (indep_lr i j').mp h
    simp only [CrossI, AtHub, nxt_zero_iff] at h'
    have := i.isLt
    have := j'.isLt
    simp only [phi]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · have h' := (indep_rl j i').mp h
    simp only [CrossI, AtHub, nxt_zero_iff] at h'
    have := j.isLt
    have := i'.isLt
    simp only [phi]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · have h' := (indep_rr j j').mp h
    rw [Double.indep_val] at h'
    have := j.isLt
    have := j'.isLt
    simp only [phi]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

def pinch (hm : 3 ≤ m) (hn : 3 ≤ n) (P : RankParity.Pattern (m + n)) :
    Gen.Pattern (eight hm hn) where
  sgn a b := P.sgn (phi a) (phi b)
  lt e f g := P.lt (phi e) (phi f) (phi g) && decide ((eight hm hn).Indep e f) &&
    decide ((eight hm hn).Indep e g)
  rot := grot (by omega)
  sgn_unit a b h := P.sgn_unit _ _ (indep_phi h)
  sgn_anti a b h := P.sgn_anti _ _ (indep_phi h)
  lt_dom e f g h := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.2, h.2⟩
  lt_irrefl e f := by simp [P.lt_irrefl]
  lt_trans e f g k h1 h2 := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
    exact ⟨⟨P.lt_trans _ _ _ _ h1.1.1 h2.1.1, h1.1.2⟩, h2.2⟩
  lt_total e f g hf hg hfg := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rcases P.lt_total (phi e) (phi f) (phi g) (indep_phi hf) (indep_phi hg)
      (phi_injective.ne hfg) with h | h
    · exact Or.inl ⟨⟨h, hf⟩, hg⟩
    · exact Or.inr ⟨⟨h, hg⟩, hf⟩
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

/-- **The hub rotation of `pinch` is `ρ₀`** (the reading of `glue_rot_rho0`). -/
theorem pinch_rot_rho0 (hm : 3 ≤ m) (hn : 3 ≤ n) (P : RankParity.Pattern (m + n)) :
    (pinch hm hn P).rot (.inl ⟨0, by omega⟩) (.inl ⟨m - 1, by omega⟩) (.inr ⟨n - 1, by omega⟩)
        (.inl ⟨0, by omega⟩) = false ∧
      (pinch hm hn P).rot (.inl ⟨0, by omega⟩) (.inl ⟨m - 1, by omega⟩) (.inr ⟨0, by omega⟩)
        (.inl ⟨0, by omega⟩) = false := by
  simp only [pinch, grot, pos, nxt_zero_iff, Cyc, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor <;> right <;> split_ifs <;> omega

end ConwayThrackle.Glue

namespace ConwayThrackle.RankParity

/-- The place of `e_{k+d}` along `e_k` in the straight-line heptagram `{7/3}`: `d = 4, 2, 5, 3` in
this order; `4` for the adjacent offsets. -/
def heptPlace (d : Fin 7) : ℕ :=
  if d = 4 then 0 else if d = 2 then 1 else if d = 5 then 2 else if d = 3 then 3 else 4

/-- The crossing pattern of the straight-line heptagram `{7/3}` (vertex `vₖ` at the vertex
`3k mod 7` of a regular heptagon): `sgn(e_k, e_{k+d}) = -1` for `d ∈ {2, 4}`, `+1` for `d ∈ {3, 5}`,
and along `e_k` the order `e_{k+4}, e_{k+2}, e_{k+5}, e_{k+3}`. Read off the drawing (crossing
parameters and sides, in the convention of `pentagram`); a fixed certificate. -/
def heptagram : Pattern 7 where
  sgn e f := if f = e + 2 ∨ f = e + 4 then -1 else if f = e + 3 ∨ f = e + 5 then 1 else 0
  lt e f g := decide (heptPlace (f - e) < heptPlace (g - e) ∧ heptPlace (g - e) < 4)
  sgn_unit := by decide
  sgn_anti := by decide
  lt_dom := by decide
  lt_irrefl := by decide
  lt_trans := by decide
  lt_total := by decide

end ConwayThrackle.RankParity

namespace ConwayThrackle.Double

open ConwayThrackle.RankParity

/-- **The heptagram satisfies (K)** on `C₇`: `decide` checks the `7³` instances of `condK2_cycle`
for this one fixed pattern (a fixed certificate, not a family). -/
theorem heptagram_condK : CondK heptagram :=
  (Gen.condK_ofN1 (hn := by norm_num) _).mp
    ⟨Gen.condK1_cycle _, condK2_cycle (by norm_num) _ (by decide)⟩

/-- **The doubled heptagram satisfies (K)** on `C₁₄`: `decide` checks the `14³` instances of
`condK2_cycle` for this one fixed pattern (a fixed certificate, not a family). -/
theorem dbl_heptagram_condK :
    CondK (dbl (k := 7) (by norm_num) (by norm_num) heptagram) :=
  (Gen.condK_ofN1 (hn := by norm_num) _).mp
    ⟨Gen.condK1_cycle _, condK2_cycle (by norm_num) _ (by decide)⟩

end ConwayThrackle.Double

namespace ConwayThrackle.Glue

open ConwayThrackle.RankParity

def pinchHept : Gen.Pattern (eight (m := 6) (n := 8) (by norm_num) (by norm_num)) :=
  pinch (by norm_num) (by norm_num) (Double.dbl (k := 7) (by norm_num) (by norm_num) heptagram)

theorem pinchHept_not_condK2 : ¬ Gen.CondK2 pinchHept := by
  intro h
  have k := h (.inl 0) (.inl 2) (.inl 5) (by decide) (by decide) (by decide) (by decide)
    (by decide) (.inl 1) (.inl 2) (.inl 4) (.inl 5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert k
  decide

/-- It changes two ingredients. The leg of `A₅` at `a₅` meets every edge (`A₅` is adjacent to the cut
 edge `A₀`), so the term of `(A₁, A₅)` becomes `sgn(e₁, e₅) = -1` where it was `0` (`e₁` comes after
 `e₀` along `e₅`). The end of `A₅` moves from the right side to the corner `x`; both lie inside the
 arc from `E(A₁, a₂)` (corner `y`) to `E(A₂, a₂)` (left side), so the right-hand side does not
 change. The transfer equation `ΔLHS = ΔRHS` reads `-1 = 0`. One fixed instance of two fixed
 patterns, by `decide`. -/
theorem pinchHept_te :
    let G8 := eight (m := 6) (n := 8) (by norm_num) (by norm_num)
    let Q := pinchHept
    let P := Double.dbl (k := 7) (by norm_num) (by norm_num) heptagram
    Gen.term Q (.inl 0) (.inl 2) (.inl 5) (.inl 1) (.inl 5)
        (Gen.epsIn G8 (.inl 1) (.inl 2)) (Gen.epsOut G8 (.inl 5) (.inl 5)) = -1 ∧
      RankParity.term P 0 2 5 1 5 (epsIn (n := 2 * 7) 1 2) (epsOut (n := 2 * 7) 5 5) = 0 ∧
      Gen.term Q (.inl 0) (.inl 2) (.inl 5) (.inl 1) (.inl 4)
        (Gen.epsIn G8 (.inl 1) (.inl 2)) (Gen.epsIn G8 (.inl 4) (.inl 5)) =
        RankParity.term P 0 2 5 1 4 (epsIn (n := 2 * 7) 1 2) (epsIn (n := 2 * 7) 4 5) ∧
      Gen.term Q (.inl 0) (.inl 2) (.inl 5) (.inl 2) (.inl 4)
        (Gen.epsOut G8 (.inl 2) (.inl 2)) (Gen.epsIn G8 (.inl 4) (.inl 5)) =
        RankParity.term P 0 2 5 2 4 (epsOut (n := 2 * 7) 2 2) (epsIn (n := 2 * 7) 4 5) ∧
      Gen.term Q (.inl 0) (.inl 2) (.inl 5) (.inl 2) (.inl 5)
        (Gen.epsOut G8 (.inl 2) (.inl 2)) (Gen.epsOut G8 (.inl 5) (.inl 5)) =
        RankParity.term P 0 2 5 2 5 (epsOut (n := 2 * 7) 2 2) (epsOut (n := 2 * 7) 5 5) ∧
      Gen.legEnd Q (.inl 0) (.inl 5) (.inl 5) = .cornerX (.inl 5) ∧
      RankParity.legEnd P 0 5 5 = .right 5 ∧
      Gen.between Q (.inl 0) (.cornerX (.inl 5)) (Gen.legEnd Q (.inl 0) (.inl 1) (.inl 2))
        (Gen.legEnd Q (.inl 0) (.inl 2) (.inl 2)) = true ∧
      RankParity.between P 0 (.right 5) (RankParity.legEnd P 0 1 2)
        (RankParity.legEnd P 0 2 2) = true ∧
      Double.K2R P 0 2 5 := by
  intro G8 Q P
  refine ⟨by decide, by decide, by decide, by decide, by decide, rfl, rfl, by decide, by decide, ?_⟩
  unfold Double.K2R
  decide

theorem pinchHept_not_condK : ¬ Gen.CondK pinchHept := fun h => pinchHept_not_condK2 h.2

end ConwayThrackle.Glue
