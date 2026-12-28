import ConwayThrackle.EightCupGaps

set_option autoImplicit false

/-!
# The same-side cup laws of a B-cut, as a law on the order of the A-edges along the cut

Cut the figure-eight `C₁₀ ∨ C₁₀` along a B-edge `B_s` off the hub and read the A-cycle
through the swap of the cycles, as in `EightCupGaps`.

* **β in closed form** (`beta_closed`, `beta_sub_eq_zero_iff`). On any graph, for `x ≠ w`
  independent of `r`, `β(r; x, y, w)` is the direction of `(x, w)` along `r` times the
  indicator that `y` lies strictly between them. So `β(r; x, y, w) = β(r; x, y', w)` exactly
  when `y` and `y'` lie on one side of the chord `{x, w}`: the two chords do not interleave.
* **The same-side pairs** (`sameCut_six`). The cut `B_s` changes sign at `a₁, a₂, a₄, a₇, a₈, a₉`;
  the cups at `a₁, a₄, a₈` end on one side, those at `a₂, a₇, a₉` on the other; the pairs of
  change vertices with four different edges on one side are `{1,4}, {1,8}, {4,8}, {2,7}, {2,9},
  {7,9}`.
* **The same-side law in the gaps** (`cupA_same`, `cupGap_same`). At a same-side pair the cup
  law (`cupCross_all`, first branch) reads `ε · cupGap g v w = σ_v · D(s; v, w)`, with `g` the
  gaps of the cut, `σ_v` the cut sign at `a_v` and `D(s; v, w)` the signed separation of the
  chord `{A_{v-1}, A_v}` by the chord `{A_{w-1}, A_w}` along `B_s`.
* **At the gaps `g*`** (`sameD_star`, `sameSide_star`). The gaps are one vector for all cuts off
  the hub (`gapA_free`, from `gapA_block`); at `g*` the same-side laws say that along every cut
  the chords of the same-side pairs do not interleave.
* **The path order meets them** (`pathRank_meets`, `pathOrder_star`). Along even `B_s` the order
  `A₀, A₉, A₁, …, A₈` (reversed along odd `B_s`) agrees with the hub data of the zigzag class
  and with the hub order of the odd-hub class, and separates no same-side pair.
* **The zigzag station order is excluded at `g*`** (`zigRow_two_seven`, `zigOrder_excluded`).
  Along the zigzag completion the chord `{A₁, A₂}` separates `A₆` from `A₇`, so the law at
  `(2, 7)` fails.

decide sites: `sameCut_six`, `cutSgn_unit` (the fixed sign table of the zigzag class),
`pairSame_change` (the fixed size `10`), `pathRank_meets` (the fixed path order),
`zigRow_two_seven` (the fixed zigzag order).
-/

namespace ConwayThrackle.Gen

variable {V E : Type} {G : DGraph V E}

/-- `y` lies strictly between `x` and `w` along `r`. -/
def Inside (P : Pattern G) (r x y w : E) : Prop :=
  (P.lt r x y = true ∧ P.lt r y w = true) ∨ (P.lt r w y = true ∧ P.lt r y x = true)

instance (P : Pattern G) (r x y w : E) : Decidable (Inside P r x y w) := by
  unfold Inside; infer_instance

/-- **β in closed form**: the direction of `(x, w)` along `r` times the indicator of `y`
between them. -/
theorem beta_closed (P : Pattern G) (r x y w : E) (hx : G.Indep r x) (hw : G.Indep r w)
    (hxw : x ≠ w) :
    beta P r x y w =
      (if P.lt r x w = true then 1 else -1) * (if Inside P r x y w then 1 else 0) := by
  unfold beta
  rcases P.lt_total r x w hx hw hxw with h | h
  · have h' : P.lt r w x = false := lt_asymm P h
    have n2 : ¬ (P.lt r w y = true ∧ P.lt r y x = true) := fun ⟨a, b⟩ => by
      have t := P.lt_trans r w y x a b
      rw [h'] at t
      exact Bool.false_ne_true t
    rw [if_pos h, if_neg n2]
    by_cases c : P.lt r x y = true ∧ P.lt r y w = true
    · rw [if_pos c, if_pos (show Inside P r x y w from Or.inl c)]
      ring
    · rw [if_neg c, if_neg (show ¬ Inside P r x y w from fun d => Or.elim d c n2)]
      ring
  · have h' : P.lt r x w = false := lt_asymm P h
    have n1 : ¬ (P.lt r x y = true ∧ P.lt r y w = true) := fun ⟨a, b⟩ => by
      have t := P.lt_trans r x y w a b
      rw [h'] at t
      exact Bool.false_ne_true t
    rw [h', if_neg n1, if_neg Bool.false_ne_true]
    by_cases c : P.lt r w y = true ∧ P.lt r y x = true
    · rw [if_pos c, if_pos (show Inside P r x y w from Or.inr c)]
      ring
    · rw [if_neg c, if_neg (show ¬ Inside P r x y w from fun d => Or.elim d n1 c)]
      ring

/-- **Equal β, no interleaving**: `β(r; x, y, w) = β(r; x, y', w)` exactly when `y` and `y'` lie on
one side of the chord `{x, w}` along `r`. -/
theorem beta_sub_eq_zero_iff (P : Pattern G) (r x y y' w : E) (hx : G.Indep r x)
    (hw : G.Indep r w) (hxw : x ≠ w) :
    beta P r x y w - beta P r x y' w = 0 ↔ (Inside P r x y w ↔ Inside P r x y' w) := by
  rw [beta_closed P r x y w hx hw hxw, beta_closed P r x y' w hx hw hxw]
  by_cases c1 : Inside P r x y w <;> by_cases c2 : Inside P r x y' w <;>
    cases P.lt r x w <;> simp [c1, c2]

end ConwayThrackle.Gen

namespace ConwayThrackle.Gen.EightHub

open ConwayThrackle.Glue
open ConwayThrackle.RankParity (nxt prv)

local notation "G₁₀" => eight (m := 10) (n := 10) (by norm_num) (by norm_num)

/-- The same-side pairs of the cut `B_s`: four different edges, a sign change at both vertices,
the two cups on one side. -/
def SameCut (s v w : Fin 10) : Prop :=
  v ≠ w ∧ v ≠ prv w ∧ w ≠ prv v ∧ cutSgn s (prv v) = -cutSgn s v ∧
    cutSgn s (prv w) = -cutSgn s w ∧ decide (cutSgn s w = 1) = decide (cutSgn s v = 1)

instance (s v w : Fin 10) : Decidable (SameCut s v w) := by unfold SameCut; infer_instance

/-- The six same-side pairs, in both orders. -/
def PairSame (v w : Fin 10) : Prop :=
  (v, w) ∈ [(1, 4), (4, 1), (1, 8), (8, 1), (4, 8), (8, 4), (2, 7), (7, 2), (2, 9), (9, 2),
    (7, 9), (9, 7)]

instance (v w : Fin 10) : Decidable (PairSame v w) := by unfold PairSame; infer_instance

/-- **The same-side pairs of every cut off the hub** (the fixed sign table of the zigzag class). -/
theorem sameCut_six :
    ∀ s : Fin 10, ¬ AtHub s → ∀ v w : Fin 10, SameCut s v w ↔ PairSame v w := by
  unfold SameCut PairSame cutSgn zigHubSgn zigSgn
  decide +kernel

/-- The same-side pairs are pairs of change vertices (the fixed size `10`). -/
theorem pairSame_change : ∀ v w : Fin 10, PairSame v w → ChangePair v w := by
  decide

/-- The cut signs are units (the fixed sign table of the zigzag class). -/
theorem cutSgn_unit : ∀ s v : Fin 10, cutSgn s v = 1 ∨ cutSgn s v = -1 := by
  unfold cutSgn zigHubSgn zigSgn
  decide +kernel

/-- The signed separation `D(s; v, w)` of the chord `{A_{v-1}, A_v}` by the chord `{A_{w-1}, A_w}`
along `B_s`. -/
def sameD (P : Pattern G₁₀) (s v w : Fin 10) : ℤ :=
  beta (swapPat P) (.inl s) (.inr (prv v)) (.inr (prv w)) (.inr v) -
    beta (swapPat P) (.inl s) (.inr (prv v)) (.inr w) (.inr v)

/-- **The same-side law of the zigzag class**: at a same-side pair of a cut `B_s` off the hub the
signed meetings of the two cups are `σ_v D(s; v, w)`. -/
theorem cupA_same (P : Pattern G₁₀) (hK : CondK2 P) (hZ : ZigClass P) (s : Fin 10)
    (hs : ¬ AtHub s) (v w : Fin 10) (h : SameCut s v w) :
    cupLegs (swapPat P) s v w = cutSgn s v * sameD P s v w := by
  obtain ⟨hvw, hvp, hwp, cv, cw, op⟩ := h
  rw [← sgn_cut P hZ s (prv v) hs, ← sgn_cut P hZ s v hs] at cv
  rw [← sgn_cut P hZ s (prv w) hs, ← sgn_cut P hZ s w hs] at cw
  rw [← sgn_cut P hZ s v hs, ← sgn_cut P hZ s w hs] at op
  rw [cupCross_all (by norm_num) (by norm_num) (swapPat P) (condK2_swapPat P hK) s hs v w hvw
    hvp hwp cv cw, if_pos op, sgn_cut P hZ s v hs]
  rfl

/-- **The same-side law in the gaps**: with the orders of `P10` on `A`, there is one sign `ε = ±1`
with `ε · cupGap g v w = σ_v D(s; v, w)` at every same-side pair of every cut off the hub. -/
theorem cupGap_same (P : Pattern G₁₀) (hK : CondK2 P) (hZ : ZigClass P)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ s : Fin 10, ¬ AtHub s → ∀ v w : Fin 10, SameCut s v w →
      ε * cupGap (fun a => gapA P a s) v w = cutSgn s v * sameD P s v w := by
  obtain ⟨ε, hε1, hε⟩ := signsA_ten P hK hl
  refine ⟨ε, hε1, fun s hs v w h => ?_⟩
  rw [← cupLegs_gap P hl ε hε s hs v w]
  exact cupA_same P hK hZ s hs v w h

/-- **The gaps are station-free**: on the block law every cut off the hub has the gaps of `B₁`. -/
theorem gapA_free (P : Pattern G₁₀) (hB : Block P xfc_T xfc_S) (a s : Fin 10) (hs : ¬ AtHub s) :
    gapA P a s = gapA P a 1 :=
  gapA_block P hB a s 1 ((indep_lr a s).mpr (fun h => hs h.2))
    ((indep_lr a 1).mpr (fun h => absurd h.2 (by decide)))

/-- **At the gaps `g*` the separations vanish** at every same-side pair of every cut off the hub. -/
theorem sameD_star (P : Pattern G₁₀) (hK : CondK2 P) (hB : Block P xfc_T xfc_S) (hZ : ZigClass P)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k)
    (hg : ∀ a : Fin 10, gapA P a 1 = gapStar a) :
    ∀ s : Fin 10, ¬ AtHub s → ∀ v w : Fin 10, PairSame v w → sameD P s v w = 0 := by
  obtain ⟨ε, -, hε⟩ := cupGap_same P hK hZ hl
  intro s hs v w h
  have e := hε s hs v w ((sameCut_six s hs v w).mpr h)
  have g : (fun a => gapA P a s) = gapStar := funext fun a => (gapA_free P hB a s hs).trans (hg a)
  rw [g, gapStar_change v w (pairSame_change v w h), mul_zero] at e
  rcases cutSgn_unit s v with c | c <;> rw [c] at e <;> linarith

/-- **The same-side system at `g*` as a law on the order along the cut**: at every same-side pair
the chord `{A_{w-1}, A_w}` has both ends on one side of the chord `{A_{v-1}, A_v}` along `B_s`. -/
theorem sameSide_star (P : Pattern G₁₀) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (hZ : ZigClass P)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k)
    (hg : ∀ a : Fin 10, gapA P a 1 = gapStar a) :
    ∀ s : Fin 10, ¬ AtHub s → ∀ v w : Fin 10, PairSame v w →
      (Inside (swapPat P) (.inl s) (.inr (prv v)) (.inr (prv w)) (.inr v) ↔
        Inside (swapPat P) (.inl s) (.inr (prv v)) (.inr w) (.inr v)) := by
  intro s hs v w h
  have d := sameD_star P hK hB hZ hl hg s hs v w h
  have iA : ∀ a : Fin 10, DGraph.Indep G₁₀ (.inl s) (.inr a) :=
    fun a => (indep_lr s a).mpr (fun h' => hs h'.1)
  have ne : (Sum.inr (prv v) : Fin 10 ⊕ Fin 10) ≠ .inr v :=
    fun e => RankParity.prv_ne_self (by norm_num) v (Sum.inr.inj e)
  exact (beta_sub_eq_zero_iff (swapPat P) _ _ _ _ _ (iA _) (iA _) ne).mp d

/-- `β` of the strict order given by ranks `ρ`. -/
def rankBeta (ρ : Fin 10 → ℕ) (a b c : Fin 10) : ℤ :=
  (if ρ a < ρ b ∧ ρ b < ρ c then 1 else 0) - (if ρ c < ρ b ∧ ρ b < ρ a then 1 else 0)

/-- The separation `D` of the chords at `a_v` and `a_w` in the order given by ranks. -/
def rankD (ρ : Fin 10 → ℕ) (v w : Fin 10) : ℤ :=
  rankBeta ρ (prv v) (prv w) v - rankBeta ρ (prv v) w v

/-- When the A-edges are ordered along `B_s` by ranks, `D` is read off the ranks. -/
theorem sameD_rank (P : Pattern G₁₀) (s : Fin 10) (ρ : Fin 10 → ℕ)
    (hρ : ∀ a b : Fin 10, P.lt (.inr s) (.inl a) (.inl b) = decide (ρ a < ρ b)) (v w : Fin 10) :
    sameD P s v w = rankD ρ v w := by
  unfold sameD rankD rankBeta beta
  simp only [swapPat_lt, Sum.swap_inl, Sum.swap_inr, hρ, decide_eq_true_eq]

/-- The path order of the A-edges along an even B-row: `A₀, A₉, A₁, …, A₈`. -/
def pathRank : Fin 10 → ℕ := ![0, 2, 3, 4, 5, 6, 7, 8, 9, 1]

/-- The path order along `B_s`: `pathRank` for even `s`, reversed for odd `s`. -/
def pathRankAt (s a : Fin 10) : ℕ := if s.val % 2 = 0 then pathRank a else 9 - pathRank a

/-- **The path order meets the hub data and the same-side laws** (one fixed order, evaluated by
`decide`): it puts the hub A-edges before the stations exactly as the zigzag class does, `A₀`
before `A₉` exactly along even rows (`hubOrderA`), and separates no same-side pair. -/
theorem pathRank_meets : ∀ s : Fin 10, ¬ AtHub s →
    (∀ j x : Fin 10, AtHub j → ¬ AtHub x →
        zigBef s j x = decide (pathRankAt s j < pathRankAt s x) ∧
          zigBef s x j = decide (pathRankAt s x < pathRankAt s j)) ∧
      decide (s.val % 2 = 0) = decide (pathRankAt s 0 < pathRankAt s 9) ∧
      ∀ v w : Fin 10, PairSame v w → rankD (pathRankAt s) v w = 0 := by
  unfold zigBef zigPlace besideLastPos pathRankAt pathRank rankD rankBeta PairSame
  decide +kernel

/-- **The path order along a cut meets the same-side laws**: a pattern whose A-edges are ordered
along `B_s` by the path order has `D(s; v, w) = 0` at every same-side pair, the value the laws
ask at `g*`. -/
theorem pathOrder_star (P : Pattern G₁₀) (s : Fin 10) (hs : ¬ AtHub s)
    (hρ : ∀ a b : Fin 10,
      P.lt (.inr s) (.inl a) (.inl b) = decide (pathRankAt s a < pathRankAt s b))
    (v w : Fin 10) (h : PairSame v w) : sameD P s v w = 0 := by
  rw [sameD_rank P s _ hρ v w]
  exact (pathRank_meets s hs).2.2 v w h

/-- The separation at the pair `(2, 7)` along the zigzag station order (one fixed order,
evaluated by `decide`): `-1` along even rows and `1` along odd rows, never `0`. -/
theorem zigRow_two_seven : ∀ s : Fin 10,
    ((if zigBef s 1 6 = true ∧ zigBef s 6 2 = true then 1 else 0) -
        (if zigBef s 2 6 = true ∧ zigBef s 6 1 = true then 1 else 0) -
      ((if zigBef s 1 7 = true ∧ zigBef s 7 2 = true then 1 else 0) -
        (if zigBef s 2 7 = true ∧ zigBef s 7 1 = true then 1 else 0)) : ℤ) ≠ 0 := by
  unfold zigBef zigPlace besideLastPos
  decide +kernel

/-- **The zigzag station order is excluded at `g*`**: on the class with the gaps `g*`, no cut
off the hub orders the stations as the zigzag completion does. -/
theorem zigOrder_excluded (P : Pattern G₁₀) (hK : CondK2 P) (hB : Block P xfc_T xfc_S)
    (hZ : ZigClass P)
    (hl : ∀ i j k : Fin 10, P.lt (.inl i) (.inl j) (.inl k) = EvenTouch.P10.lt i j k)
    (hg : ∀ a : Fin 10, gapA P a 1 = gapStar a) (s : Fin 10) (hs : ¬ AtHub s) :
    ¬ ∀ k x : Fin 10, ¬ AtHub k → ¬ AtHub x → P.lt (.inr s) (.inl k) (.inl x) = zigBef s k x := by
  intro hz
  have d := sameD_star P hK hB hZ hl hg s hs 2 7 (by decide)
  have p2 : prv (2 : Fin 10) = 1 := by decide
  have p7 : prv (7 : Fin 10) = 6 := by decide
  unfold sameD beta at d
  simp only [swapPat_lt, Sum.swap_inl, Sum.swap_inr, p2, p7] at d
  rw [hz 1 6 (by decide) (by decide), hz 6 2 (by decide) (by decide),
    hz 2 6 (by decide) (by decide), hz 6 1 (by decide) (by decide),
    hz 1 7 (by decide) (by decide), hz 7 2 (by decide) (by decide),
    hz 2 7 (by decide) (by decide), hz 7 1 (by decide) (by decide)] at d
  exact zigRow_two_seven s d

end ConwayThrackle.Gen.EightHub
