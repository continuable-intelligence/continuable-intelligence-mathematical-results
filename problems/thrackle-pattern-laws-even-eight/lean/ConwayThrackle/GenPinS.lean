import ConwayThrackle.GenMalNo
import ConwayThrackle.GenDoubleSanity

set_option autoImplicit false

/-!
# Self windows of a (K)-cycle pattern at a pair at distance two

* `dbl_three_before`: a law of Conway doubling at `k = 3`: along `s`, only the twin `sh 3 s`
  precedes `sh 2 s` (it has block 1), for every pattern on `C_3`.
* `p6_selfWin`, `not_pinS`: on `MalNo.P6 = dbl tri` (a (K)-pattern on `C_6`, `P6_condK`) the only
  edge before `a_0` along `a_4` is `a_1`, so the range `[2, 2]` has no window and the self-window
  law fails at `q = 3`.
* `dblPentagram_selfWin`: on `dbl pentagram` (`C_10`, hub `v_0`) the windows at `t ∈ [2, 6]` are
  exactly `t = 3`.
-/

namespace ConwayThrackle.PinS

open ConwayThrackle.RankParity

/-- The self window of the pair `(e, f)` at the edge `t`: `t <_e f` and `e <_f t`. -/
def SelfWin {n : ℕ} (P : Pattern n) (e f t : Fin n) : Prop :=
  P.lt e t f = true ∧ P.lt f e t = true

/-- **The self-window law**: every (K)-pattern on `C_{2q}`, `q ≥ 3`, has a self window of `(a_{2q-2},
 a_0)` at some `t ∈ [2, 2q-4]`. -/
def PinSStatement : Prop :=
  ∀ q : ℕ, ∀ hq : 3 ≤ q, ∀ P : Pattern (2 * q), CondK P →
    ∃ t : Fin (2 * q), 2 ≤ t.val ∧ t.val ≤ 2 * q - 4 ∧
      SelfWin P ⟨2 * q - 2, by omega⟩ ⟨0, by omega⟩ t

/-- **Doubling at `k = 3`.** In `dbl P` on `C_6`, for every pattern `P` on `C_3`, the only edge
before `sh 2 s` along `s` is the twin `sh 3 s`: `sh 2 s = sh (k - 1) s` has block 1. -/
theorem dbl_three_before (P : Pattern 3) (s t : Fin (2 * 3))
    (h : (Double.dbl (k := 3) (by norm_num) (by norm_num) P).lt s t (Double.sh 2 s) = true) :
    t = Double.sh 3 s := by
  have hs := s.isLt
  have hne : Double.sh 2 s ≠ Double.sh 3 s := by
    intro h0
    have h1 := congrArg Fin.val h0
    rw [Double.sh_val (by norm_num), Double.sh_val (by norm_num)] at h1
    split_ifs at h1 <;> omega
  have hb : Double.blk (k := 3) s (Double.sh 2 s) = 1 := by
    unfold Double.blk
    rw [if_neg hne, if_pos rfl]
  change Double.dlt P s t (Double.sh 2 s) = true at h
  rw [Double.dlt_true_iff, hb] at h
  rcases h.2.2 with h2 | h2
  · have h0 : Double.blk (k := 3) s t = 0 := by omega
    unfold Double.blk at h0
    split_ifs at h0 with h3
    exact h3
  · omega

/-- On `P6 = dbl tri` the only edge before `a_0` along `a_4` is `a_1`. -/
theorem p6_selfWin (t : Fin (2 * 3)) (h : SelfWin MalNo.P6 ⟨4, by norm_num⟩ ⟨0, by norm_num⟩ t) :
    t.val = 1 := by
  have h0 : (⟨0, by norm_num⟩ : Fin (2 * 3)) = Double.sh 2 ⟨4, by norm_num⟩ := rfl
  rw [h0] at h
  have := dbl_three_before MalNo.tri ⟨4, by norm_num⟩ t h.1
  rw [this]
  rfl

/-- **The self-window law fails at `q = 3`**: `P6` is a (K)-pattern on `C_6` (`P6_condK`) with no self
 window of `(a_4, a_0)` at `t = 2`, the only index of `[2, 2]`. -/
theorem not_pinS : ¬ PinSStatement := by
  intro hS
  obtain ⟨t, h2, h4, hw⟩ := hS 3 le_rfl MalNo.P6 MalNo.P6_condK
  have := p6_selfWin t hw
  omega

/-- **One fixed object**: on `dbl pentagram` (`C_10`, hub `v_0`, `e = a_8`, `f = a_0`) the self windows
 at `t ∈ [2, 6]` are exactly `t = 3`. `decide` on this one pattern. -/
theorem dblPentagram_selfWin (t : Fin (2 * 5)) :
    (2 ≤ t.val ∧ t.val ≤ 6 ∧
      SelfWin (Double.dbl (k := 5) (by norm_num) (by norm_num) pentagram)
        ⟨8, by norm_num⟩ ⟨0, by norm_num⟩ t) ↔ t.val = 3 := by
  unfold SelfWin
  revert t
  decide

end ConwayThrackle.PinS
