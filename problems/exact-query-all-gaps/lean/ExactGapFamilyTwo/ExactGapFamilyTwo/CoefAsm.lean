import ExactGapFamilyTwo.CoefData

/-!
# Assembly of the coefficient check (K1b)

A data step `(d, Φ, qd, blocks, actions)` carries the degree, the monomial table over the
patterns, the denominator of the step, the integer blocks `(L, rows, Q)` and one sparse action
per queried index. `chkB` checks a chain of data steps with integer arithmetic only: the forming
of every block (`formB`), every action on the patterns (`actB`), the coefficient identity
`qd · ∑ Q' = qd' · ∑ Aᵀ Q A` between consecutive steps and, at the last step, the vanishing of the
final form between rejecting and accepting patterns (`endB`). `coefOK_of_chkB` gives `CoefOK`
of the coefficient steps, and `baseEAll_of_coef` concludes a base `BaseEAll k m` through
`chainOK_of_coef` and `baseEAll_of_cert`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo.Coef

open ExactGapFamilyTwo.Cert

/-- A data step: degree, monomial table (rows over the patterns), denominator, blocks, actions. -/
abbrev DStep := ℕ × List (List ℤ) × ℕ × List CBlk × List (List (List (ℕ × ℤ)))

/-- The monomial table as a function. -/
def phiOf (tab : List (List ℤ)) (a u : ℕ) : ℤ := ent tab a u

/-- The coefficient step of a data step. -/
def toC (s : DStep) : CStep :=
  (s.1, phiOf s.2.1, wsOf s.2.2.2.1, fun j u x => spA (s.2.2.2.2.getD j []) u x)

/-- The forming checks of the blocks of a step. -/
def blkB (s : DStep) : Bool :=
  decide (0 < s.2.2.1) &&
    (List.range s.2.2.2.1.length).all fun j => formB s.2.2.1 (s.2.2.2.1.getD j (0, [], []))

/-- The action checks of a step into the degree `d'` with the table `tab'`. -/
def actAllB (sgz : ℕ → ℕ → ℤ) (P : ℕ) (s : DStep) (d' : ℕ) (tab' : List (List ℤ)) : Bool :=
  (List.range s.2.2.2.1.length).all fun j =>
    actB (s.2.2.2.2.getD j []) (phiOf s.2.1) (phiOf tab') (fun c => sgz c j) P s.1 d'

/-- The integer matrix `∑ⱼ Aⱼᵀ Qⱼ Aⱼ` of a step. -/
def pushAll (s : DStep) : List (List ℤ) :=
  sumM ((List.range s.2.2.2.1.length).map fun j =>
    pushM (s.2.2.2.1.getD j (0, [], [])).2.2 (s.2.2.2.2.getD j []))

/-- A dot product over `x < d`. -/
def dotR (d : ℕ) (f g : ℕ → ℤ) : ℤ := ((List.range d).map fun x => f x * g x).sum

theorem listSum_range (d : ℕ) (F : ℕ → ℤ) :
    ((List.range d).map F).sum = ∑ x ∈ Finset.range d, F x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The last form against one accepting pattern: `v = M Φ(b)` vanishes on the rejecting ones. -/
def endCol (P : ℕ) (acc : ℕ → Bool) (dT : ℕ) (tabT : List (List ℤ)) (v : List ℤ) : Bool :=
  (List.range P).all fun a => acc a || dotR dT (phiOf tabT a) (fun x => v.getD x 0) == 0

/-- The end check of the last matrix `M`. -/
def endB (P : ℕ) (acc : ℕ → Bool) (dT : ℕ) (tabT : List (List ℤ)) (M : List (List ℤ)) : Bool :=
  (List.range P).all fun b => !acc b ||
    endCol P acc dT tabT ((List.range dT).map fun x => dotR dT (fun y => ent M x y) (phiOf tabT b))

/-- The integer check of a chain of data steps; the last step acts into `(dT, tabT)`. -/
def chkB (sgz : ℕ → ℕ → ℤ) (n P : ℕ) (acc : ℕ → Bool) (dT : ℕ) (tabT : List (List ℤ)) :
    List DStep → Bool
  | [] => false
  | [s] => s.2.2.2.1.length == n && blkB s && actAllB sgz P s dT tabT &&
      endB P acc dT tabT (pushAll s)
  | s :: s' :: rest => s.2.2.2.1.length == n && blkB s && actAllB sgz P s s'.1 s'.2.1 &&
      eqM (smulM s.2.2.1 (sumQ s'.2.2.2.1)) (smulM s'.2.2.1 (pushAll s)) &&
      chkB sgz n P acc dT tabT (s' :: rest)

theorem blkB_spec {s : DStep} (h : blkB s = true) :
    0 < s.2.2.1 ∧ ∀ j < s.2.2.2.1.length, formB s.2.2.1 (s.2.2.2.1.getD j (0, [], [])) = true := by
  simp only [blkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact h

theorem actAll_spec {sgz : ℕ → ℕ → ℤ} {P : ℕ} {s : DStep} {d' : ℕ} {tab' : List (List ℤ)}
    (h : actAllB sgz P s d' tab' = true) : ∀ j < s.2.2.2.1.length,
      (s.2.2.2.2.getD j []).length = d' ∧ (∀ r ∈ s.2.2.2.2.getD j [], ∀ e ∈ r, e.1 < s.1) ∧
      ∀ c < P, ∀ u < s.1, sgz c j * phiOf s.2.1 c u =
        ∑ x ∈ Finset.range d', spA (s.2.2.2.2.getD j []) u x * phiOf tab' c x := by
  intro j hj
  unfold actAllB at h
  exact actB_spec (List.all_eq_true.1 h j (List.mem_range.2 hj))

section Chain

variable {sgz : ℕ → ℕ → ℤ} {n P : ℕ} {acc : ℕ → Bool} {dT : ℕ} {tabT : List (List ℤ)}

theorem chkB_blk (s : DStep) (rest : List DStep) (h : chkB sgz n P acc dT tabT (s :: rest) = true) :
    blkB s = true := by
  cases rest with
  | nil =>
    simp only [chkB, Bool.and_eq_true] at h
    exact h.1.1.2
  | cons s' rest =>
    simp only [chkB, Bool.and_eq_true] at h
    exact h.1.1.1.2

theorem pushQ_toC (s : DStep) {d' : ℕ} {tab' : List (List ℤ)} (hb : blkB s = true)
    (ha : actAllB sgz P s d' tab' = true) {x y : ℕ} (hx : x < d') (hy : y < d') :
    pushQ (toC s).1 (toC s).2.2.2 (toC s).2.2.1 x y = (ent (pushAll s) x y : ℚ) / s.2.2.1 := by
  obtain ⟨hq, hf⟩ := blkB_spec hb
  have hA := actAll_spec ha
  have hlen : (wsOf s.2.2.2.1).length = s.2.2.2.1.length := List.length_map _
  change (∑ j ∈ Finset.range (wsOf s.2.2.2.1).length, ∑ u ∈ Finset.range s.1,
      ∑ v ∈ Finset.range s.1, (spA (s.2.2.2.2.getD j []) u x : ℚ) *
        (spA (s.2.2.2.2.getD j []) v y : ℚ) * kq ((wsOf s.2.2.2.1).getD j []) u v) = _
  rw [hlen, pushAll, ent_sumM]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  obtain ⟨hl, hbd, -⟩ := hA j hj'
  rw [ent_pushM _ _ (by rw [hl]; exact hx) (by rw [hl]; exact hy), pushE_eq _ _ s.1 hbd,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [getD_wsOf, kq_of_formB hq (hf j hj')]
  ring

/-- **K1b: the integer check of a chain of data steps gives `CoefOK`.** -/
theorem coefOK_of_chkB : ∀ ds : List DStep, chkB sgz n P acc dT tabT ds = true →
    CoefOK sgz n P acc dT (phiOf tabT) (ds.map toC)
  | [], h => by simp [chkB] at h
  | [s], h => by
    have hb := chkB_blk s [] h
    simp only [chkB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hn, -⟩, ha⟩, he⟩ := h
    have hA := actAll_spec ha
    refine ⟨by simp [toC, wsOf, hn], ?_, ?_⟩
    · intro j hj c hc u hu
      exact (hA j (by simpa only [toC, wsOf, List.length_map] using hj)).2.2 c hc u hu
    intro a hap b hbp hfa htb
    unfold endB at he
    have hb1 := List.all_eq_true.1 he b (List.mem_range.2 hbp)
    rw [htb, Bool.not_true, Bool.false_or] at hb1
    unfold endCol at hb1
    have ha1 := List.all_eq_true.1 hb1 a (List.mem_range.2 hap)
    rw [hfa, Bool.false_or, beq_iff_eq, dotR, listSum_range] at ha1
    have hZ : ∑ x ∈ Finset.range dT, phiOf tabT a x *
        ∑ y ∈ Finset.range dT, ent (pushAll s) x y * phiOf tabT b y = 0 := by
      rw [← ha1]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [getD_range_map' dT _ (Finset.mem_range.1 hx), dotR, listSum_range]
    have hZ' : ∑ x ∈ Finset.range dT, (phiOf tabT a x : ℚ) *
        ∑ y ∈ Finset.range dT, (ent (pushAll s) x y : ℚ) * (phiOf tabT b y : ℚ) = 0 := by
      exact_mod_cast hZ
    unfold bil
    calc ∑ x ∈ Finset.range dT, ∑ y ∈ Finset.range dT, (phiOf tabT a x : ℚ) *
          (phiOf tabT b y : ℚ) * pushQ (toC s).1 (toC s).2.2.2 (toC s).2.2.1 x y
        = (∑ x ∈ Finset.range dT, (phiOf tabT a x : ℚ) *
            ∑ y ∈ Finset.range dT, (ent (pushAll s) x y : ℚ) * (phiOf tabT b y : ℚ)) /
              s.2.2.1 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [pushQ_toC s hb ha (Finset.mem_range.1 hx) (Finset.mem_range.1 hy)]
          ring
      _ = 0 := by rw [hZ', zero_div]
  | s :: s' :: rest, h => by
    have hb := chkB_blk s _ h
    have hrest : chkB sgz n P acc dT tabT (s' :: rest) = true := by
      simp only [chkB, Bool.and_eq_true] at h
      exact h.2
    have hb' := chkB_blk s' rest hrest
    simp only [chkB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hn, -⟩, ha⟩, hid⟩, -⟩ := h
    have hA := actAll_spec ha
    refine ⟨by simp [toC, wsOf, hn], ?_, ?_, coefOK_of_chkB (s' :: rest) hrest⟩
    · intro j hj c hc u hu
      exact (hA j (by simpa only [toC, wsOf, List.length_map] using hj)).2.2 c hc u hu
    intro x hx y hy
    obtain ⟨hq', hf'⟩ := blkB_spec hb'
    obtain ⟨hq, -⟩ := blkB_spec hb
    have e := eqM_spec _ _ hid x y
    rw [ent_smulM, ent_smulM] at e
    change stQ (wsOf s'.2.2.2.1) x y = pushQ (toC s).1 (toC s).2.2.2 (toC s).2.2.1 x y
    rw [stQ_wsOf hq' hf', pushQ_toC s hb ha hx hy]
    have h1 : (s'.2.2.1 : ℚ) ≠ 0 := by exact_mod_cast hq'.ne'
    have h2 : (s.2.2.1 : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [div_eq_div_iff h1 h2]
    have e' : (((s.2.2.1 : ℤ) * ent (sumQ s'.2.2.2.1) x y : ℤ) : ℚ) =
        (((s'.2.2.1 : ℤ) * ent (pushAll s) x y : ℤ) : ℚ) := by
      rw [e]
    push_cast at e'
    linarith

end Chain

/-- The start check of the first data step. -/
def startB (P : ℕ) : List DStep → Bool
  | [] => false
  | s :: _ => s.1 == 1 && ((List.range P).all fun a => phiOf s.2.1 a 0 == 1) &&
      ent (sumQ s.2.2.2.1) 0 0 == (s.2.2.1 : ℤ)

/-- The weights of all rows are nonnegative. -/
def nnB (ds : List DStep) : Bool :=
  ds.all fun s => s.2.2.2.1.all fun b => b.2.1.all fun w => decide (0 ≤ w.1)

/-- **A base from the integer coefficient check.** -/
theorem baseEAll_of_coef {k m : ℕ} (ds : List DStep) (dT : ℕ) (tabT : List (List ℤ))
    (hT : ds.length = m + 1 - k)
    (hc : chkB (sgzE m) (m + 3) (pats m).length (accE m k) dT tabT ds = true)
    (h0 : startB (pats m).length ds = true) (hnn : nnB ds = true) : BaseEAll k m := by
  refine baseEAll_of_cert ((ds.map toC).map (patStep (pats m).length)) (by simp [hT])
    (chainOK_of_coef (sigE m) (sigE_eq m) _ (coefOK_of_chkB ds hc)) ?_ ?_
  · cases ds with
    | nil => simp [startB] at h0
    | cons s rest =>
      have hb := chkB_blk s rest hc
      obtain ⟨hq, hf⟩ := blkB_spec hb
      simp only [startB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h0
      obtain ⟨⟨hd, hΦ⟩, hQ⟩ := h0
      refine startOK_patStep _ (toC s) hd hΦ ?_
      change stQ (wsOf s.2.2.2.1) 0 0 = 1
      rw [stQ_wsOf hq hf, hQ]
      have : (s.2.2.1 : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
      push_cast
      exact div_self this
  · refine nonnegOK_patStep _ _ fun s hs W hW w hw => ?_
    obtain ⟨s0, hs0, rfl⟩ := List.mem_map.1 hs
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hW
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
    have h1 := List.all_eq_true.1 hnn s0 hs0
    have h2 := List.all_eq_true.1 h1 b hb
    have h3 := List.all_eq_true.1 h2 z hz
    have h4 : (0 : ℚ) ≤ z.1 := by exact_mod_cast of_decide_eq_true h3
    exact div_nonneg h4 (Nat.cast_nonneg _)

/-! ### Regression guard: satisfiability witness of the checks (one fixed chain, not evidence) -/

/-- A fixed one-step data chain of degree 1 over one pattern. -/
def witData : List DStep := [(1, [[1]], 1, [(1, [(1, [1])], [[1]])], [[[(0, 1)]]])]

/-- **Regression guard** (`decide` on one fixed chain): the hypotheses `chkB`, `startB`, `nnB`
of `baseEAll_of_coef` are satisfiable. -/
theorem chkB_witness : chkB (fun _ _ => 1) 1 1 (fun _ => true) 1 [[1]] witData = true ∧
    startB 1 witData = true ∧ nnB witData = true := by decide

end ExactGapFamilyTwo.Coef
