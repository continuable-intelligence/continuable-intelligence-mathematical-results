import Mathlib
import HadwigerAndPlane.TerminalCut
import HadwigerAndPlane.Entropy

set_option autoImplicit false

/-!
# Fingerprints of independent sets of units

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026, proof of
Proposition prop:raw-to-graph, "Entropy-controlled fingerprints", Section 3) is read as literature
and credited. The claim's Lean is not read. All parameters are arguments.

Generic layer: a finite type `U` of units, feasible sets `Pf R` of laws on a residual `R`, a
reference vector `q > 0`, a conflict relation `C`, and the hypotheses `FPHyp`. The deterministic
procedure `fpStep` with a decision set `X` selects, in a feasible residual, a unit of largest
neighbourhood mass under the relative-entropy minimizer; it records the unit and deletes its
residual neighbourhood when the unit lies in `X`, and deletes the unit alone otherwise.
`FPHyp.exists_fingerprint`: every independent set `I ⊆ R0` lies in the terminal set
`fpTerminal … F` of a fingerprint `F ⊆ I`, which admits no feasible law, with
`|F| ≤ 1 + ⌈H / (-log (1 - ε))⌉₊` (eq:fingerprint-length). The terminal set is a function of `F`.

Concrete layer: `cappedLaws` (the laws of eq:raw-law-caps on a residual) satisfy the hypotheses with
`q = μ ⊗ μ` and `H = log B` (`B = 2 ^ (D N)` in the paper); `fingerprint_capped` adds the cover of
each terminal set by `terminal_cut_paper`.
-/

namespace HadwigerAndPlane

open Real

open Classical in
/-- Conflict mass `∑_{u,w} [C u w] σ u σ w`: the probability that two independent `σ`-units
conflict. -/
noncomputable def conflictMass {U : Type*} [Fintype U] (C : U → U → Prop) (σ : U → ℝ) : ℝ :=
  ∑ u, ∑ w, if C u w then σ u * σ w else 0

open Classical in
/-- The residual neighbourhood `N_R(v) = {w ∈ R | C v w}`. -/
noncomputable def fpNbr {U : Type*} (C : U → U → Prop) (R : Finset U) (v : U) : Finset U :=
  R.filter fun w => C v w

theorem fpNbr_subset {U : Type*} (C : U → U → Prop) (R : Finset U) (v : U) : fpNbr C R v ⊆ R := by
  classical
  exact Finset.filter_subset _ _

theorem mem_fpNbr {U : Type*} {C : U → U → Prop} {R : Finset U} {v w : U} :
    w ∈ fpNbr C R v ↔ w ∈ R ∧ C v w := by
  classical
  exact Finset.mem_filter

open Classical in
/-- A chosen minimizer of `relEnt · q` on `Pf R` (`0` when there is none). -/
noncomputable def fpMinLaw {U : Type*} [Fintype U] (Pf : Finset U → Set (U → ℝ)) (q : U → ℝ)
    (R : Finset U) : U → ℝ :=
  if h : ∃ ρ ∈ Pf R, IsMinOn (fun σ => relEnt σ q) (Pf R) ρ then h.choose else 0

/-- The selected unit: a unit of `R` of largest neighbourhood mass under `fpMinLaw`. -/
noncomputable def fpSel {U : Type*} [Fintype U] (Pf : Finset U → Set (U → ℝ)) (q : U → ℝ)
    (C : U → U → Prop) (R : Finset U) (hR : R.Nonempty) : U :=
  (R.exists_max_image (fun u => ∑ w ∈ fpNbr C R u, fpMinLaw Pf q R w) hR).choose

theorem fpSel_spec {U : Type*} [Fintype U] (Pf : Finset U → Set (U → ℝ)) (q : U → ℝ)
    (C : U → U → Prop) (R : Finset U) (hR : R.Nonempty) :
    fpSel Pf q C R hR ∈ R ∧ ∀ u ∈ R, ∑ w ∈ fpNbr C R u, fpMinLaw Pf q R w ≤
      ∑ w ∈ fpNbr C R (fpSel Pf q C R hR), fpMinLaw Pf q R w :=
  (R.exists_max_image (fun u => ∑ w ∈ fpNbr C R u, fpMinLaw Pf q R w) hR).choose_spec

open Classical in
/-- One step of the procedure on a state `(R, F)` (residual, recorded units), decision set `X`. -/
noncomputable def fpStep {U : Type*} [Fintype U] (Pf : Finset U → Set (U → ℝ)) (q : U → ℝ)
    (C : U → U → Prop) (X : Finset U) (s : Finset U × Finset U) : Finset U × Finset U :=
  if h : (Pf s.1).Nonempty ∧ s.1.Nonempty then
    if fpSel Pf q C s.1 h.2 ∈ X then
      (s.1 \ fpNbr C s.1 (fpSel Pf q C s.1 h.2), insert (fpSel Pf q C s.1 h.2) s.2)
    else (s.1.erase (fpSel Pf q C s.1 h.2), s.2)
  else s

/-- The state after `n` steps from `(R0, ∅)`. -/
noncomputable def fpRun {U : Type*} [Fintype U] (Pf : Finset U → Set (U → ℝ)) (q : U → ℝ)
    (C : U → U → Prop) (R0 X : Finset U) (n : ℕ) : Finset U × Finset U :=
  (fpStep Pf q C X)^[n] (R0, ∅)

/-- The terminal set of a fingerprint `F`: the residual after `|R0|` steps with decision set `F`. -/
noncomputable def fpTerminal {U : Type*} [Fintype U] (Pf : Finset U → Set (U → ℝ)) (q : U → ℝ)
    (C : U → U → Prop) (R0 F : Finset U) : Finset U :=
  (fpRun Pf q C R0 F R0.card).1

/-- Hypotheses of the fingerprint procedure (prop:raw-to-graph, Section 3). -/
structure FPHyp {U : Type*} [Fintype U] (Pf : Finset U → Set (U → ℝ)) (q : U → ℝ)
    (C : U → U → Prop) (R0 : Finset U) (ε H : ℝ) : Prop where
  /-- feasible laws are probability vectors -/
  sub : ∀ R, Pf R ⊆ stdSimplex ℝ U
  /-- the feasible set is compact -/
  comp : ∀ R, IsCompact (Pf R)
  /-- the feasible set is convex -/
  conv : ∀ R, Convex ℝ (Pf R)
  /-- a smaller residual has fewer feasible laws -/
  mono : ∀ R R', R' ⊆ R → Pf R' ⊆ Pf R
  /-- a feasible law is supported in its residual -/
  supp : ∀ R σ x, σ ∈ Pf R → σ x ≠ 0 → x ∈ R
  /-- the reference vector is positive -/
  qpos : ∀ x, 0 < q x
  /-- the conflict level is positive -/
  eps_pos : 0 < ε
  /-- the conflict level is below one -/
  eps_lt : ε < 1
  /-- the entropy ceiling is nonnegative -/
  H_nonneg : 0 ≤ H
  /-- supersaturation (the input of thm:raw-supersaturation) -/
  conf : ∀ σ ∈ Pf R0, ε ≤ conflictMass C σ
  /-- relative entropy of a feasible law is nonnegative -/
  ent_nonneg : ∀ σ ∈ Pf R0, 0 ≤ relEnt σ q
  /-- relative entropy of a feasible law is at most `H` -/
  ent_le : ∀ σ ∈ Pf R0, relEnt σ q ≤ H

section Generic

variable {U : Type*} [Fintype U] {Pf : Finset U → Set (U → ℝ)} {q : U → ℝ} {C : U → U → Prop}
  {R0 : Finset U} {ε H : ℝ}

theorem fpMinLaw_spec {R : Finset U} (hc : IsCompact (Pf R)) (hq : ∀ x, 0 < q x)
    (hne : (Pf R).Nonempty) :
    fpMinLaw Pf q R ∈ Pf R ∧ IsMinOn (fun σ => relEnt σ q) (Pf R) (fpMinLaw Pf q R) := by
  have h : ∃ ρ ∈ Pf R, IsMinOn (fun σ => relEnt σ q) (Pf R) ρ := exists_isMinOn_relEnt hc hne hq
  rw [fpMinLaw, dif_pos h]
  exact h.choose_spec

theorem FPHyp.nonempty (h : FPHyp Pf q C R0 ε H) {R : Finset U} {σ : U → ℝ} (hσ : σ ∈ Pf R) :
    R.Nonempty := by
  by_contra hR
  have h0 : ∀ x, σ x = 0 := fun x => by
    by_contra hx
    exact hR ⟨x, h.supp R σ x hσ hx⟩
  have h1 := (h.sub R hσ).2
  simp [h0] at h1

theorem FPHyp.sum_eq_one (h : FPHyp Pf q C R0 ε H) {R : Finset U} {σ : U → ℝ} (hσ : σ ∈ Pf R) :
    ∑ x ∈ R, σ x = 1 := by
  rw [Finset.sum_subset (Finset.subset_univ R) fun x _ hx => ?_]
  · exact (h.sub R hσ).2
  · by_contra h0
    exact hx (h.supp R σ x hσ h0)

theorem FPHyp.negLog_pos (h : FPHyp Pf q C R0 ε H) : 0 < -log (1 - ε) := by
  have : log (1 - ε) < 0 := Real.log_neg (by linarith [h.eps_lt]) (by linarith [h.eps_pos])
  linarith

/-- The selected unit has neighbourhood mass at least `ε` under the minimizer. -/
theorem FPHyp.sel_mass (h : FPHyp Pf q C R0 ε H) {R : Finset U} (hR0 : R ⊆ R0)
    (hne : (Pf R).Nonempty) (hRn : R.Nonempty) :
    ε ≤ ∑ w ∈ fpNbr C R (fpSel Pf q C R hRn), fpMinLaw Pf q R w := by
  classical
  obtain ⟨hρ, -⟩ := fpMinLaw_spec (h.comp R) h.qpos hne
  obtain ⟨-, hmax⟩ := fpSel_spec Pf q C R hRn
  have hz : ∀ x ∉ R, fpMinLaw Pf q R x = 0 := fun x hx => by
    by_contra h0
    exact hx (h.supp R _ x hρ h0)
  have hnn : ∀ x, 0 ≤ fpMinLaw Pf q R x := (h.sub R hρ).1
  have key : ∀ u, ∑ w, (if C u w then fpMinLaw Pf q R u * fpMinLaw Pf q R w else 0) =
      fpMinLaw Pf q R u * ∑ w ∈ fpNbr C R u, fpMinLaw Pf q R w := by
    intro u
    calc ∑ w, (if C u w then fpMinLaw Pf q R u * fpMinLaw Pf q R w else 0)
        = ∑ w, fpMinLaw Pf q R u * (if C u w then fpMinLaw Pf q R w else 0) :=
          Finset.sum_congr rfl fun w _ => by by_cases hc : C u w <;> simp [hc]
      _ = ∑ w ∈ R, fpMinLaw Pf q R u * (if C u w then fpMinLaw Pf q R w else 0) :=
          (Finset.sum_subset (Finset.subset_univ R) fun w _ hw => by simp [hz w hw]).symm
      _ = fpMinLaw Pf q R u * ∑ w ∈ fpNbr C R u, fpMinLaw Pf q R w := by
          rw [fpNbr, Finset.sum_filter, Finset.mul_sum]
  calc ε ≤ conflictMass C (fpMinLaw Pf q R) := h.conf _ (h.mono R0 R hR0 hρ)
    _ = ∑ u, fpMinLaw Pf q R u * ∑ w ∈ fpNbr C R u, fpMinLaw Pf q R w := by
        unfold conflictMass
        exact Finset.sum_congr rfl fun u _ => key u
    _ = ∑ u ∈ R, fpMinLaw Pf q R u * ∑ w ∈ fpNbr C R u, fpMinLaw Pf q R w :=
        (Finset.sum_subset (Finset.subset_univ R) fun u _ hu => by simp [hz u hu]).symm
    _ ≤ ∑ u ∈ R, fpMinLaw Pf q R u *
          ∑ w ∈ fpNbr C R (fpSel Pf q C R hRn), fpMinLaw Pf q R w :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hmax u hu) (hnn u)
    _ = ∑ w ∈ fpNbr C R (fpSel Pf q C R hRn), fpMinLaw Pf q R w := by
        rw [← Finset.sum_mul, h.sum_eq_one hρ, one_mul]

theorem fpStep_stuck {X : Finset U} {s : Finset U × Finset U}
    (hf : ¬ ((Pf s.1).Nonempty ∧ s.1.Nonempty)) : fpStep Pf q C X s = s := by
  rw [fpStep, dif_neg hf]

open Classical in
theorem fpStep_rec {X : Finset U} {s : Finset U × Finset U}
    (hf : (Pf s.1).Nonempty ∧ s.1.Nonempty) (hX : fpSel Pf q C s.1 hf.2 ∈ X) :
    fpStep Pf q C X s =
      (s.1 \ fpNbr C s.1 (fpSel Pf q C s.1 hf.2), insert (fpSel Pf q C s.1 hf.2) s.2) := by
  rw [fpStep, dif_pos hf, if_pos hX]

open Classical in
theorem fpStep_del {X : Finset U} {s : Finset U × Finset U}
    (hf : (Pf s.1).Nonempty ∧ s.1.Nonempty) (hX : fpSel Pf q C s.1 hf.2 ∉ X) :
    fpStep Pf q C X s = (s.1.erase (fpSel Pf q C s.1 hf.2), s.2) := by
  rw [fpStep, dif_pos hf, if_neg hX]

theorem fpRun_succ (X : Finset U) (n : ℕ) :
    fpRun Pf q C R0 X (n + 1) = fpStep Pf q C X (fpRun Pf q C R0 X n) :=
  Function.iterate_succ_apply' _ _ _

theorem fpStep_fst_subset (X : Finset U) (s : Finset U × Finset U) :
    (fpStep Pf q C X s).1 ⊆ s.1 := by
  classical
  by_cases hf : (Pf s.1).Nonempty ∧ s.1.Nonempty
  · by_cases hX : fpSel Pf q C s.1 hf.2 ∈ X
    · rw [fpStep_rec hf hX]
      exact Finset.sdiff_subset
    · rw [fpStep_del hf hX]
      exact Finset.erase_subset _ _
  · exact (congrArg Prod.fst (fpStep_stuck (q := q) (C := C) (X := X) hf)).le

theorem fpStep_snd_subset (X : Finset U) (s : Finset U × Finset U) (hs : s.2 ⊆ X) :
    (fpStep Pf q C X s).2 ⊆ X := by
  classical
  by_cases hf : (Pf s.1).Nonempty ∧ s.1.Nonempty
  · by_cases hX : fpSel Pf q C s.1 hf.2 ∈ X
    · rw [fpStep_rec hf hX]
      exact Finset.insert_subset hX hs
    · rw [fpStep_del hf hX]
      exact hs
  · rw [fpStep_stuck hf]
    exact hs

theorem fpStep_snd_mono (X : Finset U) (s : Finset U × Finset U) :
    s.2 ⊆ (fpStep Pf q C X s).2 := by
  classical
  by_cases hf : (Pf s.1).Nonempty ∧ s.1.Nonempty
  · by_cases hX : fpSel Pf q C s.1 hf.2 ∈ X
    · rw [fpStep_rec hf hX]
      exact Finset.subset_insert _ _
    · exact (congrArg Prod.snd (fpStep_del hf hX)).ge
  · exact (congrArg Prod.snd (fpStep_stuck (q := q) (C := C) (X := X) hf)).ge

theorem fpRun_subset (X : Finset U) (n : ℕ) : (fpRun Pf q C R0 X n).1 ⊆ R0 := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih =>
    rw [fpRun_succ]
    exact (fpStep_fst_subset _ _).trans ih

theorem fpRun_snd_subset (X : Finset U) (n : ℕ) : (fpRun Pf q C R0 X n).2 ⊆ X := by
  induction n with
  | zero => exact Finset.empty_subset _
  | succ n ih =>
    rw [fpRun_succ]
    exact fpStep_snd_subset _ _ ih

theorem fpRun_snd_mono (X : Finset U) {m n : ℕ} (hmn : m ≤ n) :
    (fpRun Pf q C R0 X m).2 ⊆ (fpRun Pf q C R0 X n).2 := by
  induction n, hmn using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih =>
    rw [fpRun_succ]
    exact ih.trans (fpStep_snd_mono _ _)

/-- A moving step strictly shrinks the residual. -/
theorem FPHyp.step_card_lt (h : FPHyp Pf q C R0 ε H) (X : Finset U) {s : Finset U × Finset U}
    (hs : s.1 ⊆ R0) (hf : (Pf s.1).Nonempty ∧ s.1.Nonempty) :
    (fpStep Pf q C X s).1.card < s.1.card := by
  classical
  have hv := (fpSel_spec Pf q C s.1 hf.2).1
  by_cases hX : fpSel Pf q C s.1 hf.2 ∈ X
  · rw [fpStep_rec hf hX]
    apply Finset.card_lt_card
    apply Finset.sdiff_ssubset (fpNbr_subset _ _ _)
    have hm := h.sel_mass hs hf.1 hf.2
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hm
    linarith [h.eps_pos]
  · rw [fpStep_del hf hX]
    exact Finset.card_erase_lt_of_mem hv

theorem FPHyp.run_card (h : FPHyp Pf q C R0 ε H) (X : Finset U) (n : ℕ)
    (hf : (Pf (fpRun Pf q C R0 X n).1).Nonempty ∧ (fpRun Pf q C R0 X n).1.Nonempty) :
    (fpRun Pf q C R0 X n).1.card + n ≤ R0.card := by
  induction n with
  | zero => simp [fpRun]
  | succ n ih =>
    rw [fpRun_succ] at hf ⊢
    by_cases hf' : (Pf (fpRun Pf q C R0 X n).1).Nonempty ∧ (fpRun Pf q C R0 X n).1.Nonempty
    · have h1 := h.step_card_lt X (fpRun_subset X n) hf'
      have h2 := ih hf'
      omega
    · rw [fpStep_stuck hf'] at hf
      exact absurd hf hf'

/-- After `|R0|` steps the residual admits no feasible law. -/
theorem FPHyp.terminal_empty (h : FPHyp Pf q C R0 ε H) (F : Finset U) :
    Pf (fpTerminal Pf q C R0 F) = ∅ := by
  refine Set.not_nonempty_iff_eq_empty.mp fun ⟨σ, hσ⟩ => ?_
  have hf : (Pf (fpRun Pf q C R0 F R0.card).1).Nonempty ∧
      (fpRun Pf q C R0 F R0.card).1.Nonempty := ⟨⟨σ, hσ⟩, h.nonempty hσ⟩
  have h1 := h.run_card F _ hf
  have h2 : (fpRun Pf q C R0 F R0.card).1.card = 0 := by omega
  rw [Finset.card_eq_zero] at h2
  exact hf.2.ne_empty h2

/-- An independent set `I ⊆ R0` stays in the residual of the run with decision set `I`. -/
theorem fpRun_indep (I : Finset U) (hI : I ⊆ R0) (hind : ∀ u ∈ I, ∀ w ∈ I, ¬ C u w) (n : ℕ) :
    I ⊆ (fpRun Pf q C R0 I n).1 := by
  classical
  induction n with
  | zero => exact hI
  | succ n ih =>
    rw [fpRun_succ]
    generalize fpRun Pf q C R0 I n = s at ih ⊢
    by_cases hf : (Pf s.1).Nonempty ∧ s.1.Nonempty
    · by_cases hX : fpSel Pf q C s.1 hf.2 ∈ I
      · rw [fpStep_rec hf hX]
        intro w hw
        rw [Finset.mem_sdiff]
        exact ⟨ih hw, fun hn => hind _ hX w hw (mem_fpNbr.mp hn).2⟩
      · rw [fpStep_del hf hX]
        intro w hw
        rw [Finset.mem_erase]
        exact ⟨fun he => hX (he ▸ hw), ih hw⟩
    · rw [fpStep_stuck hf]
      exact ih

/-- The run with decision set the fingerprint replays the run with decision set `I`. -/
theorem fpRun_replay (I : Finset U) (n : ℕ) (hn : n ≤ R0.card) :
    fpRun Pf q C R0 (fpRun Pf q C R0 I R0.card).2 n = fpRun Pf q C R0 I n := by
  classical
  have hFI : (fpRun Pf q C R0 I R0.card).2 ⊆ I := fpRun_snd_subset I R0.card
  have hrec : ∀ m ≤ R0.card, (fpRun Pf q C R0 I m).2 ⊆ (fpRun Pf q C R0 I R0.card).2 :=
    fun m hm => fpRun_snd_mono I hm
  generalize (fpRun Pf q C R0 I R0.card).2 = F at hFI hrec ⊢
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fpRun_succ, fpRun_succ, ih (by omega)]
    have hrec' := hrec (n + 1) hn
    rw [fpRun_succ] at hrec'
    generalize fpRun Pf q C R0 I n = s at hrec' ⊢
    by_cases hf : (Pf s.1).Nonempty ∧ s.1.Nonempty
    · have hiff : fpSel Pf q C s.1 hf.2 ∈ F ↔ fpSel Pf q C s.1 hf.2 ∈ I := by
        refine ⟨fun h1 => hFI h1, fun h1 => hrec' ?_⟩
        rw [fpStep_rec hf h1]
        exact Finset.mem_insert_self _ _
      by_cases hX : fpSel Pf q C s.1 hf.2 ∈ I
      · rw [fpStep_rec hf hX, fpStep_rec hf (hiff.mpr hX)]
      · rw [fpStep_del hf hX, fpStep_del hf (fun h1 => hX (hiff.mp h1))]
    · rw [fpStep_stuck hf, fpStep_stuck hf]

/-- The entropy invariant along a run (Section 3). -/
theorem FPHyp.run_entropy (h : FPHyp Pf q C R0 ε H) (X : Finset U) (n : ℕ) :
    (((fpRun Pf q C R0 X n).2.card : ℝ) - 1) * (-log (1 - ε)) ≤ H ∧
    ((Pf (fpRun Pf q C R0 X n).1).Nonempty →
      ((fpRun Pf q C R0 X n).2.card : ℝ) * (-log (1 - ε)) ≤
        relEnt (fpMinLaw Pf q (fpRun Pf q C R0 X n).1) q) := by
  classical
  have hδ := h.negLog_pos
  induction n with
  | zero =>
    refine ⟨?_, fun hne => ?_⟩
    · simp only [fpRun, Function.iterate_zero, id, Finset.card_empty, Nat.cast_zero]
      nlinarith [h.H_nonneg]
    · simp only [fpRun, Function.iterate_zero, id, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact h.ent_nonneg _ (fpMinLaw_spec (h.comp R0) h.qpos hne).1
  | succ n ih =>
    rw [fpRun_succ]
    have hsR := fpRun_subset (Pf := Pf) (q := q) (C := C) (R0 := R0) X n
    generalize fpRun Pf q C R0 X n = s at ih hsR ⊢
    obtain ⟨ih1, ih2⟩ := ih
    by_cases hf : (Pf s.1).Nonempty ∧ s.1.Nonempty
    · obtain ⟨hρ, hmin⟩ := fpMinLaw_spec (h.comp s.1) h.qpos hf.1
      have hH : relEnt (fpMinLaw Pf q s.1) q ≤ H := h.ent_le _ (h.mono _ _ hsR hρ)
      have hm := ih2 hf.1
      have hmass := h.sel_mass hsR hf.1 hf.2
      by_cases hX : fpSel Pf q C s.1 hf.2 ∈ X
      · rw [fpStep_rec hf hX]
        dsimp only
        generalize fpSel Pf q C s.1 hf.2 = v at hX hmass ⊢
        have hcard : ((insert v s.2).card : ℝ) ≤ s.2.card + 1 := by
          exact_mod_cast Finset.card_insert_le _ _
        have hprod := mul_le_mul_of_nonneg_right hcard hδ.le
        refine ⟨by nlinarith, fun hne => ?_⟩
        obtain ⟨hρ', -⟩ := fpMinLaw_spec (h.comp _) h.qpos hne
        have hρ'R := h.mono _ _ Finset.sdiff_subset hρ'
        have hinc := neg_log_le_relEnt_sub (h.sub s.1) (h.conv s.1) h.qpos hρ hmin hρ'R
          (s.1 \ fpNbr C s.1 v) (fun x hx => h.supp _ _ x hρ' hx)
        have hnn : ∀ x, 0 ≤ fpMinLaw Pf q s.1 x := (h.sub s.1 hρ).1
        have hsplit := Finset.sum_sdiff (f := fpMinLaw Pf q s.1) (fpNbr_subset C s.1 v)
        rw [h.sum_eq_one hρ] at hsplit
        obtain ⟨x, hx⟩ : ∃ x, fpMinLaw Pf q (s.1 \ fpNbr C s.1 v) x ≠ 0 := by
          by_contra hall
          have h0 : ∀ x, fpMinLaw Pf q (s.1 \ fpNbr C s.1 v) x = 0 := fun x => by
            by_contra hx
            exact hall ⟨x, hx⟩
          have h1 := (h.sub _ hρ').2
          simp [h0] at h1
        have hxR := h.supp _ _ x hρ' hx
        have hxpos : 0 < fpMinLaw Pf q s.1 x :=
          pos_of_isMinOn_relEnt (h.sub s.1) (h.conv s.1) h.qpos hρ hmin hρ'R
            (lt_of_le_of_ne ((h.sub _ hρ').1 x) (Ne.symm hx))
        have hpos : 0 < ∑ y ∈ s.1 \ fpNbr C s.1 v, fpMinLaw Pf q s.1 y :=
          lt_of_lt_of_le hxpos (Finset.single_le_sum (fun y _ => hnn y) hxR)
        have hlog : log (∑ y ∈ s.1 \ fpNbr C s.1 v, fpMinLaw Pf q s.1 y) ≤ log (1 - ε) :=
          Real.log_le_log hpos (by linarith)
        linarith
      · rw [fpStep_del hf hX]
        dsimp only
        refine ⟨ih1, fun hne => ?_⟩
        obtain ⟨hρ', -⟩ := fpMinLaw_spec (h.comp _) h.qpos hne
        exact hm.trans (isMinOn_iff.mp hmin _ (h.mono _ _ (Finset.erase_subset _ _) hρ'))
    · rw [fpStep_stuck hf]
      exact ⟨ih1, ih2⟩

/-- `|F| ≤ 1 + ⌈H / (-log (1 - ε))⌉₊`. -/
theorem FPHyp.exists_fingerprint (h : FPHyp Pf q C R0 ε H) (I : Finset U) (hI : I ⊆ R0)
    (hind : ∀ u ∈ I, ∀ w ∈ I, ¬ C u w) :
    ∃ F ⊆ I, I ⊆ fpTerminal Pf q C R0 F ∧ Pf (fpTerminal Pf q C R0 F) = ∅ ∧
      F.card ≤ 1 + ⌈H / (-log (1 - ε))⌉₊ := by
  refine ⟨(fpRun Pf q C R0 I R0.card).2, fpRun_snd_subset I _, ?_, h.terminal_empty _, ?_⟩
  · rw [fpTerminal, fpRun_replay I R0.card le_rfl]
    exact fpRun_indep I hI hind _
  · have hδ := h.negLog_pos
    have h1 := (h.run_entropy I R0.card).1
    have h2 : ((fpRun Pf q C R0 I R0.card).2.card : ℝ) - 1 ≤ H / (-log (1 - ε)) := by
      rw [le_div_iff₀ hδ]
      exact h1
    have h3 := Nat.le_ceil (H / (-log (1 - ε)))
    have h4 : ((fpRun Pf q C R0 I R0.card).2.card : ℝ) ≤
        ((1 + ⌈H / (-log (1 - ε))⌉₊ : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h4

end Generic

section Capped

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {A B : ℝ}

/-- The capped laws (eq:raw-law-caps) on a residual `R`, as a set of vectors on pairs. -/
def cappedLaws (μ : Ω → ℝ) (A B : ℝ) (R : Finset (Ω × Ω)) : Set (Ω × Ω → ℝ) :=
  {σ | IsCappedLaw μ R A B σ}

theorem cappedLaws_subset_stdSimplex (R : Finset (Ω × Ω)) :
    cappedLaws μ A B R ⊆ stdSimplex ℝ (Ω × Ω) :=
  fun _ hσ => ⟨hσ.1, hσ.2.2.1⟩

theorem cappedLaws_mono {R R' : Finset (Ω × Ω)} (hR : R' ⊆ R) :
    cappedLaws μ A B R' ⊆ cappedLaws μ A B R :=
  fun _ hσ => ⟨hσ.1, fun p hp => hσ.2.1 p fun h' => hp (hR h'), hσ.2.2⟩

theorem cappedLaws_supp {R : Finset (Ω × Ω)} {σ : Ω × Ω → ℝ} {x : Ω × Ω}
    (hσ : σ ∈ cappedLaws μ A B R) (hx : σ x ≠ 0) : x ∈ R := by
  by_contra hn
  exact hx (hσ.2.1 x hn)

theorem convex_cappedLaws (R : Finset (Ω × Ω)) : Convex ℝ (cappedLaws μ A B R) := by
  intro σ hσ τ hτ a b ha hb hab
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hσ
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hτ
  refine ⟨fun p => ?_, fun p hp => ?_, ?_, fun x => ?_, fun y => ?_, fun p => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h1 p)) (mul_nonneg hb (k1 p))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2 p hp, k2 p hp, mul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3, k3]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have e : a * (A * μ x) + b * (A * μ x) = A * μ x := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (h4 x) ha, mul_le_mul_of_nonneg_left (k4 x) hb]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have e : a * (A * μ y) + b * (A * μ y) = A * μ y := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (h5 y) ha, mul_le_mul_of_nonneg_left (k5 y) hb]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e : a * (B * (μ p.1 * μ p.2)) + b * (B * (μ p.1 * μ p.2)) = B * (μ p.1 * μ p.2) := by
      rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (h6 p) ha, mul_le_mul_of_nonneg_left (k6 p) hb]

theorem isClosed_cappedLaws (R : Finset (Ω × Ω)) : IsClosed (cappedLaws μ A B R) := by
  have c1 : IsClosed {σ : Ω × Ω → ℝ | ∀ p, 0 ≤ σ p} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)
  have c2 : IsClosed {σ : Ω × Ω → ℝ | ∀ p ∉ R, σ p = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply p) continuous_const
  have c3 : IsClosed {σ : Ω × Ω → ℝ | ∑ p, σ p = 1} :=
    isClosed_eq (continuous_finsetSum _ fun p _ => continuous_apply p) continuous_const
  have c4 : IsClosed {σ : Ω × Ω → ℝ | ∀ x, ∑ y, σ (x, y) ≤ A * μ x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le
      (continuous_finsetSum _ fun y _ => continuous_apply (x, y)) continuous_const
  have c5 : IsClosed {σ : Ω × Ω → ℝ | ∀ y, ∑ x, σ (x, y) ≤ A * μ y} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_le
      (continuous_finsetSum _ fun x _ => continuous_apply (x, y)) continuous_const
  have c6 : IsClosed {σ : Ω × Ω → ℝ | ∀ p, σ p ≤ B * (μ p.1 * μ p.2)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_le (continuous_apply p) continuous_const
  exact c1.inter (c2.inter (c3.inter (c4.inter (c5.inter c6))))

theorem isCompact_cappedLaws (R : Finset (Ω × Ω)) : IsCompact (cappedLaws μ A B R) :=
  (isCompact_stdSimplex ℝ (Ω × Ω)).of_isClosed_subset (isClosed_cappedLaws R)
    (cappedLaws_subset_stdSimplex R)

/-- Left bound: a capped law has nonnegative relative entropy to `μ ⊗ μ`. -/
theorem relEnt_nonneg_of_capped (hμ : ∀ x, 0 < μ x) (hμ1 : ∑ x, μ x = 1)
    {R : Finset (Ω × Ω)} {σ : Ω × Ω → ℝ} (hσ : σ ∈ cappedLaws μ A B R) :
    0 ≤ relEnt σ (fun p => μ p.1 * μ p.2) := by
  have hq1 : ∑ p : Ω × Ω, μ p.1 * μ p.2 = 1 := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, hμ1, mul_one]
  have h1 := neg_log_le_relEnt (ρ := fun p => μ p.1 * μ p.2) (ρ' := σ) Finset.univ
    (fun p => (mul_pos (hμ p.1) (hμ p.2)).le) hσ.1 hσ.2.2.1
    (fun p _ => mul_pos (hμ p.1) (hμ p.2)) (fun p _ => Finset.mem_univ p)
  rw [hq1, Real.log_one, neg_zero] at h1
  exact h1

/-- Right bound: a capped law has relative entropy at most `log B` to `μ ⊗ μ`. -/
theorem relEnt_le_log_of_capped (hμ : ∀ x, 0 < μ x) {R : Finset (Ω × Ω)} {σ : Ω × Ω → ℝ}
    (hσ : σ ∈ cappedLaws μ A B R) :
    relEnt σ (fun p => μ p.1 * μ p.2) ≤ log B := by
  have key : ∀ p, σ p * log (σ p / (μ p.1 * μ p.2)) ≤ σ p * log B := by
    intro p
    have hq : 0 < μ p.1 * μ p.2 := mul_pos (hμ p.1) (hμ p.2)
    rcases (hσ.1 p).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · apply mul_le_mul_of_nonneg_left _ hpos.le
      apply Real.log_le_log (div_pos hpos hq)
      rw [div_le_iff₀ hq]
      exact hσ.2.2.2.2.2 p
  calc relEnt σ (fun p => μ p.1 * μ p.2) = ∑ p, σ p * log (σ p / (μ p.1 * μ p.2)) := rfl
    _ ≤ ∑ p, σ p * log B := Finset.sum_le_sum fun p _ => key p
    _ = log B := by rw [← Finset.sum_mul, hσ.2.2.1, one_mul]

/-- (prop:raw-to-graph, "Entropy-controlled fingerprints", Section 3, with the terminal cut of).
Units are pairs in `R0`; every capped law on `R0` has conflict mass at least `ε`. Then every
independent set `I ⊆ R0` lies in the terminal set `fpTerminal … F` of a fingerprint `F ⊆ I` with
`|F| ≤ 1 + ⌈log B / (-log (1 - ε))⌉₊` (eq:fingerprint-length), the terminal set admits no capped
law, and it is covered by `(S, E₀)` with `μ(S) < 1 / A` and `μ²(E₀) < 1 / B`. -/
theorem fingerprint_capped (μ : Ω → ℝ) (hμ : ∀ x, 0 < μ x) (hμ1 : ∑ x, μ x = 1) {A B ε : ℝ}
    (hA : 0 < A) (hB : 1 ≤ B) (C : Ω × Ω → Ω × Ω → Prop) (R0 : Finset (Ω × Ω))
    (hε : 0 < ε) (hε1 : ε < 1)
    (hconf : ∀ σ, IsCappedLaw μ R0 A B σ → ε ≤ conflictMass C σ)
    (I : Finset (Ω × Ω)) (hI : I ⊆ R0) (hind : ∀ u ∈ I, ∀ w ∈ I, ¬ C u w) :
    ∃ F ⊆ I, I ⊆ fpTerminal (cappedLaws μ A B) (fun p => μ p.1 * μ p.2) C R0 F ∧
      (¬ ∃ σ, IsCappedLaw μ (fpTerminal (cappedLaws μ A B) (fun p => μ p.1 * μ p.2) C R0 F) A B σ) ∧
      F.card ≤ 1 + ⌈log B / (-log (1 - ε))⌉₊ ∧
      ∃ S : Finset Ω, ∃ E₀ ⊆ fpTerminal (cappedLaws μ A B) (fun p => μ p.1 * μ p.2) C R0 F,
        ∑ x ∈ S, μ x < 1 / A ∧ ∑ p ∈ E₀, μ p.1 * μ p.2 < 1 / B ∧
        ∀ p ∈ fpTerminal (cappedLaws μ A B) (fun p => μ p.1 * μ p.2) C R0 F,
          p.1 ∈ S ∨ p.2 ∈ S ∨ p ∈ E₀ := by
  have h : FPHyp (cappedLaws μ A B) (fun p => μ p.1 * μ p.2) C R0 ε (log B) :=
    { sub := fun R => cappedLaws_subset_stdSimplex R
      comp := fun R => isCompact_cappedLaws R
      conv := fun R => convex_cappedLaws R
      mono := fun _ _ hR => cappedLaws_mono hR
      supp := fun _ _ _ hσ hx => cappedLaws_supp hσ hx
      qpos := fun p => mul_pos (hμ p.1) (hμ p.2)
      eps_pos := hε
      eps_lt := hε1
      H_nonneg := Real.log_nonneg hB
      conf := fun σ hσ => hconf σ hσ
      ent_nonneg := fun _ hσ => relEnt_nonneg_of_capped hμ hμ1 hσ
      ent_le := fun _ hσ => relEnt_le_log_of_capped hμ hσ }
  obtain ⟨F, hFI, hIT, hT, hcard⟩ := h.exists_fingerprint I hI hind
  have hno : ¬ ∃ σ, IsCappedLaw μ (fpTerminal (cappedLaws μ A B) (fun p => μ p.1 * μ p.2) C R0 F)
      A B σ := by
    rintro ⟨σ, hσ⟩
    have hmem : σ ∈ cappedLaws μ A B
        (fpTerminal (cappedLaws μ A B) (fun p => μ p.1 * μ p.2) C R0 F) := hσ
    rw [hT] at hmem
    exact hmem
  exact ⟨F, hFI, hIT, hno, hcard,
    terminal_cut_paper μ (fun x => (hμ x).le) _ hA (by linarith) hno⟩

/-- The hypotheses of `fingerprint_capped` are satisfiable (a fixed instance, a regression guard):
`Ω = Fin 1`, `μ = 1`, `A = B = 1`, `R0 = univ`, `C` total, `ε = 1 / 2`, `I = ∅`. -/
theorem fingerprint_capped_hyps_witness :
    ∃ (μ : Fin 1 → ℝ) (A B ε : ℝ) (C : Fin 1 × Fin 1 → Fin 1 × Fin 1 → Prop)
      (R0 I : Finset (Fin 1 × Fin 1)),
      (∀ x, 0 < μ x) ∧ ∑ x, μ x = 1 ∧ 0 < A ∧ 1 ≤ B ∧ 0 < ε ∧ ε < 1 ∧
      (∀ σ, IsCappedLaw μ R0 A B σ → ε ≤ conflictMass C σ) ∧ I ⊆ R0 ∧
      (∀ u ∈ I, ∀ w ∈ I, ¬ C u w) := by
  refine ⟨fun _ => 1, 1, 1, 1 / 2, fun _ _ => True, Finset.univ, ∅, fun _ => one_pos, by simp,
    one_pos, le_rfl, by norm_num, by norm_num, fun σ hσ => ?_, Finset.empty_subset _,
    fun u hu => absurd hu (Finset.notMem_empty u)⟩
  have h1 : ∑ p, σ p = 1 := hσ.2.2.1
  simp only [conflictMass, if_true]
  rw [← Finset.sum_mul_sum, h1]
  norm_num

end Capped

end HadwigerAndPlane
