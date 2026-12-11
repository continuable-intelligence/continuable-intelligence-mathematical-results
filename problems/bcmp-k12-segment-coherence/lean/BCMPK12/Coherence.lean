import BCMPK12.Paths

/-!
# The residuals of the composed strategy are functions of the segment residuals

* `lnd_append_of_noTop`, `suf_append_of_noTop`: appending a list with no edge of label `Fin.last 2`
  keeps the last landing and extends the suffix; `lnd_append_of_top`, `suf_append_of_top`:
  appending a list with such an edge forgets everything before it.
* `residual_sigmaStar_eq`: two lists with the same end position and the same segment residual
  `segResidual τ (lnd h) (suf h)` have the same residual of `sigmaStar τ`.
* `residualIndex_sigmaStar_le`: the residual index of `sigmaStar τ` at `u` is at most the coherence
  `coh τ u`.
-/

set_option autoImplicit false

namespace BCMPK12

open BCMP BCMPK8

variable {D Q : Type} {A : Arena D Q (Fin 3)}

/-! ## Last landing and suffix of a concatenation -/

section Split

theorem topSplit_append_of_noTop (h c : List A.Edge) (hc : ∀ x ∈ c, x.label ≠ Fin.last 2) :
    BCMPK10.topSplit (h ++ c) = ((BCMPK10.topSplit h).1, (BCMPK10.topSplit h).2 ++ c) := by
  rcases hs : (BCMPK10.topSplit h).1 with _ | e
  · obtain ⟨h1, h2⟩ := BCMPK10.topSplit_none hs
    rw [h1, BCMPK10.topSplit_of_noTop]
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h2 x hx
    · exact hc x hx
  · obtain ⟨hl, ⟨a, ha⟩, hg⟩ := BCMPK10.topSplit_some hs
    conv_lhs => rw [ha]
    rw [List.append_assoc, List.cons_append, BCMPK10.topSplit_append_cons _ _ _ hl]
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hg x hx
    · exact hc x hx

theorem topSplit_append_of_top (h c : List A.Edge) {e : A.Edge}
    (hc : (BCMPK10.topSplit c).1 = some e) :
    BCMPK10.topSplit (h ++ c) = BCMPK10.topSplit c := by
  obtain ⟨hl, ⟨a, ha⟩, hg⟩ := BCMPK10.topSplit_some hc
  have h1 : BCMPK10.topSplit c = (some e, (BCMPK10.topSplit c).2) := by
    rw [← hc]
  rw [h1]
  conv_lhs => rw [ha]
  rw [← List.append_assoc, BCMPK10.topSplit_append_cons _ _ _ hl hg]

theorem lnd_append_of_noTop (h c : List A.Edge) (hc : ∀ x ∈ c, x.label ≠ Fin.last 2) :
    lnd (h ++ c) = lnd h := by
  simp only [lnd, BCMPK10.landing, topSplit_append_of_noTop h c hc]

theorem suf_append_of_noTop (h c : List A.Edge) (hc : ∀ x ∈ c, x.label ≠ Fin.last 2) :
    BCMPK10.suf (h ++ c) = BCMPK10.suf h ++ c := by
  simp only [BCMPK10.suf, topSplit_append_of_noTop h c hc]

theorem lnd_append_of_top (h c : List A.Edge) {e : A.Edge}
    (hc : (BCMPK10.topSplit c).1 = some e) : lnd (h ++ c) = lnd c := by
  simp only [lnd, BCMPK10.landing, topSplit_append_of_top h c hc]

theorem suf_append_of_top (h c : List A.Edge) {e : A.Edge}
    (hc : (BCMPK10.topSplit c).1 = some e) : BCMPK10.suf (h ++ c) = BCMPK10.suf c := by
  simp only [BCMPK10.suf, topSplit_append_of_top h c hc]

end Split

/-! ## Residuals of `sigmaStar τ` -/

section Residual

variable (τ : SegStrategy A)

/-- The move of `sigmaStar τ` after `h` is the move of `τ` at `lnd h` after `suf h`. -/
theorem sigmaStar_move (h : List A.Edge) (ho : A.owner (A.endPos h) = .eve) :
    (sigmaStar τ).move h ho = τ.move (lnd h) (BCMPK10.suf h) := rfl

/-- On a continuation `c` from the end of `h`, the segment residual after `h` is the move of `τ` at
`lnd h` after `suf h ++ c`. -/
theorem segResidual_apply {h : List A.Edge} {c : List A.Edge}
    (hp : IsPathFrom A (A.endPos h) c) (ho : A.owner (endFrom A (A.endPos h) c) = .eve) :
    segResidual τ (lnd h) (BCMPK10.suf h) c = some (τ.move (lnd h) (BCMPK10.suf h ++ c)) := by
  classical
  have he := endFrom_lnd_suf h
  simp only [segResidual]
  rw [if_pos (by rw [he]; exact ⟨hp, ho⟩)]

/-- **Equal segment residuals give equal residuals of `sigmaStar τ`.** -/
theorem residual_sigmaStar_eq {h h' : List A.Edge} (hu : A.endPos h = A.endPos h')
    (hr : segResidual τ (lnd h) (BCMPK10.suf h) = segResidual τ (lnd h') (BCMPK10.suf h')) :
    residual (sigmaStar τ) h = residual (sigmaStar τ) h' := by
  refine (residual_eq_iff (sigmaStar τ) hu).2 fun c hp ho => ?_
  rw [sigmaStar_move, sigmaStar_move]
  rcases hs : (BCMPK10.topSplit c).1 with _ | e
  · have hc := (BCMPK10.topSplit_none hs).2
    rw [lnd_append_of_noTop h c hc, suf_append_of_noTop h c hc, lnd_append_of_noTop h' c hc,
      suf_append_of_noTop h' c hc]
    have e1 := segResidual_apply τ hp ho
    have e2 := segResidual_apply τ (h := h') (by rw [← hu]; exact hp) (by rw [← hu]; exact ho)
    rw [hr, e2] at e1
    exact (Option.some.inj e1).symm
  · rw [lnd_append_of_top h c hs, suf_append_of_top h c hs, lnd_append_of_top h' c hs,
      suf_append_of_top h' c hs]

/-- **The residual index of `sigmaStar τ` is at most the coherence of `τ`.** -/
theorem residualIndex_sigmaStar_le (u : Pos D Q) :
    residualIndex (sigmaStar τ) u ≤ coh τ u := by
  classical
  set S := {r | ∃ h : List A.Edge, BCMPK8.IsSigmaHistory A (sigmaStar τ) h ∧ A.endPos h = u ∧
    segResidual τ (lnd h) (BCMPK10.suf h) = r} with hS
  let F : (List A.Edge → Option A.Edge) → (List A.Edge → Option A.Edge) := fun s =>
    if hs : s ∈ S then residual (sigmaStar τ) (Classical.choose hs) else s
  have hsub : residuals (sigmaStar τ) u ⊆ F '' S := by
    rintro r ⟨h, hh, hu, rfl⟩
    have hmem : segResidual τ (lnd h) (BCMPK10.suf h) ∈ S := ⟨h, hh, hu, rfl⟩
    refine ⟨_, hmem, ?_⟩
    simp only [F, dif_pos hmem]
    obtain ⟨-, hu', hr⟩ := Classical.choose_spec hmem
    exact residual_sigmaStar_eq τ (hu'.trans hu.symm) hr
  exact (Set.encard_le_encard hsub).trans (Set.encard_image_le F S)

end Residual

end BCMPK12
