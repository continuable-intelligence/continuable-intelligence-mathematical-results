import BCMPK14.Word

/-!
# `H_s^pub` belongs to the class

`reached_inv`: at every position reached from `(ε, q)`,
* at `q`: if the node ends in a request letter `c_{2k−1}`, then `k ≤ λ(w)`;
* at `p`: the node ends in a request letter `c_{2j−1}`.
Hence a filler does not raise the bound (by Lemma 7 (a) of the note, a change of the bound at a
filler completes a pair `c_{2k−1} d` whose first letter ends the node, and `k ≤ λ(w)`), and
`isPublicBound` follows.
-/

set_option autoImplicit false

namespace BCMPK14

open BCMP

section History

variable {D Q Λ : Type} {A : Arena D Q Λ}

theorem endPos_append_single (h : List A.Edge) (e : A.Edge) :
    A.endPos (h ++ [e]) = e.target := by
  simp [Arena.endPos]

/-- A history with one more edge: the prefix is a history and the edge starts at its end. -/
theorem IsHistory.of_append_single {h : List A.Edge} {e : A.Edge}
    (hh : A.IsHistory (h ++ [e])) : A.IsHistory h ∧ e.src = A.endPos h := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have := hh i (by simp; omega)
    simpa [List.getElem_append_left hi, List.take_append_of_le_length hi.le] using this
  · have := hh h.length (by simp)
    simpa using this

end History

variable {s : ℕ} {hs : 0 < s}

/-- The invariant of reached positions. -/
def PInv (s : ℕ) (hs : 0 < s) : Pos (Fin (2 * s)) PState → Prop
  | (w, .q) => ∀ (u : List (Fin (2 * s))) (k : Fin s), w = u ++ [reqDir k] → k ≤ pubBound s hs w
  | (w, .p) => ∃ (u : List (Fin (2 * s))) (j : Fin s), w = u ++ [reqDir j]

theorem eq_req_of_append {w u : List (Fin (2 * s))} {d : Fin (2 * s)} {k : Fin s}
    (h : w ++ [d] = u ++ [reqDir k]) : w = u ∧ d = reqDir k := by
  have := List.append_inj' h rfl
  exact ⟨this.1, List.singleton_inj.mp this.2⟩

theorem le_of_val_zero {k j : Fin s} (h : k.val = 0) : k ≤ j := by
  rw [Fin.le_def]
  omega

/-- The invariant is preserved by every edge. -/
theorem pinv_step {x : Pos (Fin (2 * s)) PState} {l : Fin 3} {d : Fin (2 * s)} {t : PState}
    (hx : PInv s hs x) (he : PEdge s hs x l d t) : PInv s hs (x.1 ++ [d], t) := by
  obtain ⟨w, _ | _⟩ := x
  · -- at `p`: the direction is `c_{2j}` or `c_1`, the target is `q`
    have hd : (d.val % 2 = 1 ∨ d.val = 0) ∧ t = .q := by
      rcases he with ⟨j, -, ht, ⟨-, hd⟩ | ⟨-, hd⟩⟩ | ⟨-, -, hd, ht⟩
      · exact ⟨Or.inl (by omega), ht⟩
      · exact ⟨Or.inr hd, ht⟩
      · exact ⟨Or.inr hd, ht⟩
    obtain ⟨hd, rfl⟩ := hd
    intro u k hk
    obtain ⟨-, rfl⟩ := eq_req_of_append hk
    apply le_of_val_zero
    simp only [reqDir] at hd
    omega
  · obtain ⟨-, ⟨hd, rfl⟩ | ⟨j, hd, rfl⟩⟩ := he
    · -- a filler
      intro u k hk
      obtain ⟨rfl, rfl⟩ := eq_req_of_append hk
      rcases Nat.eq_zero_or_pos k.val with hk0 | hk0
      · exact le_of_val_zero hk0
      · have hle : k ≤ pubBound s hs w := by
          rw [Fin.le_def]
          simp only [reqDir] at hd
          omega
        rcases List.eq_nil_or_concat w with rfl | ⟨v, a, rfl⟩
        · rw [List.nil_append, pubBound_single]
          exact hle
        · rw [List.concat_eq_append] at hle ⊢
          rw [pubBound_append_noPair (pairLevel_req_right a (Nat.pos_iff_ne_zero.mp hk0))]
          exact hle
    · -- a request
      exact ⟨w, j, by rw [show d = reqDir j from Fin.ext hd]⟩

/-- Every position reached from `(ε, q)` satisfies the invariant. -/
theorem reached_inv (h : List (HsPub s hs).arena.Edge) (hh : (HsPub s hs).arena.IsHistory h) :
    PInv s hs ((HsPub s hs).arena.endPos h) := by
  induction h using List.reverseRecOn with
  | nil =>
    intro u k hk
    exact absurd hk.symm (by simp)
  | append_singleton h e ih =>
    obtain ⟨hh', hsrc⟩ := IsHistory.of_append_single hh
    rw [endPos_append_single]
    have hl := e.legal
    have hinv := ih hh'
    rw [← hsrc] at hinv
    exact pinv_step hinv hl

theorem getLast_req (u : List (Fin (2 * s))) (j : Fin s) :
    (u ++ [reqDir j]).getLast?.map Fin.val = some (2 * j.val) := by
  simp [reqDir]

/-- `H_s^pub` belongs to the class, with the bound `λ = pubBound s hs`. -/
theorem isPublicBound (s : ℕ) (hs : 0 < s) : IsPublicBound (HsPub s hs) .p (pubBound s hs) where
  owner := by
    rintro ⟨w, _ | _⟩
    · exact iff_of_true rfl rfl
    · exact iff_of_false (by simp [HsPub, POwner]) (by simp)
  winning := rfl
  adam := by
    intro h hh hne l d t he
    have hinv := reached_inv h hh
    change PEdge s hs _ l d t at he
    generalize (HsPub s hs).arena.endPos h = x at hinv hne he ⊢
    obtain ⟨w, st⟩ := x
    cases st with
    | p => exact absurd rfl hne
    | q =>
      obtain ⟨hl, ⟨hd, rfl⟩ | ⟨j, -, rfl⟩⟩ := he
      · refine ⟨hl, fun _ => ⟨hd, ?_⟩⟩
        by_cases hc : pubBound s hs (w ++ [d]) = pubBound s hs w
        · exact hc.le
        · obtain ⟨u, k, hw, -, hk⟩ := lambda_change hc
          rw [hk]
          exact hinv u k hw
      · exact ⟨hl, fun h' => absurd rfl h'⟩
  eve := by
    intro h hh hp
    have hinv := reached_inv h hh
    generalize (HsPub s hs).arena.endPos h = x at hinv hp ⊢
    obtain ⟨w, st⟩ := x
    simp only at hp
    subst hp
    obtain ⟨u, j, rfl⟩ := hinv
    refine ⟨u, j, rfl, ⟨.q, by simp, Or.inl ⟨j, getLast_req u j, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩,
      ⟨.q, by simp, Or.inl ⟨j, getLast_req u j, rfl, Or.inr ⟨rfl, rfl⟩⟩⟩, ?_, ?_⟩
    · rw [show u ++ [reqDir j, ansDir j] = u ++ [reqDir j] ++ [ansDir j] by simp]
      exact pubBound_append_pair (pairLevel_req_ans j)
    · rw [show u ++ [reqDir j, firstDir j] = u ++ [reqDir j] ++ [firstDir j] by simp]
      exact pubBound_append_pair (pairLevel_req_first j)

end BCMPK14
