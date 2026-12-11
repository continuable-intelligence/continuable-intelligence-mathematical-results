import PartitionDiameter.Full

/-!
# Two printed forms

The lemma on groups of identical layers with the hypothesis "at least two cycles" in place of a
`Frame`, and the girth hypothesis for directed cycles in place of closed walks.
-/

set_option autoImplicit false

namespace PartitionPolytope

open Equiv Equiv.Perm Finset

/-- Lemma `lem:group` of the note as printed. -/
theorem group_layers {V : Type*} [Fintype V] {F : Perm V} (hF : ∀ v, F v ≠ v)
    (h2 : ∃ u v, ¬ F.SameCycle u v) {Λ : Type*} [Fintype Λ]
    (hΛ : 2 * Fintype.card Λ = 3 * 2 ^ Fintype.card V) :
    Within (Prod.snd : Λ × V → V) (fun z => F z.2) (2 * 2 ^ Fintype.card V) := by
  classical
  obtain ⟨A, hA⟩ := exists_isTransversal F
  obtain ⟨u, v, huv⟩ := h2
  obtain ⟨x, hx, hxu⟩ := hA.2.1 u (hF u)
  obtain ⟨y, hy, hyv⟩ := hA.2.1 v (hF v)
  have hn : A.Nontrivial := ⟨x, hx, y, hy, fun e => huv (hxu.symm.trans (e ▸ hyv))⟩
  obtain ⟨τ, hτ, hfix, -, -⟩ := hA.exists_cycle
  choose root hr1 hr2 using fun v => hA.2.1 v (hF v)
  let D : Frame F := ⟨A, root, τ, hF, hr1, hr2, hA.2.2, hτ, hfix, fun a ha => hτ.apply_ne hn ha⟩
  have hne : Nonempty V := ⟨u⟩
  exact D.layers hΛ

theorem wk_to_seq {β : Type*} {R : β → β → Prop} : ∀ {m : ℕ} {u v : β}, Wk R m u v →
    ∃ c : ℕ → β, c 0 = u ∧ c m = v ∧ ∀ i < m, R (c i) (c (i + 1))
  | 0, u, v, h => ⟨fun _ => u, rfl, h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | m + 1, u, v, ⟨w, hw, h⟩ => by
    obtain ⟨c, h0, hm, hc⟩ := wk_to_seq h
    refine ⟨fun i => Nat.casesOn i u c, rfl, hm, fun i hi => ?_⟩
    cases i with
    | zero => simpa [h0] using hw
    | succ i => exact hc i (by omega)

theorem wk_of_seq {β : Type*} {R : β → β → Prop} (c : ℕ → β) : ∀ (m a : ℕ),
    (∀ i < m, R (c (a + i)) (c (a + i + 1))) → Wk R m (c a) (c (a + m))
  | 0, _, _ => rfl
  | m + 1, a, h => ⟨c (a + 1), h 0 (by omega), by
      have := wk_of_seq c m (a + 1) fun i hi => by
        have := h (i + 1) (by omega)
        rwa [show a + (i + 1) = a + 1 + i by omega] at this
      rwa [show a + 1 + m = a + (m + 1) by omega] at this⟩

/-- No directed cycle (distinct vertices) shorter than `g` gives `NoShort`. -/
theorem noShort_of_cycles {β : Type*} {R : β → β → Prop} {g : ℕ}
    (h : ∀ (k : ℕ) (c : ℕ → β), 0 < k → (∀ i < k, R (c i) (c (i + 1))) → c k = c 0 →
      (∀ i < k, ∀ j < k, c i = c j → i = j) → g ≤ k) : NoShort R g := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm hg v hw
  obtain ⟨c, h0, h1, hc⟩ := wk_to_seq hw
  by_cases hinj : ∀ i < m, ∀ j < m, c i = c j → i = j
  · exact absurd (h m c hm hc (h1.trans h0.symm) hinj) (by omega)
  push Not at hinj
  have key : ∀ i j, i < j → j < m → c i = c j → False := fun i j hij hj e => by
    have := wk_of_seq (R := R) c (j - i) i fun l hl => hc (i + l) (by omega)
    rw [show i + (j - i) = j by omega, ← e] at this
    exact ih (j - i) (by omega) (by omega) (by omega) _ this
  obtain ⟨i, hi, j, hj, e, hne⟩ := hinj
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  exacts [key i j hl hj e, key j i hl hi e.symm]

end PartitionPolytope
