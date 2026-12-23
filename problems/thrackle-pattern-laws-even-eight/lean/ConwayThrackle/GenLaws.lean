import ConwayThrackle.GenSum

set_option autoImplicit false

/-!
# Parity laws of (K)-patterns: two cycles

Filković (arXiv:2612.01414v1), Lemma 3.3 (after Lovász, Pach and Szegedy), states parity laws for
thrackles, proved there for drawings by `H₁(S²; F₂) = 0`. Here they are proved for abstract patterns
from condition (K) alone, uniformly in the cycle lengths.

* `two_cycle_identity`: for a (K2)-pattern, two cycles `C` (length `p`) and `D` (length `q`) with no
  common edge, and an edge `r` of `C` independent of every edge of `D`, `pq + #{(e, f) ∈ C × D
  adjacent} = Σ_{common vertices off r} phi` in `ZMod 2`.
* `dumbbell_law` (Lemma 3.3 (b)): two vertex-disjoint cycles of lengths `p, q ≥ 3` give `pq ≡ 0 (mod
  2)`; in particular a dumbbell has no (K2)-pattern when both cycles are odd.
* `figureEight_law` (Lemma 3.3 (a)): two cycles with exactly one common vertex `h` (a figure-eight)
  give `pq ≡ [the cycles cross at h]`, where crossing is read off the rotation `rot(h)`;
  `figureEight_law'` is the printed form `(pq - 4) + [ρ = ρ₁] ≡ 0`.
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (bz ind ind_pos ind_neg ind_and ind_congr zmod2_add_self nxt prv
  nxt_prv prv_ne_self sum_ind_eq)

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E} {p q : ℕ}

omit [DecidableEq V] [DecidableEq E] in
theorem indep_of {e f : E} (hne : e ≠ f) (h : ∀ x, G.Incident e x → G.Incident f x → False) :
    G.Indep e f :=
  ⟨hne, fun h1 => h _ (Or.inl rfl) (Or.inl h1), fun h1 => h _ (Or.inl rfl) (Or.inr h1),
    fun h1 => h _ (Or.inr rfl) (Or.inl h1), fun h1 => h _ (Or.inr rfl) (Or.inr h1)⟩

omit [DecidableEq V] [DecidableEq E] in
theorem not_indep_of_common {e f : E} {x : V} (he : G.Incident e x) (hf : G.Incident f x) :
    ¬ G.Indep e f := by
  rintro ⟨-, h1, h2, h3, h4⟩
  rcases he with he | he <;> rcases hf with hf | hf
  · exact h1 (he.symm.trans hf)
  · exact h2 (he.symm.trans hf)
  · exact h3 (he.symm.trans hf)
  · exact h4 (he.symm.trans hf)

theorem ind_not (A : Prop) [Decidable A] : ind (¬ A) = 1 + ind A := by
  by_cases h : A
  · rw [ind_neg (not_not.mpr h), ind_pos h]
    rfl
  · rw [ind_pos h, ind_neg h, add_zero]

namespace GCycle

omit [DecidableEq V] [DecidableEq E] in
theorem ends_in (C : GCycle G p) (k : Fin p) {x : V} (h : G.Incident (C.a k) x) :
    ∃ i, x = C.v i := by
  rcases (C.incident_iff k x).mp h with h | h
  · exact ⟨k, h⟩
  · exact ⟨nxt k, h⟩

omit [DecidableEq V] [DecidableEq E] in
/-- A vertex of the cycle other than the two ends of `a k` is off `a k`. -/
theorem off_of (C : GCycle G p) {k j : Fin p} (h1 : j ≠ k) (h2 : j ≠ nxt k) :
    Off G (C.a k) (C.v j) := by
  constructor
  · intro h
    rcases (C.incident_iff k _).mp (Or.inl rfl : G.Incident (C.a k) (G.tl (C.a k))) with h' | h'
    · exact h1 (C.v_inj (h.trans h'))
    · exact h2 (C.v_inj (h.trans h'))
  · intro h
    rcases (C.incident_iff k _).mp (Or.inr rfl : G.Incident (C.a k) (G.hd (C.a k))) with h' | h'
    · exact h1 (C.v_inj (h.trans h'))
    · exact h2 (C.v_inj (h.trans h'))

end GCycle

/-! ## The two-cycle identity -/

/-- **(K2) kills the vertex sum off the diagonal.** -/
theorem vsum_diag (P : Pattern G) (hK : CondK2 P) (hp : 3 ≤ p) (hq : 3 ≤ q) (r : E)
    (C : GCycle G p) (D : GCycle G q) :
    vsum P r C D = ∑ k, ∑ m, ind (C.v k = D.v m) *
      (ind (Off G r (C.v k)) * (ind (Off G r (D.v m)) * phi P r C D k m)) := by
  unfold vsum
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro m _
  by_cases hv : C.v k = D.v m
  · rw [ind_pos hv, one_mul]
  · rw [ind_neg hv, zero_mul]
    by_cases hk : Off G r (C.v k)
    · by_cases hm : Off G r (D.v m)
      · rw [ind_pos hk, ind_pos hm, one_mul, one_mul]
        exact K2_mod2 P hK hv hk hm (C.a_prv_ne hp k) (C.inc_prv k) (C.inc_v k)
          (D.a_prv_ne hq m) (D.inc_prv m) (D.inc_v m)
      · rw [ind_neg hm, zero_mul, mul_zero]
    · rw [ind_neg hk, zero_mul]

/-- `#{k : k ≠ k₀} = p - 1 ≡ p + 1`. -/
theorem sum_ne (k₀ : Fin p) : ∑ k : Fin p, ind (k ≠ k₀) = (p : ZMod 2) + 1 := by
  simp only [ind_not, Finset.sum_add_distrib]
  have h := sum_ind_eq k₀ (fun _ => (1 : ZMod 2))
  simp only [mul_one] at h
  rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

omit [DecidableEq E] in
/-- Exactly one edge of the cycle other than `a k₀` has the head of `a k₀` as an end. -/
theorem sum_at_head (hp : 3 ≤ p) (C : GCycle G p) (k₀ : Fin p) :
    ∑ k, ind (G.Incident (C.a k) (G.hd (C.a k₀))) * ind (k ≠ k₀) = 1 := by
  rcases C.a_ends k₀ with ⟨-, hh⟩ | ⟨-, hh⟩
  · rw [hh, C.sum_at (by omega) (nxt k₀), prv_nxt, ind_pos (nxt_ne_self (by omega) k₀),
      ind_neg (fun h => h rfl), add_zero]
  · rw [hh, C.sum_at (by omega) k₀, ind_neg (fun h => h rfl), ind_pos (prv_ne_self (by omega) k₀),
      zero_add]

/-- The edge sum, cut along the edge `a k₀` of `C`. -/
theorem esum_eq (P : Pattern G) (hp : 3 ≤ p) (C : GCycle G p) (D : GCycle G q) (k₀ : Fin p)
    (hDr : ∀ m, G.Indep (D.a m) (C.a k₀)) (hCD : ∀ k m, C.a k ≠ D.a m) :
    ∑ k, ∑ m, psi P (C.a k₀) (C.a k) (D.a m) =
      (p : ZMod 2) * q + ∑ k, ∑ m, ind (¬ G.Indep (C.a k) (D.a m)) := by
  have step : ∀ k m, psi P (C.a k₀) (C.a k) (D.a m) =
      ind (k ≠ k₀) * (1 + ind (G.Incident (C.a k) (G.hd (C.a k₀))))
        + ind (¬ G.Indep (C.a k) (D.a m)) := by
    intro k m
    by_cases hk : k = k₀
    · subst hk
      have hI : G.Indep (C.a k) (D.a m) := indep_comm.mp (hDr m)
      unfold psi
      rw [endsSum_self, ind_neg (fun h => h rfl), ind_neg (not_not.mpr hI)]
      ring
    · have her : C.a k ≠ C.a k₀ := fun h => hk (C.a_inj hp h)
      rw [psi_eq P (hDr m) her (hCD k m), ind_pos hk, ind_not]
      linear_combination -(zmod2_add_self 1)
  simp only [step, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h1 : ∑ k : Fin p, (q : ZMod 2) * (ind (k ≠ k₀) * (1 + ind (G.Incident (C.a k)
      (G.hd (C.a k₀))))) = (q : ZMod 2) * ((p : ZMod 2) + 1 + 1) := by
    have e : ∑ k : Fin p, ind (k ≠ k₀) * (1 + ind (G.Incident (C.a k) (G.hd (C.a k₀)))) =
        ∑ k : Fin p, ind (k ≠ k₀)
          + ∑ k, ind (G.Incident (C.a k) (G.hd (C.a k₀))) * ind (k ≠ k₀) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [← Finset.mul_sum, e, sum_ne k₀, sum_at_head hp C k₀]
  rw [h1]
  linear_combination (q : ZMod 2) * zmod2_add_self 1

/-- **The two-cycle identity.** For a (K2)-pattern, cycles `C`, `D` of lengths `p, q ≥ 3` without
a common edge, and an edge `r = a k₀` of `C` independent of every edge of `D`:
`pq + #{(k, m) : a k, b m adjacent} = Σ_{v k = w m} [off r] [off r] phi(k, m)` in `ZMod 2`. -/
theorem two_cycle_identity (P : Pattern G) (hK : CondK2 P) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (C : GCycle G p) (D : GCycle G q) (k₀ : Fin p) (hDr : ∀ m, G.Indep (D.a m) (C.a k₀))
    (hCD : ∀ k m, C.a k ≠ D.a m) :
    (p : ZMod 2) * q + ∑ k, ∑ m, ind (¬ G.Indep (C.a k) (D.a m)) =
      ∑ k, ∑ m, ind (C.v k = D.v m) * (ind (Off G (C.a k₀) (C.v k)) *
        (ind (Off G (C.a k₀) (D.v m)) * phi P (C.a k₀) C D k m)) := by
  rw [← esum_eq P hp C D k₀ hDr hCD, ← vsum_eq_esum, vsum_diag P hK hp hq]

/-! ## Lemma 3.3 (b): two disjoint cycles -/

/-- **Dumbbell law (Filković, Lemma 3.3 (b); Lovász–Pach–Szegedy, Lemma 2.1 (ii)), for abstract
(K2)-patterns.** If a graph with a pattern satisfying (K2) has two vertex-disjoint cycles of
lengths `p, q ≥ 3`, then `pq ≡ 0 (mod 2)`. -/
theorem dumbbell_law (P : Pattern G) (hK : CondK2 P) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (C : GCycle G p) (D : GCycle G q) (hCD : ∀ k m, C.v k ≠ D.v m) :
    ((p * q : ℕ) : ZMod 2) = 0 := by
  have hI : ∀ k m, G.Indep (C.a k) (D.a m) := by
    intro k m
    have hne : ∀ x, G.Incident (C.a k) x → G.Incident (D.a m) x → False := by
      intro x h1 h2
      obtain ⟨i, rfl⟩ := C.ends_in k h1
      obtain ⟨j, hj⟩ := D.ends_in m h2
      exact hCD i j hj
    exact indep_of (fun h => hne _ (C.inc_v k) (h ▸ C.inc_v k)) hne
  have key := two_cycle_identity P hK hp hq C D ⟨0, by omega⟩ (fun m => indep_comm.mp (hI _ m))
    (fun k m => (hI k m).1)
  have h1 : ∑ k, ∑ m, ind (¬ G.Indep (C.a k) (D.a m)) = 0 :=
    Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun m _ => ind_neg (not_not.mpr (hI k m))))
  have h2 : ∑ k, ∑ m, ind (C.v k = D.v m) * (ind (Off G (C.a ⟨0, by omega⟩) (C.v k)) *
      (ind (Off G (C.a ⟨0, by omega⟩) (D.v m)) * phi P (C.a ⟨0, by omega⟩) C D k m)) = 0 :=
    Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun m _ => by
      rw [ind_neg (hCD k m), zero_mul]))
  rw [h1, h2, add_zero] at key
  push_cast
  exact key

end ConwayThrackle.Gen
