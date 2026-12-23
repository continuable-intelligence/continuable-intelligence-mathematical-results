import ConwayThrackle.GenLaws

set_option autoImplicit false

/-!
# The figure-eight law of (K)-patterns

Filković (arXiv:2612.01414v1), Lemma 3.3 (a) (after Lovász, Pach and Szegedy, Lemma 2.2): for a
figure-eight with cycle lengths `p, q ≥ 3` and rotation system `ρ`, `(pq - 4) + [ρ = ρ₁] ≡ 0 (mod
2)`, where in `ρ₁` the two cycles cross at the common vertex. Proved here for abstract patterns from
(K1) and (K2), uniformly in `p` and `q`: cut along the edge after the hub; (K2) removes every vertex
pair except the hub with itself (`two_cycle_identity`), and (K1) turns the order of the four hub leg
ends into the rotation at the hub (`k1_between`).
-/

namespace ConwayThrackle.Gen

open ConwayThrackle.RankParity (bz ind ind_pos ind_neg ind_and ind_congr zmod2_add_self nxt prv
  nxt_prv prv_ne_self sum_ind_eq)

variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : DGraph V E} {p q : ℕ}

/-- **(K1) as an equation.** For distinct edges `a, b, c` at a vertex `z` off `r`:
`[E(b, z) ∈ (E(a, z), E(c, z))] = [a, b, c occur in this order in rot(z)]`. -/
theorem k1_between (P : Pattern G) (hK1 : CondK1 P) {r : E} {z : V} (hz : Off G r z) {a b c : E}
    (ha : G.Incident a z) (hb : G.Incident b z) (hc : G.Incident c z) (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) :
    between P r (legEnd P r b z) (legEnd P r a z) (legEnd P r c z) = P.rot z a b c := by
  cases h : P.rot z a b c
  · have h' : P.rot z c b a = true :=
      (P.rot_total z a b c ha hb hc hab hbc hac).resolve_left (by simp [h])
    have k := hK1 r z hz.1 hz.2 c b a h'
    have fl := between_flip P r (legEnd_valid P hb hz) (legEnd_valid P ha hz)
      (legEnd_valid P hc hz) (legEnd_ne_lab P (Ne.symm hab)) (legEnd_ne_lab P hbc)
      (legEnd_ne_lab P hac)
    rw [k, RankParity.bz_true] at fl
    cases hb' : between P r (legEnd P r b z) (legEnd P r a z) (legEnd P r c z)
    · rfl
    · rw [hb', RankParity.bz_true] at fl
      have two : (1 + 1 : ZMod 2) = 0 := rfl
      rw [two] at fl
      exact absurd fl zero_ne_one
  · exact hK1 r z hz.1 hz.2 a b c h

omit [DecidableEq V] [DecidableEq E] in
theorem not_indep_iff_common {e f : E} (hne : e ≠ f) :
    ¬ G.Indep e f ↔ ∃ x, G.Incident e x ∧ G.Incident f x := by
  constructor
  · intro h
    by_contra hx
    exact h (indep_of hne (fun x h1 h2 => hx ⟨x, h1, h2⟩))
  · rintro ⟨x, h1, h2⟩
    exact not_indep_of_common h1 h2

theorem mi_common (P : Pattern G) {r e f : E} {z w : V} {x : V} (he : G.Incident e x)
    (hf : G.Incident f x) : mi P r e z f w = 0 :=
  ind_neg (fun h => not_indep_of_common he hf h.1)

/-- The hub term: `phi` at the common vertex of the two cycles is the number of hub edges of `D`
on the arc of `rot(h)` from `C.a (prv i₀)` to `C.a i₀`, modulo 2. -/
theorem phi_hub (P : Pattern G) (hK1 : CondK1 P) (hp : 3 ≤ p) (hq : 3 ≤ q) {r : E}
    (C : GCycle G p) (D : GCycle G q) (i₀ : Fin p) (j₀ : Fin q) (hhub : C.v i₀ = D.v j₀)
    (hz : Off G r (C.v i₀)) (hCD : ∀ k m, C.a k ≠ D.a m) :
    phi P r C D i₀ j₀ = bz (P.rot (C.v i₀) (C.a (prv i₀)) (D.a (prv j₀)) (C.a i₀))
      + bz (P.rot (C.v i₀) (C.a (prv i₀)) (D.a j₀) (C.a i₀)) := by
  have he1 := C.inc_prv i₀
  have he2 := C.inc_v i₀
  have hf1 : G.Incident (D.a (prv j₀)) (C.v i₀) := by rw [hhub]; exact D.inc_prv j₀
  have hf2 : G.Incident (D.a j₀) (C.v i₀) := by rw [hhub]; exact D.inc_v j₀
  have h12 := C.a_prv_ne hp i₀
  have g12 := D.a_prv_ne hq j₀
  rw [← k1_between P hK1 hz he1 hf1 he2 (hCD _ _) (Ne.symm (hCD _ _)) h12,
    ← k1_between P hK1 hz he1 hf2 he2 (hCD _ _) (Ne.symm (hCD _ _)) h12]
  have vP1 := legEnd_valid P he1 hz
  have vP2 := legEnd_valid P he2 hz
  have vQ1 := legEnd_valid P hf1 hz
  have vQ2 := legEnd_valid P hf2 hz
  rw [between_bz P r vQ1 vP1 vP2 (legEnd_ne_lab P (Ne.symm (hCD _ _)))
      (legEnd_ne_lab P (Ne.symm (hCD _ _))) (legEnd_ne_lab P h12),
    between_bz P r vQ2 vP1 vP2 (legEnd_ne_lab P (Ne.symm (hCD _ _)))
      (legEnd_ne_lab P (Ne.symm (hCD _ _))) (legEnd_ne_lab P h12)]
  unfold phi F pc
  rw [← hhub, mi_common P he1 hf1, mi_common P he1 hf2, mi_common P he2 hf1,
    mi_common P he2 hf2]
  linear_combination -(zmod2_add_self
    (bz (prec P r (legEnd P r (C.a i₀) (C.v i₀)) (legEnd P r (C.a (prv i₀)) (C.v i₀)))))

/-- **Figure-eight law (Filković, Lemma 3.3 (a); Lovász–Pach–Szegedy, Lemma 2.2), for abstract
(K)-patterns.** Let `C`, `D` be cycles of lengths `p, q ≥ 3` whose only common vertex is
`h = C.v i₀ = D.v j₀`. Then
`pq ≡ [D.a (prv j₀) ∈ arc] + [D.a j₀ ∈ arc] (mod 2)`, where `[f ∈ arc]` says that
`C.a (prv i₀), f, C.a i₀` occur in this order in `rot(h)`; the right-hand side is `1` exactly when
the cycles cross at `h` (the hub edges of `D` are separated by those of `C`). -/
theorem figureEight_law (P : Pattern G) (hK : CondK P) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (C : GCycle G p) (D : GCycle G q) (i₀ : Fin p) (j₀ : Fin q) (hhub : C.v i₀ = D.v j₀)
    (hCD : ∀ k m, C.v k = D.v m → k = i₀ ∧ m = j₀) :
    ((p * q : ℕ) : ZMod 2) = bz (P.rot (C.v i₀) (C.a (prv i₀)) (D.a (prv j₀)) (C.a i₀))
      + bz (P.rot (C.v i₀) (C.a (prv i₀)) (D.a j₀) (C.a i₀)) := by
  have h2 : (2 : ℕ) ≤ p := by omega
  -- no common edge
  have hCDe : ∀ k m, C.a k ≠ D.a m := by
    intro k m h
    obtain ⟨j, hj⟩ := D.ends_in m (h ▸ C.inc_v k)
    obtain ⟨j', hj'⟩ := D.ends_in m (h ▸ (C.incident_iff k _).mpr (Or.inr rfl))
    have e1 := (hCD k j hj).1
    have e2 := (hCD (nxt k) j' hj').1
    exact nxt_ne_self h2 k (e2.trans e1.symm)
  -- cut along the edge after the hub
  have hoff : Off G (C.a (nxt i₀)) (C.v i₀) :=
    C.off_of (Ne.symm (nxt_ne_self h2 i₀)) (Ne.symm (nxt_nxt_ne hp i₀))
  have hDr : ∀ m, G.Indep (D.a m) (C.a (nxt i₀)) := by
    intro m
    have hne : ∀ x, G.Incident (D.a m) x → G.Incident (C.a (nxt i₀)) x → False := by
      intro x h1 h2'
      obtain ⟨j, hj⟩ := D.ends_in m h1
      rcases (C.incident_iff _ x).mp h2' with hx | hx
      · exact nxt_ne_self h2 i₀ (hCD _ j (hx.symm.trans hj)).1
      · exact nxt_nxt_ne hp i₀ (hCD _ j (hx.symm.trans hj)).1
    exact indep_of (fun h => Ne.symm (hCDe _ m) h) hne
  have key := two_cycle_identity P hK.2 hp hq C D (nxt i₀) hDr hCDe
  -- the adjacent pairs: both edges at the hub
  have hadj : ∀ k m, ind (¬ G.Indep (C.a k) (D.a m)) =
      ind (G.Incident (C.a k) (C.v i₀)) * ind (G.Incident (D.a m) (D.v j₀)) := by
    intro k m
    rw [← ind_and]
    apply ind_congr
    rw [not_indep_iff_common (hCDe k m)]
    constructor
    · rintro ⟨x, h1, h2'⟩
      obtain ⟨i, rfl⟩ := C.ends_in k h1
      obtain ⟨j, hj⟩ := D.ends_in m h2'
      obtain ⟨rfl, rfl⟩ := hCD i j hj
      exact ⟨h1, hj ▸ h2'⟩
    · rintro ⟨h1, h2'⟩
      exact ⟨C.v i₀, h1, hhub ▸ h2'⟩
  have sC : ∑ k, ind (G.Incident (C.a k) (C.v i₀)) = 0 := by
    have := C.sum_at h2 i₀ (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    rfl
  have hL : ∑ k, ∑ m, ind (¬ G.Indep (C.a k) (D.a m)) = 0 := by
    simp only [hadj, ← Finset.mul_sum, ← Finset.sum_mul, sC, zero_mul]
  -- the diagonal: only the hub
  have hind : ∀ k m, ind (C.v k = D.v m) = ind (k = i₀) * ind (m = j₀) := by
    intro k m
    rw [← ind_and]
    apply ind_congr
    constructor
    · exact hCD k m
    · rintro ⟨rfl, rfl⟩
      exact hhub
  have hR : ∑ k, ∑ m, ind (C.v k = D.v m) * (ind (Off G (C.a (nxt i₀)) (C.v k)) *
      (ind (Off G (C.a (nxt i₀)) (D.v m)) * phi P (C.a (nxt i₀)) C D k m)) =
      phi P (C.a (nxt i₀)) C D i₀ j₀ := by
    simp only [hind, mul_assoc, ← Finset.mul_sum, sum_ind_eq]
    rw [← hhub, ind_pos hoff, one_mul, one_mul]
  rw [hL, hR, add_zero, phi_hub P hK.1 hp hq C D i₀ j₀ hhub hoff hCDe] at key
  push_cast
  exact key

/-- **Figure-eight law in the printed form** `(pq - 4) + [ρ = ρ₁] ≡ 0 (mod 2)`: `ρ = ρ₁` (the
cycles cross at the hub `h`) means that exactly one of the two hub edges of `D` lies on the arc of
`rot(h)` from `C.a (prv i₀)` to `C.a i₀`. -/
theorem figureEight_law' (P : Pattern G) (hK : CondK P) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (C : GCycle G p) (D : GCycle G q) (i₀ : Fin p) (j₀ : Fin q) (hhub : C.v i₀ = D.v j₀)
    (hCD : ∀ k m, C.v k = D.v m → k = i₀ ∧ m = j₀) :
    ((p * q - 4 : ℕ) : ZMod 2) + ind (P.rot (C.v i₀) (C.a (prv i₀)) (D.a (prv j₀)) (C.a i₀) ≠
      P.rot (C.v i₀) (C.a (prv i₀)) (D.a j₀) (C.a i₀)) = 0 := by
  have h4 : 4 ≤ p * q := le_trans (by norm_num) (Nat.mul_le_mul hp hq)
  have hx : ∀ b c : Bool, ind (b ≠ c) = bz b + bz c := by
    intro b c
    cases b <;> cases c <;> rfl
  rw [Nat.cast_sub h4, figureEight_law P hK hp hq C D i₀ j₀ hhub hCD, hx]
  have four : ((4 : ℕ) : ZMod 2) = 0 := rfl
  rw [four, sub_zero]
  linear_combination zmod2_add_self (bz (P.rot (C.v i₀) (C.a (prv i₀)) (D.a (prv j₀)) (C.a i₀)))
    + zmod2_add_self (bz (P.rot (C.v i₀) (C.a (prv i₀)) (D.a j₀) (C.a i₀)))

end ConwayThrackle.Gen
