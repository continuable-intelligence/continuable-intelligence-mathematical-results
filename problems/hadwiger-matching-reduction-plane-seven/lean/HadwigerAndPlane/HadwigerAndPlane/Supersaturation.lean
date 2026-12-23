import Mathlib
import HadwigerAndPlane.Container

set_option autoImplicit false

/-!
# The supersaturation input on units, its obstruction on all pairs, and the count law

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026, Theorem
thm:raw-supersaturation, Section 3, and the proof of Proposition prop:raw-to-graph) is read as
literature and credited. Definitions and proofs are ours, from mathlib alone; the Lean code of the
claim is not used. All parameters are arguments.

* Law O: under `T.IsSymm` a unit whose ends have a hole conflicts with nothing
  (`not_isHole_of_holeConflict_left`, `not_isHole_of_holeConflict_right`), so a law carried by hole
  pairs has conflict mass zero (`conflictMass_eq_zero_of_hole_support`), and the input on all pairs
  fails as soon as such a law satisfies the caps (`not_supersaturation_univ`). The paper's input
  quantifies over laws on units (`unitSet`).
* Containers on units: `exists_cm_add_two_le_of_supersaturation_residual` (any residual that
  contains the units) and `exists_cm_lt_of_supersaturation_units`.
* Count law: `card_filter_card_le_le` (at most `(|β| + 1) ^ L` sets of size at most `L`) and
  `hcount_of_params` (the count condition from `2 ^ 400 ≤ A`, `m ^ 4 ≤ B` and
  `100 (w L + 1) < m` with `|Ω| ^ 2 + 1 ≤ 2 ^ w`).
* Fixed instances (regression guards, not evidence): on the two-element hole datum of
  `isHole_parity_hyps_and_hole` the units input holds with `A = 1`, `B = 2`, `ε = 1 / 4`
  (`supersaturation_units_witness`) and the input on all pairs fails
  (`not_supersaturation_univ_witness`); `hcount_of_params_hyps_witness`.

Used by: `HoleSparseFamily`, `sparseTouchingFamily_of_holes`, `counterexampleFamily_of_sparse` and
the first conjunct of `Statement`.
-/

namespace HadwigerAndPlane

open Module

section Holes

variable {X V Ω : Type*} [AddCommGroup X] [Module (ZMod 2) X] [AddCommGroup V]
  [Module (ZMod 2) V] (a : Dual (ZMod 2) X) (T : LinearMap.BilinForm (ZMod 2) X)
  (U : Ω → X →ₗ[ZMod 2] V) (u : Ω → Dual (ZMod 2) V)

open Classical in
/-- Units (Section 3): ordered pairs of raw vertices with no hole between their ends. -/
noncomputable def unitSet [Fintype Ω] : Finset (Ω × Ω) :=
  Finset.univ.filter fun p => ¬ IsHole a T U u p.1 p.2

variable {a T U u}

theorem mem_unitSet [Fintype Ω] {p : Ω × Ω} :
    p ∈ unitSet a T U u ↔ ¬ IsHole a T U u p.1 p.2 := by
  classical
  simp [unitSet]

/-- A conflict through a unit with a hole closes a hole triangle on `x.1, x.2, y.1`. -/
theorem not_isHole_of_holeConflict_left (hT : T.IsSymm) {x y : Ω × Ω}
    (h : holeConflict a T U u x y) : ¬ IsHole a T U u x.1 x.2 :=
  fun hx => isHole_triangle hT hx h.2.2.1 h.1

/-- A conflict through a unit with a hole closes a hole triangle on `y.1, y.2, x.1`. -/
theorem not_isHole_of_holeConflict_right (hT : T.IsSymm) {x y : Ω × Ω}
    (h : holeConflict a T U u x y) : ¬ IsHole a T U u y.1 y.2 :=
  fun hy => isHole_triangle hT hy (isHole_symm h.2.1) (isHole_symm h.1)

/-- A law carried by hole pairs has conflict mass zero. -/
theorem conflictMass_eq_zero_of_hole_support [Fintype Ω] (hT : T.IsSymm) {σ : Ω × Ω → ℝ}
    (hσ : ∀ p, ¬ IsHole a T U u p.1 p.2 → σ p = 0) :
    conflictMass (holeConflict a T U u) σ = 0 := by
  unfold conflictMass
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  split_ifs with h
  · rw [hσ x (not_isHole_of_holeConflict_left hT h), zero_mul]
  · rfl

/-- Law O: the supersaturation input on all pairs fails once a capped law lives on hole pairs. -/
theorem not_supersaturation_univ [Fintype Ω] (hT : T.IsSymm) {μ : Ω → ℝ} {A B ε : ℝ}
    (hε : 0 < ε) {R : Finset (Ω × Ω)} {σ : Ω × Ω → ℝ} (hσ : IsCappedLaw μ R A B σ)
    (hR : ∀ p ∈ R, IsHole a T U u p.1 p.2) :
    ¬ ∀ σ', IsCappedLaw μ Finset.univ A B σ' → ε ≤ conflictMass (holeConflict a T U u) σ' := by
  intro h
  have hσu : IsCappedLaw μ Finset.univ A B σ :=
    ⟨hσ.1, fun p hp => (hp (Finset.mem_univ p)).elim, hσ.2.2⟩
  have h0 : conflictMass (holeConflict a T U u) σ = 0 :=
    conflictMass_eq_zero_of_hole_support hT fun p hp =>
      hσ.2.1 p fun hpR => hp (hR p hpR)
  linarith [h σ hσu]

variable (a T U u)

open Real in
theorem exists_cm_add_two_le_of_supersaturation_residual [Fintype Ω] [Nonempty Ω]
    {A B ε : ℝ} (hA : 0 < A) (hB : 1 ≤ B) (hε : 0 < ε) (hε1 : ε < 1) {R0 : Finset (Ω × Ω)}
    (hR0 : ∀ p : Ω × Ω, ¬ IsHole a T U u p.1 p.2 → p ∈ R0)
    (hconf : ∀ σ, IsCappedLaw (fun _ : Ω => 1 / (Fintype.card Ω : ℝ)) R0 A B σ →
      ε ≤ conflictMass (holeConflict a T U u) σ)
    {m k1 k2 : ℕ} (hk1 : k1 ≤ m) (hk2 : 2 * k2 ≤ m)
    (hcount : ((Finset.univ.filter fun F : Finset (Ω × Ω) =>
        F.card ≤ 1 + ⌈log B / (-log (1 - ε))⌉₊).card : ℝ) *
        ((m.choose k1 : ℝ) / A ^ k1 + (m : ℝ) ^ (2 * k2) / B ^ k2) < 1) :
    ∃ o : Fin m → Ω, connectedMatchingNumber (holeGraph a T U u o) + 2 ≤ k1 + k2 := by
  classical
  set n : ℝ := (Fintype.card Ω : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have hn0' : n ≠ 0 := hn0.ne'
  have hB0 : 0 < B := by linarith
  set μ : Ω → ℝ := fun _ => 1 / n with hμ
  have hμpos : ∀ x, 0 < μ x := fun _ => by rw [hμ]; positivity
  have hμ1 : ∑ x, μ x = 1 := by
    simp only [hμ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hn]
    field_simp
  set c : ℝ := (m.choose k1 : ℝ) / A ^ k1 + (m : ℝ) ^ (2 * k2) / B ^ k2 with hc
  set Cont := Finset.univ.filter fun F : Finset (Ω × Ω) =>
    F.card ≤ 1 + ⌈log B / (-log (1 - ε))⌉₊ with hCont
  set Tm : Finset (Ω × Ω) → Finset (Ω × Ω) := fun F =>
    fpTerminal (cappedLaws μ A B) (fun p => μ p.1 * μ p.2) (holeConflict a T U u)
      R0 F with hTm
  have hcut : ∀ R : Finset (Ω × Ω), ∃ S : Finset Ω, ∃ E : Finset (Ω × Ω),
      (∑ x ∈ S, μ x < 1 / A ∧ ∑ p ∈ E, μ p.1 * μ p.2 < 1 / B) ∧
      ((¬ ∃ σ, IsCappedLaw μ R A B σ) → ∀ p ∈ R, p.1 ∈ S ∨ p.2 ∈ S ∨ p ∈ E) := by
    intro R
    by_cases h : ∃ σ, IsCappedLaw μ R A B σ
    · refine ⟨∅, ∅, ⟨?_, ?_⟩, fun h' => absurd h h'⟩
      · rw [Finset.sum_empty]; exact one_div_pos.2 hA
      · rw [Finset.sum_empty]; exact one_div_pos.2 hB0
    · obtain ⟨S, E, -, hS, hE, hcv⟩ :=
        terminal_cut_paper μ (fun x => (hμpos x).le) R hA hB0 h
      exact ⟨S, E, ⟨hS, hE⟩, fun _ => hcv⟩
  choose Sf Ef hSE hcovf using hcut
  have hcov : IsContainerCover a T U u Cont (fun F => Sf (Tm F)) (fun F => Ef (Tm F)) := by
    intro I hnh hind
    obtain ⟨F, -, hIT, hno, hcard, -⟩ := fingerprint_capped μ hμpos hμ1 hA hB
      (holeConflict a T U u) R0 hε hε1 hconf I (fun x hx => hR0 x (hnh x hx)) hind
    refine ⟨F, ?_, fun x hx => hcovf (Tm F) hno x (hIT hx)⟩
    rw [hCont, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hcard⟩
  have hS' : ∀ F, ((Sf (Tm F)).card : ℝ) ≤ n / A := by
    intro F
    have h := (hSE (Tm F)).1
    simp only [hμ, Finset.sum_const, nsmul_eq_mul] at h
    have he : ((Sf (Tm F)).card : ℝ) = (Sf (Tm F)).card * (1 / n) * n := by field_simp
    rw [he, div_eq_mul_one_div n A, mul_comm n]
    exact mul_le_mul_of_nonneg_right h.le hn0.le
  have hE' : ∀ F, ((Ef (Tm F)).card : ℝ) ≤ n ^ 2 / B := by
    intro F
    have h := (hSE (Tm F)).2
    simp only [hμ, Finset.sum_const, nsmul_eq_mul] at h
    have he : ((Ef (Tm F)).card : ℝ) = (Ef (Tm F)).card * (1 / n * (1 / n)) * n ^ 2 := by
      field_simp
    rw [he, div_eq_mul_one_div (n ^ 2) B, mul_comm (n ^ 2)]
    exact mul_le_mul_of_nonneg_right h.le (by positivity)
  have hterm : ∀ F, (m.choose k1 : ℝ) * ((Sf (Tm F)).card : ℝ) ^ k1 * n ^ (m - k1) +
      (m : ℝ) ^ (2 * k2) * ((Ef (Tm F)).card : ℝ) ^ k2 * n ^ (m - 2 * k2) ≤ n ^ m * c := by
    intro F
    have h1 : ((Sf (Tm F)).card : ℝ) ^ k1 * n ^ (m - k1) ≤ n ^ m / A ^ k1 := by
      calc ((Sf (Tm F)).card : ℝ) ^ k1 * n ^ (m - k1) ≤ (n / A) ^ k1 * n ^ (m - k1) := by
            gcongr; exact hS' F
        _ = n ^ m / A ^ k1 := by
            rw [div_pow, div_mul_eq_mul_div, ← pow_add, Nat.add_sub_cancel' hk1]
    have h2 : ((Ef (Tm F)).card : ℝ) ^ k2 * n ^ (m - 2 * k2) ≤ n ^ m / B ^ k2 := by
      calc ((Ef (Tm F)).card : ℝ) ^ k2 * n ^ (m - 2 * k2)
          ≤ (n ^ 2 / B) ^ k2 * n ^ (m - 2 * k2) := by
            gcongr; exact hE' F
        _ = n ^ m / B ^ k2 := by
            rw [div_pow, div_mul_eq_mul_div, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hk2]
    calc (m.choose k1 : ℝ) * ((Sf (Tm F)).card : ℝ) ^ k1 * n ^ (m - k1) +
          (m : ℝ) ^ (2 * k2) * ((Ef (Tm F)).card : ℝ) ^ k2 * n ^ (m - 2 * k2)
        = (m.choose k1 : ℝ) * (((Sf (Tm F)).card : ℝ) ^ k1 * n ^ (m - k1)) +
          (m : ℝ) ^ (2 * k2) * (((Ef (Tm F)).card : ℝ) ^ k2 * n ^ (m - 2 * k2)) := by ring
      _ ≤ (m.choose k1 : ℝ) * (n ^ m / A ^ k1) + (m : ℝ) ^ (2 * k2) * (n ^ m / B ^ k2) := by
          gcongr
      _ = n ^ m * c := by rw [hc]; ring
  refine exists_cm_add_two_le_of_count a T U u hcov ?_
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  refine lt_of_le_of_lt (Finset.sum_le_sum fun F _ => hterm F) ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (Cont.card : ℝ) * (n ^ m * c) = (Cont.card * c) * n ^ m := by ring
    _ < 1 * n ^ m := mul_lt_mul_of_pos_right hcount (pow_pos hn0 m)
    _ = n ^ m := one_mul _

open Real in
theorem exists_cm_lt_of_supersaturation_units [Fintype Ω] [Nonempty Ω]
    {A B ε : ℝ} (hA : 0 < A) (hB : 1 ≤ B) (hε : 0 < ε) (hε1 : ε < 1)
    (hconf : ∀ σ, IsCappedLaw (fun _ : Ω => 1 / (Fintype.card Ω : ℝ)) (unitSet a T U u) A B σ →
      ε ≤ conflictMass (holeConflict a T U u) σ)
    {m : ℕ} (hm : 2 ≤ m)
    (hcount : ((Finset.univ.filter fun F : Finset (Ω × Ω) =>
        F.card ≤ 1 + ⌈log B / (-log (1 - ε))⌉₊).card : ℝ) *
        ((m.choose ⌈(m : ℚ) / 200⌉₊ : ℝ) / A ^ ⌈(m : ℚ) / 200⌉₊ +
          (m : ℝ) ^ (2 * ⌈(m : ℚ) / 200⌉₊) / B ^ ⌈(m : ℚ) / 200⌉₊) < 1) :
    ∃ o : Fin m → Ω, (connectedMatchingNumber (holeGraph a T U u o) : ℚ) < (m : ℚ) / 100 := by
  have hR0 : ∀ p : Ω × Ω, ¬ IsHole a T U u p.1 p.2 → p ∈ unitSet a T U u :=
    fun _ hp => mem_unitSet.2 hp
  have hk : (⌈(m : ℚ) / 200⌉₊ : ℚ) < (m : ℚ) / 200 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmq : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have h2k : 2 * ⌈(m : ℚ) / 200⌉₊ ≤ m := by
    have h' : ((2 * ⌈(m : ℚ) / 200⌉₊ : ℕ) : ℚ) < ((m + 1 : ℕ) : ℚ) := by push_cast; linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h')
  obtain ⟨o, ho⟩ := exists_cm_add_two_le_of_supersaturation_residual a T U u hA hB hε hε1 hR0 hconf
    (by omega) h2k hcount
  refine ⟨o, ?_⟩
  have h' : ((connectedMatchingNumber (holeGraph a T U u o) + 2 : ℕ) : ℚ) ≤
      ((⌈(m : ℚ) / 200⌉₊ + ⌈(m : ℚ) / 200⌉₊ : ℕ) : ℚ) := by exact_mod_cast ho
  push_cast at h'
  linarith

end Holes

section Count

/-- At most `(|β| + 1) ^ L` finite sets of size at most `L` (each is the set of values of a map
`Fin L → Option β`). -/
theorem card_filter_card_le_le {β : Type*} [Fintype β] (L : ℕ) :
    (Finset.univ.filter fun F : Finset β => F.card ≤ L).card ≤ (Fintype.card β + 1) ^ L := by
  classical
  have hsub : (Finset.univ.filter fun F : Finset β => F.card ≤ L) ⊆
      (Finset.univ : Finset (Fin L → Option β)).image
        (fun f => Finset.univ.biUnion fun i => (f i).toFinset) := by
    intro F hF
    have hL : F.toList.length ≤ L := by
      rw [Finset.length_toList]
      exact (Finset.mem_filter.1 hF).2
    refine Finset.mem_image.2 ⟨fun i => F.toList[(i : ℕ)]?, Finset.mem_univ _, ?_⟩
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset,
      Option.mem_def]
    constructor
    · rintro ⟨i, hi⟩
      exact Finset.mem_toList.1 (List.mem_of_getElem? hi)
    · intro hx
      obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem (Finset.mem_toList.2 hx)
      exact ⟨⟨j, lt_of_lt_of_le hj hL⟩, List.getElem?_eq_some_iff.2 ⟨hj, hjx⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin L → Option β)).card := Finset.card_image_le
    _ = _ := by simp [Finset.card_univ, Fintype.card_option]

open Real in
theorem hcount_of_params {Ω : Type*} [Fintype Ω] {A B ε : ℝ} {m w : ℕ} (hA : (2 : ℝ) ^ 400 ≤ A)
    (hB : (m : ℝ) ^ 4 ≤ B) (hm : 2 ≤ m) (hw : Fintype.card Ω ^ 2 + 1 ≤ 2 ^ w)
    (hL : 100 * (w * (1 + ⌈log B / (-log (1 - ε))⌉₊) + 1) < m) :
    ((Finset.univ.filter fun F : Finset (Ω × Ω) =>
        F.card ≤ 1 + ⌈log B / (-log (1 - ε))⌉₊).card : ℝ) *
        ((m.choose ⌈(m : ℚ) / 200⌉₊ : ℝ) / A ^ ⌈(m : ℚ) / 200⌉₊ +
          (m : ℝ) ^ (2 * ⌈(m : ℚ) / 200⌉₊) / B ^ ⌈(m : ℚ) / 200⌉₊) < 1 := by
  set L := 1 + ⌈log B / (-log (1 - ε))⌉₊ with hLdef
  set k := ⌈(m : ℚ) / 200⌉₊ with hkdef
  have hk : m ≤ 200 * k := by
    have h1 : (m : ℚ) / 200 ≤ k := Nat.le_ceil _
    have h2 : (m : ℚ) ≤ 200 * k := by linarith
    exact_mod_cast h2
  have hwk : w * L + 1 < 2 * k := by
    generalize w * L = P at hL ⊢
    omega
  have hpos2k : (0 : ℝ) < 2 ^ (2 * k) := by positivity
  have hcont : ((Finset.univ.filter fun F : Finset (Ω × Ω) => F.card ≤ L).card : ℝ) ≤
      2 ^ (w * L) := by
    have h1 := card_filter_card_le_le (β := Ω × Ω) L
    have h2 : (Fintype.card (Ω × Ω) + 1) ^ L ≤ 2 ^ (w * L) := by
      rw [Fintype.card_prod, pow_mul]
      rw [pow_two] at hw
      exact Nat.pow_le_pow_left hw L
    exact_mod_cast h1.trans h2
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hAk : (2 : ℝ) ^ m * 2 ^ (2 * k) ≤ A ^ k := by
    calc (2 : ℝ) ^ m * 2 ^ (2 * k) = 2 ^ (m + 2 * k) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (400 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = ((2 : ℝ) ^ 400) ^ k := by rw [pow_mul]
      _ ≤ A ^ k := pow_le_pow_left₀ (by positivity) hA k
  have ht1 : (m.choose k : ℝ) / A ^ k ≤ 1 / 2 ^ (2 * k) := by
    rw [div_le_div_iff₀ (pow_pos hA0 k) hpos2k]
    have hc : (m.choose k : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.choose_le_two_pow m k
    calc (m.choose k : ℝ) * 2 ^ (2 * k) ≤ 2 ^ m * 2 ^ (2 * k) :=
          mul_le_mul_of_nonneg_right hc hpos2k.le
      _ ≤ A ^ k := hAk
      _ = 1 * A ^ k := (one_mul _).symm
  have hm0 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB
  have ht2 : (m : ℝ) ^ (2 * k) / B ^ k ≤ 1 / 2 ^ (2 * k) := by
    rw [div_le_div_iff₀ (pow_pos hB0 k) hpos2k]
    calc (m : ℝ) ^ (2 * k) * 2 ^ (2 * k) ≤ (m : ℝ) ^ (2 * k) * (m : ℝ) ^ (2 * k) := by
          gcongr
      _ = ((m : ℝ) ^ 4) ^ k := by rw [← pow_add, ← pow_mul]; congr 1; ring
      _ ≤ B ^ k := pow_le_pow_left₀ (by positivity) hB k
      _ = 1 * B ^ k := (one_mul _).symm
  have hsum : (m.choose k : ℝ) / A ^ k + (m : ℝ) ^ (2 * k) / B ^ k ≤ 2 / 2 ^ (2 * k) := by
    have := add_le_add ht1 ht2
    rwa [← add_div, one_add_one_eq_two] at this
  calc ((Finset.univ.filter fun F : Finset (Ω × Ω) => F.card ≤ L).card : ℝ) *
        ((m.choose k : ℝ) / A ^ k + (m : ℝ) ^ (2 * k) / B ^ k)
      ≤ 2 ^ (w * L) * (2 / 2 ^ (2 * k)) := mul_le_mul hcont hsum (by positivity) (by positivity)
    _ = 2 ^ (w * L + 1) / 2 ^ (2 * k) := by rw [pow_succ]; ring
    _ < 1 := by
      rw [div_lt_one hpos2k]
      exact pow_lt_pow_right₀ (by norm_num) hwk

open Real in
/-- Regression instance (a fixed example, not evidence): the hypotheses of `hcount_of_params`
are satisfiable at `Ω = Fin 1`, `w = 1`, `A = 2 ^ 400`, `m = 8192`, `B = 2 ^ 52 = m ^ 4`,
`ε = 1 / 2` (fingerprint length `L = 53`, and `100 (53 + 1) = 5400 < 8192`). -/
theorem hcount_of_params_hyps_witness :
    (2 : ℝ) ^ 400 ≤ (2 : ℝ) ^ 400 ∧ ((8192 : ℕ) : ℝ) ^ 4 ≤ (2 : ℝ) ^ 52 ∧ 2 ≤ 8192 ∧
      Fintype.card (Fin 1) ^ 2 + 1 ≤ 2 ^ 1 ∧
      100 * (1 * (1 + ⌈log ((2 : ℝ) ^ 52) / (-log (1 - 1 / 2))⌉₊) + 1) < 8192 := by
  have hl : log ((2 : ℝ) ^ 52) / (-log (1 - 1 / 2)) = ((52 : ℕ) : ℝ) := by
    have h2 : (0 : ℝ) < log 2 := log_pos one_lt_two
    rw [Real.log_pow, show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
    field_simp
  refine ⟨le_rfl, by norm_num, by norm_num, by simp, ?_⟩
  rw [hl, Nat.ceil_natCast]
  norm_num

end Count

section Witness

/-- The two-element hole datum of `isHole_parity_hyps_and_hole`: `X = V = ZMod 2 × ZMod 2`,
`a = fst`, `T = 0`, `U 0 = id`, `U 1 = swap`, `u 0 = snd`, `u 1 = fst`. -/
abbrev wA : Dual (ZMod 2) (ZMod 2 × ZMod 2) := LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)

/-- Bilinear form of the two-element datum. -/
abbrev wT : LinearMap.BilinForm (ZMod 2) (ZMod 2 × ZMod 2) := 0

/-- Maps of the two-element datum. -/
abbrev wU : Fin 2 → (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
  ![LinearMap.id, (LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2)).toLinearMap]

/-- Functionals of the two-element datum. -/
abbrev wu : Fin 2 → Dual (ZMod 2) (ZMod 2 × ZMod 2) :=
  ![LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2), LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)]

theorem wHole01 : IsHole wA wT wU wu 0 1 := isHole_parity_hyps_and_hole.2.2

theorem wNoHole (i : Fin 2) : ¬ IsHole wA wT wU wu i i :=
  not_isHole_self (isHole_parity_hyps_and_hole.2.1 i)

theorem wT_symm : wT.IsSymm := isHole_parity_hyps_and_hole.1

/-- Regression instance (a fixed example, not evidence): on the two-element datum, every law on
units with `A = 1`, `B = 2` has conflict mass at least `1 / 4`. -/
theorem supersaturation_units_witness :
    ∀ σ, IsCappedLaw (fun _ : Fin 2 => 1 / (Fintype.card (Fin 2) : ℝ)) (unitSet wA wT wU wu)
      1 2 σ → (1 / 4 : ℝ) ≤ conflictMass (holeConflict wA wT wU wu) σ := by
  classical
  rintro σ ⟨h0, hsupp, h1, hm1, -, -⟩
  have h01 : σ (0, 1) = 0 := hsupp _ fun h => (mem_unitSet.1 h) wHole01
  have h10 : σ (1, 0) = 0 := hsupp _ fun h => (mem_unitSet.1 h) (isHole_symm wHole01)
  have hs : σ (0, 0) + σ (0, 1) + (σ (1, 0) + σ (1, 1)) = 1 := by
    rw [← h1, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hm0 := hm1 0
  have hm1' := hm1 1
  simp only [Fin.sum_univ_two, Fintype.card_fin] at hm0 hm1'
  have hc : holeConflict wA wT wU wu (0, 0) (1, 1) := ⟨wHole01, wHole01, wHole01, wHole01⟩
  have hge : σ (0, 0) * σ (1, 1) ≤ conflictMass (holeConflict wA wT wU wu) σ := by
    unfold conflictMass
    have hin : σ (0, 0) * σ (1, 1) ≤
        ∑ w, if holeConflict wA wT wU wu (0, 0) w then σ (0, 0) * σ w else 0 := by
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun w =>
        if holeConflict wA wT wU wu (0, 0) w then σ (0, 0) * σ w else 0)
        (fun w _ => by split_ifs <;> [exact mul_nonneg (h0 _) (h0 _); exact le_rfl])
        (Finset.mem_univ (1, 1)))
      simp [hc]
    refine hin.trans (Finset.single_le_sum (f := fun v =>
      ∑ w, if holeConflict wA wT wU wu v w then σ v * σ w else 0)
      (fun v _ => Finset.sum_nonneg fun w _ => by
        split_ifs <;> [exact mul_nonneg (h0 _) (h0 _); exact le_rfl])
      (Finset.mem_univ (0, 0)))
  have ha : σ (0, 0) = 1 / 2 := by nlinarith [h0 (0, 0), h0 (1, 1)]
  have hb : σ (1, 1) = 1 / 2 := by nlinarith [h0 (0, 0), h0 (1, 1)]
  rw [ha, hb] at hge
  linarith

/-- Regression instance (a fixed example, not evidence): on the same datum the input on all
pairs fails for every `ε > 0` (Law O, with the law `1 / 2` on the two hole pairs). -/
theorem not_supersaturation_univ_witness {ε : ℝ} (hε : 0 < ε) :
    ¬ ∀ σ, IsCappedLaw (fun _ : Fin 2 => 1 / (Fintype.card (Fin 2) : ℝ)) Finset.univ 1 2 σ →
      ε ≤ conflictMass (holeConflict wA wT wU wu) σ := by
  classical
  refine not_supersaturation_univ wT_symm hε (R := {(0, 1), (1, 0)})
    (σ := fun p => if p.1 = p.2 then 0 else 1 / 2) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
  · intro p; dsimp only; split_ifs <;> norm_num
  · rintro ⟨i, j⟩ hp
    fin_cases i <;> fin_cases j <;> simp_all
  · simp [Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num
  · intro x; fin_cases x <;> simp [Fin.sum_univ_two]
  · intro y; fin_cases y <;> simp [Fin.sum_univ_two]
  · rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact wHole01
    · exact isHole_symm wHole01

end Witness

end HadwigerAndPlane
