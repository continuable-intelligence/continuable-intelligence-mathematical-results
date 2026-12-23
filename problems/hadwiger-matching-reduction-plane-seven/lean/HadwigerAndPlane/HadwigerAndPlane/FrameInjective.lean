import HadwigerAndPlane.FrameAnnihilator

set_option autoImplicit false

/-!
# Injectivity conditioning of frames

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: Lemma lem:gram-frame-normalization and the proofs of Lemma lem:frame-images
(a) and (c) (Section 4): columns that are uniform on an affine space with translation space `W` are
dependent with probability at most `(|K| ^ k - 1) / |W|` (union over the nonzero coefficient
vectors), conditioning on an event of probability at least `1 / 2` costs a factor `2`, and the
factors multiply over components. Definitions and proofs are ours, from mathlib alone; the Lean code
of the claim is not used.

* `card_dep_le`: tuples `c₀ + w`, `w` in `W ^ k`, with a nonzero vanishing combination number at
  most `(|K| ^ k - 1) |W| ^ k / |W|`.
* `card_indep_ge`: when `2 |K| ^ k ≤ |W|`, at least half of the tuples are independent.
* `cond_count_le`: conditioning on an event `G` with `|Ω| ≤ 2 |G|` at most doubles a probability.
* `card_pi_le_pow`: per-component factors `c` multiply to `c ^ |ι|` over independent components.
* Fixed instance (regression guard, not evidence): `frame_indep_witness`.
-/

namespace HadwigerAndPlane

section FrameInjective

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {k : Type*} [Fintype k]

/-- A dependence of the columns `c₀ + w`: a nonzero coefficient vector with vanishing
combination. -/
def ColDep (c₀ : k → M) {W : Submodule K M} (w : k → W) : Prop :=
  ∃ a : k → K, a ≠ 0 ∧ ∑ i, a i • (c₀ i + (w i : M)) = 0

/-- One nonzero coefficient vector: its vanishing fibre has at most `|W| ^ k / |W|` elements
(`card_colComb_fiber_le` with one column and the left inverse `e_{i₀} / a_{i₀}`). -/
theorem card_dep_one_le [Finite K] (W : Submodule K M) [Finite W] (c₀ : k → M) (a : k → K)
    (ha : a ≠ 0) :
    Nat.card {w : k → W // ∑ i, a i • (c₀ i + (w i : M)) = 0} * Nat.card W ≤
      Nat.card W ^ Fintype.card k := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  let A : Matrix k Unit K := Matrix.of fun i _ => a i
  let A' : Matrix Unit k K := Matrix.of fun _ j => if j = i₀ then (a i₀)⁻¹ else 0
  have hA : A' * A = 1 := by
    ext u v
    simp [A, A', Matrix.mul_apply, hi₀]
  have e : {w : k → W // ∑ i, a i • (c₀ i + (w i : M)) = 0} ≃
      {w : k → W // colComb A (c₀ + fun i => (w i : M)) = 0} :=
    Equiv.subtypeEquivRight fun w => by
      constructor
      · intro h
        funext u
        simpa [colComb_apply, A] using h
      · intro h
        simpa [colComb_apply, A] using congrFun h ()
  have := card_colComb_fiber_le W A A' hA c₀ 0
  rw [Fintype.card_unit, pow_one] at this
  rw [Nat.card_congr e]
  exact this

/-- Lemma lem:gram-frame-normalization, first step, and lem:frame-images (a) (Section 4): columns
`c₀ + w` with `w` uniform in `W ^ k` are dependent with probability at most `(|K| ^ k - 1) / |W|`
(union over the nonzero coefficient vectors). -/
theorem card_dep_le [Finite K] (W : Submodule K M) [Finite W] (c₀ : k → M) :
    Nat.card {w : k → W // ColDep c₀ w} * Nat.card W ≤
      (Nat.card K ^ Fintype.card k - 1) * Nat.card W ^ Fintype.card k := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have : Fintype W := Fintype.ofFinite W
  let D : Finset (k → W) := Finset.univ.filter fun w => ColDep c₀ w
  let Da : (k → K) → Finset (k → W) := fun a =>
    Finset.univ.filter fun w => ∑ i, a i • (c₀ i + (w i : M)) = 0
  have hsub : D ⊆ (Finset.univ.erase (0 : k → K)).biUnion Da := by
    intro w hw
    obtain ⟨a, ha, hsum⟩ := (Finset.mem_filter.1 hw).2
    exact Finset.mem_biUnion.2 ⟨a, Finset.mem_erase.2 ⟨ha, Finset.mem_univ _⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hsum⟩⟩
  have hD : Nat.card {w : k → W // ColDep c₀ w} = D.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hDa : ∀ a ∈ Finset.univ.erase (0 : k → K), (Da a).card * Nat.card W ≤
      Nat.card W ^ Fintype.card k := by
    intro a ha
    have h1 := card_dep_one_le W c₀ a (Finset.mem_erase.1 ha).1
    rwa [Nat.card_eq_fintype_card (α := {w : k → W // _}), Fintype.card_subtype] at h1
  have hcount : (Finset.univ.erase (0 : k → K)).card = Nat.card K ^ Fintype.card k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Nat.card_eq_fintype_card]
  rw [hD, ← hcount]
  calc D.card * Nat.card W
      ≤ ((Finset.univ.erase (0 : k → K)).biUnion Da).card * Nat.card W :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ a ∈ Finset.univ.erase (0 : k → K), (Da a).card) * Nat.card W :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ a ∈ Finset.univ.erase (0 : k → K), (Da a).card * Nat.card W := Finset.sum_mul _ _ _
    _ ≤ ∑ _a ∈ Finset.univ.erase (0 : k → K), Nat.card W ^ Fintype.card k :=
        Finset.sum_le_sum hDa
    _ = (Finset.univ.erase (0 : k → K)).card * Nat.card W ^ Fintype.card k := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Injectivity has probability at least `1 / 2` once `2 |K| ^ k ≤ |W|` (Section 4:
`1 - 2 ^ (p - N) ≥ 1 / 2`; 108-115 for the minus columns with `W` the common translation space). -/
theorem card_indep_ge [Finite K] (W : Submodule K M) [Finite W] (c₀ : k → M)
    (hW : 2 * Nat.card K ^ Fintype.card k ≤ Nat.card W) :
    Nat.card W ^ Fintype.card k ≤ 2 * Nat.card {w : k → W // ¬ ColDep c₀ w} := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have hdep := card_dep_le W c₀
  have hpos : 0 < Nat.card W := Nat.card_pos
  have hsplit : Nat.card {w : k → W // ColDep c₀ w} + Nat.card {w : k → W // ¬ ColDep c₀ w} =
      Nat.card W ^ Fintype.card k := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_fun, ← Nat.card_eq_fintype_card (α := W)]
    have : Fintype.card {w : k → W // ColDep c₀ w} ≤ Fintype.card (k → W) :=
      Fintype.card_subtype_le _
    rw [Fintype.card_fun, ← Nat.card_eq_fintype_card (α := W)] at this
    omega
  have h2 : 2 * Nat.card {w : k → W // ColDep c₀ w} * Nat.card W ≤
      Nat.card W * Nat.card W ^ Fintype.card k := by
    calc 2 * Nat.card {w : k → W // ColDep c₀ w} * Nat.card W
        = 2 * (Nat.card {w : k → W // ColDep c₀ w} * Nat.card W) := by ring
      _ ≤ 2 * ((Nat.card K ^ Fintype.card k - 1) * Nat.card W ^ Fintype.card k) :=
          Nat.mul_le_mul_left _ hdep
      _ ≤ 2 * (Nat.card K ^ Fintype.card k * Nat.card W ^ Fintype.card k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      _ = (2 * Nat.card K ^ Fintype.card k) * Nat.card W ^ Fintype.card k := by ring
      _ ≤ Nat.card W * Nat.card W ^ Fintype.card k := Nat.mul_le_mul_right _ hW
  have h3 : 2 * Nat.card {w : k → W // ColDep c₀ w} ≤ Nat.card W ^ Fintype.card k := by
    rw [mul_comm (Nat.card W)] at h2
    exact Nat.le_of_mul_le_mul_right h2 hpos
  omega

end FrameInjective

section Conditioning

/-- Conditioning on an event `G` with `|Ω| ≤ 2 |G|` at most doubles the probability of `E` (the
factor `(1 - 2 ^ (-Ω(N)))⁻¹ ≤ 2` of Section 4). -/
theorem cond_count_le {Ω : Type*} [Finite Ω] (E G : Ω → Prop)
    (hG : Nat.card Ω ≤ 2 * Nat.card {x // G x}) :
    (Nat.card {x // E x ∧ G x} : ℝ) / Nat.card {x // G x} ≤
      2 * (Nat.card {x // E x} : ℝ) / Nat.card Ω := by
  rcases Nat.eq_zero_or_pos (Nat.card {x // G x}) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    positivity
  have hΩ : 0 < Nat.card Ω := lt_of_lt_of_le hpos (by
    have := Finite.card_subtype_le (fun x => G x)
    exact this)
  have hEG : Nat.card {x // E x ∧ G x} ≤ Nat.card {x // E x} :=
    Finite.card_le_of_embedding ⟨fun x => ⟨x.1, x.2.1⟩, fun x y h => Subtype.ext (by
      simpa using congrArg Subtype.val h)⟩
  rw [div_le_div_iff₀ (by exact_mod_cast hpos) (by exact_mod_cast hΩ)]
  have h1 : (Nat.card {x // E x ∧ G x} : ℝ) ≤ Nat.card {x // E x} := by exact_mod_cast hEG
  have h2 : (Nat.card Ω : ℝ) ≤ 2 * Nat.card {x // G x} := by exact_mod_cast hG
  have h3 : (0 : ℝ) ≤ Nat.card {x // E x ∧ G x} := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ Nat.card {x // E x} := Nat.cast_nonneg _
  nlinarith

/-- Factors multiply over independent components: `|Ω_e| ≤ c |G_e|` for every component gives
`|Π Ω_e| ≤ c ^ |ι| |Π G_e|` (the total conditioning factor `4 ^ |E|`, Section 4). -/
theorem card_pi_le_pow {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ e, Finite (Ω e)]
    (G : ∀ e, Ω e → Prop) (c : ℕ) (h : ∀ e, Nat.card (Ω e) ≤ c * Nat.card {x // G e x}) :
    Nat.card (∀ e, Ω e) ≤ c ^ Fintype.card ι * Nat.card {f : ∀ e, Ω e // ∀ e, G e (f e)} := by
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := G)), Nat.card_pi, Nat.card_pi,
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun e _ => h e

/-- Fixed instance of the hypotheses of `cond_count_le` and `card_pi_le_pow` (regression guard, not
evidence): the sure event on `Fin 2` (`2 ≤ 2 · 2`), and one component with factor `c = 1`. -/
theorem conditioning_witness :
    Nat.card (Fin 2) ≤ 2 * Nat.card {_x : Fin 2 // True} ∧
      ∀ _e : Unit, Nat.card (Fin 2) ≤ 1 * Nat.card {_x : Fin 2 // True} := by
  simp

end Conditioning

/-- Fixed instance of the hypothesis of `card_indep_ge` (regression guard, not evidence): over
`ZMod 2`, one column (`k = Fin 1`) uniform in `W = (Fin 2 → ZMod 2)`: `2 · 2 ^ 1 ≤ 2 ^ 2`. -/
theorem frame_indep_witness :
    2 * Nat.card (ZMod 2) ^ Fintype.card (Fin 1) ≤
      Nat.card (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) := by
  rw [Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_fun, Nat.card_zmod]
  simp

end HadwigerAndPlane
