import BasesDim.Stage

set_option autoImplicit false

/-!
# Flat bases of small coherence in all large even dimensions
-/

namespace BasesDim

open scoped InnerProductSpace ComplexConjugate

/-- There are `L` orthonormal bases of `ℝ^ι` with entries and with mutual inner products at most
`δ`. -/
def Good (L : ℕ) (δ : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∃ V : Fin L → ι → ι → ℝ,
    (∀ l i i', ∑ x, V l i x * V l i' x = if i = i' then 1 else 0) ∧
    (∀ l l' i i', l ≠ l' → |∑ x, V l i x * V l' i' x| ≤ δ) ∧ ∀ l i x, |V l i x| ≤ δ

section Good

variable {L : ℕ} {δ : ℝ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem Good.congr (e : ι ≃ κ) (h : Good L δ ι) : Good L δ κ := by
  obtain ⟨V, h1, h2, h3⟩ := h
  refine ⟨fun l i x => V l (e.symm i) (e.symm x), fun l i i' => ?_, fun l l' i i' hl => ?_,
    fun l i x => h3 l _ _⟩
  · rw [e.symm.sum_comp fun x => V l (e.symm i) x * V l (e.symm i') x, h1]
    simp
  · rw [e.symm.sum_comp fun x => V l (e.symm i) x * V l' (e.symm i') x]
    exact h2 l l' _ _ hl

theorem Good.sum (hδ : 0 ≤ δ) (h : Good L δ ι) (h' : Good L δ κ) : Good L δ (ι ⊕ κ) := by
  obtain ⟨V, h1, h2, h3⟩ := h
  obtain ⟨W, k1, k2, k3⟩ := h'
  refine ⟨fun l => Sum.elim (fun i => Sum.elim (V l i) 0) fun i => Sum.elim 0 (W l i),
    fun l i i' => ?_, fun l l' i i' hl => ?_, fun l i x => ?_⟩
  · rw [Fintype.sum_sum_type]
    rcases i with i | i <;> rcases i' with i' | i'
    · simp [h1]
    · simp
    · simp
    · simp [k1]
  · rw [Fintype.sum_sum_type]
    rcases i with i | i <;> rcases i' with i' | i'
    · simpa using h2 l l' i i' hl
    · simpa using hδ
    · simpa using hδ
    · simpa using k2 l l' i i' hl
  · rcases i with i | i <;> rcases x with x | x
    · exact h3 l i x
    · simpa using hδ
    · simpa using hδ
    · exact k3 l i x

theorem Good.empty : Good L δ (Fin 0) :=
  ⟨fun _ _ _ => 0, fun _ i => i.elim0, fun _ _ i => i.elim0, fun _ i => i.elim0⟩

theorem Good.add (hδ : 0 ≤ δ) {a b : ℕ} (h : Good L δ (Fin a)) (h' : Good L δ (Fin b)) :
    Good L δ (Fin (a + b)) :=
  (h.sum hδ h').congr finSumFinEquiv

theorem Good.mul (hδ : 0 ≤ δ) {a : ℕ} (h : Good L δ (Fin a)) (k : ℕ) : Good L δ (Fin (k * a)) := by
  induction k with
  | zero => rw [zero_mul]; exact Good.empty
  | succ k ih => rw [Nat.succ_mul]; exact ih.add hδ h

/-- The real form of the bases of dimension `q ^ 2` over the complex numbers. -/
theorem good_of_field {F : Type} [Field F] [Fintype F] [DecidableEq F] {χ : AddChar F ℂ}
    (hχ : χ ≠ 1) (a : Fin L ↪ F) (hδ : 1 / (Fintype.card F : ℝ) ≤ δ) :
    Good L δ ((F × F) × Bool) := by
  obtain ⟨t, ht⟩ := exists_no_root (F := F)
  let V : Fin L → (F × F) × Bool → (F × F) × Bool → ℝ := fun l i x =>
    match i.2, x.2 with
    | false, false => (vec χ t (a l) i.1 x.1).re
    | false, true => (vec χ t (a l) i.1 x.1).im
    | true, false => -(vec χ t (a l) i.1 x.1).im
    | true, true => (vec χ t (a l) i.1 x.1).re
  have hinner : ∀ l l' i i', ⟪vec χ t (a l) i, vec χ t (a l') i'⟫_ℂ =
      ⟨∑ x, ((vec χ t (a l) i x).re * (vec χ t (a l') i' x).re +
        (vec χ t (a l) i x).im * (vec χ t (a l') i' x).im),
        ∑ x, ((vec χ t (a l) i x).re * (vec χ t (a l') i' x).im -
        (vec χ t (a l) i x).im * (vec χ t (a l') i' x).re)⟩ := by
    intro l l' i i'
    rw [PiLp.inner_apply]
    apply Complex.ext
    · rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    · rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [RCLike.inner_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
  have hV : ∀ l l' i i', ∑ x, V l i x * V l' i' x =
      if i.2 = i'.2 then (⟪vec χ t (a l) i.1, vec χ t (a l') i'.1⟫_ℂ).re
      else if i.2 then (⟪vec χ t (a l) i.1, vec χ t (a l') i'.1⟫_ℂ).im
      else -(⟪vec χ t (a l) i.1, vec χ t (a l') i'.1⟫_ℂ).im := by
    rintro l l' ⟨i, s⟩ ⟨i', s'⟩
    rw [hinner, Fintype.sum_prod_type]
    cases s <;> cases s' <;>
      simp only [V, Fintype.sum_bool, if_true, Bool.false_eq_true, Bool.true_eq_false, if_false,
        ← Finset.sum_neg_distrib] <;>
      exact Finset.sum_congr rfl fun x _ => by ring
  refine ⟨V, fun l i i' => ?_, fun l l' i i' hl => ?_, fun l i x => ?_⟩
  · rw [hV]
    have h := (orthonormal_iff_ite.1 (orthonormal_vec hχ t (a l))) i.1 i'.1
    rw [h]
    rcases i with ⟨i, s⟩
    rcases i' with ⟨i', s'⟩
    by_cases h1 : i = i' <;> by_cases h2 : s = s' <;> simp [h1, h2]
  · rw [hV]
    have h := (norm_inner_vec hχ ht (fun h' => hl (a.injective h')) i.1 i'.1).le.trans hδ
    have h1 := (Complex.abs_re_le_norm _).trans h
    have h2 := (Complex.abs_im_le_norm _).trans h
    split_ifs
    · exact h1
    · exact h2
    · rwa [abs_neg]
  · have hn : ‖vec χ t (a l) i.1 x.1‖ = 1 / (Fintype.card F : ℝ) := by
      have := norm_inner_single χ t (a l) i.1 x.1
      rwa [EuclideanSpace.inner_single_right, one_mul, RCLike.norm_conj] at this
    have h1 := (Complex.abs_re_le_norm _).trans (hn.le.trans hδ)
    have h2 := (Complex.abs_im_le_norm _).trans (hn.le.trans hδ)
    rcases i with ⟨i, s⟩
    rcases x with ⟨x, u⟩
    cases s <;> cases u
    · exact h1
    · exact h2
    · simpa [V] using h2
    · exact h1

/-- Dimension `2 p ^ 2` for a prime `p`. -/
theorem good_prime {p : ℕ} [Fact p.Prime] (hL : L ≤ p) (hδ : 1 / (p : ℝ) ≤ δ) :
    Good L δ (Fin (2 * p ^ 2)) := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (α := Fin L) (β := ZMod p)
    (by rw [Fintype.card_fin, ZMod.card]; exact hL)
  have hχ : (ZMod.stdAddChar : AddChar (ZMod p) ℂ) ≠ 1 := by
    intro h
    have h1 := ZMod.injective_stdAddChar (N := p) (a₁ := 1) (a₂ := 0) (by rw [h]; rfl)
    exact one_ne_zero h1
  have h := good_of_field (δ := δ) hχ a (by rwa [ZMod.card])
  refine h.congr (Fintype.equivFinOfCardEq ?_)
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
  ring

/-- All sufficiently large even dimensions. -/
theorem exists_good (L : ℕ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → Good L δ (Fin (2 * N)) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (L + K + 1)
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (p + 1)
  have : Fact p.Prime := ⟨hpp⟩
  have : Fact q.Prime := ⟨hqp⟩
  have hδp : ∀ r : ℕ, K ≤ r → 1 / (r : ℝ) ≤ δ := fun r hr => by
    have h1 : (K : ℝ) ≤ r := by exact_mod_cast hr
    have h0 : 0 < 1 / δ := by positivity
    rw [div_le_iff₀ (by linarith), ← div_le_iff₀' hδ]
    linarith
  have hcop : Nat.Coprime (p ^ 2) (q ^ 2) :=
    ((Nat.coprime_primes hpp hqp).2 (by omega)).pow 2 2
  refine ⟨p ^ 2 * q ^ 2, fun N hN => ?_⟩
  -- two coprime sizes
  obtain ⟨b, hb, hbN⟩ : ∃ b < p ^ 2, b * q ^ 2 ≡ N [MOD p ^ 2] := by
    have hp0 : 0 < p ^ 2 := by have := hpp.pos; positivity
    obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hcop.symm 0 N
    obtain ⟨r, rfl⟩ := (Nat.modEq_zero_iff_dvd).1 hc1
    refine ⟨r % p ^ 2, Nat.mod_lt _ hp0, ?_⟩
    calc r % p ^ 2 * q ^ 2 ≡ r * q ^ 2 [MOD p ^ 2] := (Nat.mod_modEq _ _).mul_right _
      _ = q ^ 2 * r := mul_comm _ _
      _ ≡ N [MOD p ^ 2] := hc2
  have hle : b * q ^ 2 ≤ N := (Nat.mul_le_mul_right _ hb.le).trans hN
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hle).1 hbN
  have hN2 : 2 * N = c * (2 * p ^ 2) + b * (2 * q ^ 2) := by
    have : N = p ^ 2 * c + b * q ^ 2 := by omega
    rw [this]
    ring
  rw [hN2]
  exact ((good_prime (by omega) (hδp p (by omega))).mul hδ.le c).add hδ.le
    ((good_prime (by omega) (hδp q (by omega))).mul hδ.le b)

end Good

end BasesDim
