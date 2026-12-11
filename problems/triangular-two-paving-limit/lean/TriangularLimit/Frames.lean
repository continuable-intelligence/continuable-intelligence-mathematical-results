import TriangularLimit.Tail

set_option autoImplicit false

/-!
# Random frames

One step replaces the vector number `p` of an orthonormal basis by a combination with signs of the
vectors with indices in `Q`, and keeps those with indices outside `Q`. The number of sequences of
signs for which the vectors `p₁, …, p_J` obtained in `J` steps are bad is small.
-/

namespace TriangularLimit

open Finset
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Orthonormal bases of `ℂ^ι`. -/
abbrev Frame (ι : Type) [Fintype ι] [DecidableEq ι] : Type :=
  OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)

/-- The combination with signs of the vectors with indices in `Q`. -/
noncomputable def mix (b : Frame ι) (Q : Finset ι) (ε : ι → ℤˣ) : EuclideanSpace ℂ ι :=
  ((√(Q.card : ℝ))⁻¹ : ℂ) • ∑ q ∈ Q, (sg ε q : ℂ) • b q

theorem exists_step (b : Frame ι) {Q : Finset ι} {p : ι} (hp : p ∈ Q) (ε : ι → ℤˣ) :
    ∃ b' : Frame ι, b' p = mix b Q ε ∧ ∀ q, q ∉ Q → b' q = b q := by
  have hcard : 0 < Q.card := card_pos.2 ⟨p, hp⟩
  have hc : ((√(Q.card : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < √(Q.card : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hcard)
    exact_mod_cast this.ne'
  have horth : ∀ q, q ∉ Q → (inner ℂ (b q) (mix b Q ε) : ℂ) = 0 := fun q hq => by
    rw [mix, inner_smul_right, inner_sum, sum_eq_zero fun l hl => ?_, mul_zero]
    have hql : q ≠ l := fun h => hq (h ▸ hl)
    rw [inner_smul_right, b.inner_eq_ite, if_neg hql, mul_zero]
  have hnorm : ‖mix b Q ε‖ = 1 := by
    have h1 : ‖∑ q ∈ Q, (sg ε q : ℂ) • b q‖ ^ 2 = Q.card := by
      have h2 : ∑ q ∈ Q, (sg ε q : ℂ) • b q =
          ∑ q, (if q ∈ Q then (sg ε q : ℂ) else 0) • b q := by
        rw [← sum_filter_add_sum_filter_not univ (fun q => q ∈ Q),
          sum_eq_zero (s := univ.filter fun q => q ∉ Q) fun q hq => by
            rw [if_neg (mem_filter.1 hq).2, zero_smul], add_zero, filter_mem_eq_inter,
          univ_inter]
        exact sum_congr rfl fun q hq => by rw [if_pos hq]
      rw [h2, ← b.repr.symm_apply_apply (∑ q, (if q ∈ Q then (sg ε q : ℂ) else 0) • b q),
        LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
      have h3 : ∀ i, (b.repr (∑ q, (if q ∈ Q then (sg ε q : ℂ) else 0) • b q)) i =
          if i ∈ Q then (sg ε i : ℂ) else 0 := fun i => by
        rw [b.repr_apply_apply, inner_sum, sum_eq_single i]
        · rw [inner_smul_right, b.inner_eq_ite, if_pos rfl, mul_one]
        · intro q _ hq
          rw [inner_smul_right, b.inner_eq_ite, if_neg hq.symm, mul_zero]
        · exact fun h => absurd (mem_univ i) h
      have h4 : ∀ i, ‖(b.repr (∑ q, (if q ∈ Q then (sg ε q : ℂ) else 0) • b q)) i‖ ^ 2 =
          if i ∈ Q then 1 else 0 := fun i => by
        rw [h3]
        split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, sg_sq]
        · simp
      simp_rw [h4]
      simp
    have h5 : ‖mix b Q ε‖ ^ 2 = 1 := by
      rw [mix, norm_smul, mul_pow, h1, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by positivity)]
      exact inv_mul_cancel₀ (by exact_mod_cast hcard.ne')
    nlinarith [norm_nonneg (mix b Q ε)]
  set v : ι → EuclideanSpace ℂ ι := fun q => if q = p then mix b Q ε else b q with hv
  have hvs : Orthonormal ℂ (({p} ∪ (Q : Set ι)ᶜ : Set ι).domRestrict v) := by
    have hcase : ∀ i : (({p} ∪ (Q : Set ι)ᶜ : Set ι)), (i : ι) = p ∨ (i : ι) ∉ Q := fun i => by
      rcases i.2 with h | h
      · exact Or.inl h
      · exact Or.inr h
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · simp only [Set.domRestrict_apply, hv]
      split_ifs
      · exact hnorm
      · exact b.norm_eq_one _
    · have hne : (i : ι) ≠ j := fun h => hij (Subtype.ext h)
      simp only [Set.domRestrict_apply, hv]
      split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [← inner_conj_symm, horth _ ((hcase j).resolve_left h2), map_zero]
      · exact horth _ ((hcase i).resolve_left h1)
      · rw [b.inner_eq_ite, if_neg hne]
  obtain ⟨b', hb'⟩ := hvs.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b', ?_, fun q hq => ?_⟩
  · rw [hb' p (Or.inl rfl), hv]
    simp
  · rw [hb' q (Or.inr (by simpa using hq)), hv]
    simp only
    have hqp : q ≠ p := fun h => hq (h ▸ hp)
    rw [if_neg hqp]

open Classical in
/-- One step. -/
noncomputable def step (b : Frame ι) (Q : Finset ι) (p : ι) (ε : ι → ℤˣ) : Frame ι :=
  if hp : p ∈ Q then (exists_step b hp ε).choose else b

theorem step_self (b : Frame ι) {Q : Finset ι} {p : ι} (hp : p ∈ Q) (ε : ι → ℤˣ) :
    step b Q p ε p = mix b Q ε := by
  rw [step, dif_pos hp]
  exact (exists_step b hp ε).choose_spec.1

theorem step_of_notMem (b : Frame ι) {Q : Finset ι} (p : ι) (ε : ι → ℤˣ) {q : ι} (hq : q ∉ Q) :
    step b Q p ε q = b q := by
  rw [step]
  split_ifs with hp
  · exact (exists_step b hp ε).choose_spec.2 q hq
  · rfl

/-- The sum of `f` over all sequences of steps. -/
noncomputable def total (f : Frame ι → ℝ≥0∞) : List ι → Frame ι → Finset ι → ℝ≥0∞
  | [], b, _ => f b
  | p :: ps, b, Q => ∑ ε : ι → ℤˣ, total f ps (step b Q p ε) (Q.erase p)

theorem total_const (c : ℝ≥0∞) (f : Frame ι → ℝ≥0∞) (hf : ∀ b, f b = c) (ps : List ι) :
    ∀ (b : Frame ι) (Q : Finset ι),
      total f ps b Q = (Fintype.card (ι → ℤˣ) : ℝ≥0∞) ^ ps.length * c := by
  induction ps with
  | nil => intro b Q; simp [total, hf]
  | cons p ps ih =>
    intro b Q
    rw [total, sum_congr rfl fun ε _ => ih _ _, sum_const, card_univ, nsmul_eq_mul,
      List.length_cons, pow_succ]
    ring

/-- If the vector `p₀` is not bad, all later terms vanish. -/
theorem total_eq_zero (f : Frame ι → ℝ≥0∞) (e : ι → EuclideanSpace ℂ ι) (X : Finset ι)
    (Bad : EuclideanSpace ℂ ι → Prop) {p₀ : ι}
    (hf : ∀ b : Frame ι, (∀ p ∈ X, b p = e p) → ¬ Bad (b p₀) → f b = 0) (ps : List ι) :
    ∀ (b : Frame ι) (Q : Finset ι), p₀ ∉ Q → (∀ p ∈ X, p ∉ Q) → (∀ p ∈ X, b p = e p) →
      ¬ Bad (b p₀) → total f ps b Q = 0 := by
  induction ps with
  | nil => intro b Q _ _ h1 h2; exact hf b h1 h2
  | cons p ps ih =>
    intro b Q hp₀ hX h1 h2
    rw [total]
    refine sum_eq_zero fun ε _ => ih _ _ (fun h => hp₀ (mem_of_mem_erase h))
      (fun p hp h => hX p hp (mem_of_mem_erase h)) (fun p hp => ?_) ?_
    · rw [step_of_notMem b _ ε (hX p hp), h1 p hp]
    · rwa [step_of_notMem b _ ε hp₀]

/-- The number of sequences of steps. -/
theorem total_le (f : Frame ι → ℝ≥0∞) (hf1 : ∀ b, f b ≤ 1) (e : ι → EuclideanSpace ℂ ι)
    (X Y : Finset ι) (Bad : EuclideanSpace ℂ ι → Prop) (D : ℕ) (β : ℝ≥0∞)
    (hf : ∀ b : Frame ι, (∀ p ∈ X, b p = e p) → ∀ p ∈ Y, ¬ Bad (b p) → f b = 0)
    (hβ : ∀ (b : Frame ι) (Q : Finset ι), D ≤ Q.card →
      (open Classical in ((univ.filter fun ε : ι → ℤˣ => Bad (mix b Q ε)).card : ℝ≥0∞)) ≤ β)
    (ps : List ι) : ∀ (b : Frame ι) (Q : Finset ι), ps.Nodup → (∀ p ∈ ps, p ∈ Q ∧ p ∈ Y) →
      (∀ p ∈ X, p ∉ Q) → (∀ p ∈ X, b p = e p) → D + ps.length ≤ Q.card + 1 →
      total f ps b Q ≤ β ^ ps.length := by
  classical
  induction ps with
  | nil => intro b Q _ _ _ _ _; simpa [total] using hf1 b
  | cons p ps ih =>
    intro b Q hnd hmem hX hb hcard
    rw [List.length_cons] at hcard
    have hpQ := (hmem p List.mem_cons_self).1
    have hpY := (hmem p List.mem_cons_self).2
    have hnd' := List.nodup_cons.1 hnd
    have hterm : ∀ ε, total f ps (step b Q p ε) (Q.erase p) ≤
        if Bad (mix b Q ε) then β ^ ps.length else 0 := fun ε => by
      have hfix : ∀ q ∈ X, step b Q p ε q = e q := fun q hq => by
        rw [step_of_notMem b _ ε (hX q hq), hb q hq]
      split_ifs with hbad
      · refine ih _ _ hnd'.2 (fun q hq => ⟨mem_erase.2 ⟨fun h => hnd'.1 (h ▸ hq),
          (hmem q (List.mem_cons_of_mem _ hq)).1⟩, (hmem q (List.mem_cons_of_mem _ hq)).2⟩)
          (fun q hq h => hX q hq (mem_of_mem_erase h)) hfix ?_
        rw [card_erase_of_mem hpQ]
        omega
      · refine le_of_eq (total_eq_zero f e X Bad (p₀ := p)
          (fun b' h1 h2 => hf b' h1 p hpY h2) ps _ _ (notMem_erase p Q)
          (fun q hq h => hX q hq (mem_of_mem_erase h)) hfix ?_)
        rwa [step_self b hpQ]
    rw [total, List.length_cons, pow_succ]
    calc _ ≤ ∑ ε : ι → ℤˣ, (if Bad (mix b Q ε) then β ^ ps.length else 0) :=
          sum_le_sum fun ε _ => hterm ε
      _ = ((univ.filter fun ε : ι → ℤˣ => Bad (mix b Q ε)).card : ℝ≥0∞) * β ^ ps.length := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ β * β ^ ps.length := by
          refine mul_le_mul_left ?_ _
          convert hβ b Q (by omega)
      _ = β ^ ps.length * β := mul_comm _ _

end TriangularLimit
