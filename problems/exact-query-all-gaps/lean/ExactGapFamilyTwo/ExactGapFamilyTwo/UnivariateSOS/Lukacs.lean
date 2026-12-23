import ExactGapFamilyTwo.UnivariateSOS.TwoSquares

/-!
# Lukács' theorem on an interval, with degree bounds

For `a < b` and a real polynomial `p` of degree `d` nonnegative on `[a, b]`:
* `d` even: `p = s + (X - a)(b - X) t` with `s`, `t` sums of squares, `deg s ≤ d`,
  `t = 0 ∨ deg t + 2 ≤ d`;
* `d` odd: `p = (X - a) s + (b - X) t` with `s`, `t` sums of squares, `deg s + 1 ≤ d`,
  `deg t + 1 ≤ d`.

Proof: strong induction on the degree over the factors given by
`UnivariateSOS.root_or_quadratic_factor`. A factor `(X - u)^2 + v^2` (`v ≠ 0`) and a double
root inside `(a, b)` multiply both forms by a square of degree two. A real root `x₀ ≤ a`
contributes `X - x₀ = (X - a) + (a - x₀)`, a real root `x₀ ≥ b` contributes
`x₀ - X = (b - X) + (x₀ - b)`; the closure lemmas below show that multiplying the form of
degree `d` by `X - a`, by `b - X`, or by a nonnegative constant viewed in degree `d + 1`
(through `(X - a) + (b - X) = b - a`) yields the form of degree `d + 1`.
-/

set_option autoImplicit false

open Polynomial Set Filter Topology

namespace UnivariateSOS

variable {a b : ℝ}

/-- Even Lukács form of degree `d` on `[a, b]`. -/
def EvenRep (a b : ℝ) (d : ℕ) (p : ℝ[X]) : Prop :=
  ∃ s t : ℝ[X], IsSumSq s ∧ IsSumSq t ∧ s.natDegree ≤ d ∧ (t = 0 ∨ t.natDegree + 2 ≤ d) ∧
    p = s + (X - C a) * (C b - X) * t

/-- Odd Lukács form of degree `d` on `[a, b]`. -/
def OddRep (a b : ℝ) (d : ℕ) (p : ℝ[X]) : Prop :=
  ∃ s t : ℝ[X], IsSumSq s ∧ IsSumSq t ∧ s.natDegree + 1 ≤ d ∧ t.natDegree + 1 ≤ d ∧
    p = (X - C a) * s + (C b - X) * t

/-- The Lukács form of degree `d`, chosen by the parity of `d`. -/
def Rep (a b : ℝ) (d : ℕ) (p : ℝ[X]) : Prop :=
  (Even d → EvenRep a b d p) ∧ (Odd d → OddRep a b d p)

/-! ### Small facts -/

theorem isSumSq_sq (g : ℝ[X]) : IsSumSq (g ^ 2) := by
  rw [sq]; exact IsSumSq.mul_self g

theorem isSumSq_C {c : ℝ} (hc : 0 ≤ c) : IsSumSq (C c) := by
  have h : C c = C (Real.sqrt c) * C (Real.sqrt c) := by
    rw [← C_mul, Real.mul_self_sqrt hc]
  rw [h]; exact IsSumSq.mul_self _

theorem natDegree_lin_a (a : ℝ) : (X - C a : ℝ[X]).natDegree ≤ 1 :=
  (natDegree_X_sub_C a).le

theorem natDegree_lin_b (b : ℝ) : (C b - X : ℝ[X]).natDegree ≤ 1 := by
  have h : (C b - X : ℝ[X]) = -(X - C b) := by ring
  rw [h, natDegree_neg]; exact (natDegree_X_sub_C b).le

theorem natDegree_sq_le {g : ℝ[X]} (hg : g.natDegree ≤ 1) : (g ^ 2).natDegree ≤ 2 :=
  natDegree_pow_le_of_le 2 hg

/-- The degree condition `t = 0 ∨ deg t + 2 ≤ d` bounds `deg (g t)` for `deg g ≤ 2`. -/
theorem natDegree_mul_le_of_D2 {d : ℕ} {g t : ℝ[X]} (hg : g.natDegree ≤ 2)
    (ht : t = 0 ∨ t.natDegree + 2 ≤ d) : (g * t).natDegree ≤ d := by
  rcases ht with rfl | ht
  · simp
  · exact (natDegree_mul_le_of_le hg le_rfl).trans (by omega)

theorem D2_add {d : ℕ} {t₁ t₂ : ℝ[X]} (h₁ : t₁ = 0 ∨ t₁.natDegree + 2 ≤ d)
    (h₂ : t₂ = 0 ∨ t₂.natDegree + 2 ≤ d) : t₁ + t₂ = 0 ∨ (t₁ + t₂).natDegree + 2 ≤ d := by
  rcases h₁ with rfl | h₁
  · simpa using h₂
  rcases h₂ with rfl | h₂
  · simp [h₁]
  right
  have := natDegree_add_le t₁ t₂
  have : max t₁.natDegree t₂.natDegree + 2 ≤ d := by omega
  omega

theorem D2_mul {d k : ℕ} {g t : ℝ[X]} (hg : g.natDegree ≤ k)
    (ht : t = 0 ∨ t.natDegree + 2 ≤ d) : g * t = 0 ∨ (g * t).natDegree + 2 ≤ d + k := by
  rcases ht with rfl | ht
  · simp
  · right
    have := natDegree_mul_le_of_le hg (le_refl t.natDegree)
    omega

/-- `C (b - a)⁻¹ * ((b - X) + (X - a)) = 1` for `a < b`. -/
theorem inv_mul_width (hab : a < b) :
    C (b - a)⁻¹ * ((C b - X) + (X - C a)) = 1 := by
  have h : (C b - X) + (X - C a) = C (b - a) := by rw [C_sub]; ring
  rw [h, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hab.ne'), C_1]

theorem isSumSq_inv_width (hab : a < b) : IsSumSq (C (b - a)⁻¹) :=
  isSumSq_C (inv_nonneg.mpr (sub_nonneg.mpr hab.le))

/-! ### Closure of the forms -/

theorem EvenRep.add {d : ℕ} {p q : ℝ[X]} (hp : EvenRep a b d p) (hq : EvenRep a b d q) :
    EvenRep a b d (p + q) := by
  obtain ⟨s₁, t₁, hs₁, ht₁, ds₁, dt₁, rfl⟩ := hp
  obtain ⟨s₂, t₂, hs₂, ht₂, ds₂, dt₂, rfl⟩ := hq
  refine ⟨s₁ + s₂, t₁ + t₂, hs₁.add hs₂, ht₁.add ht₂,
    (natDegree_add_le _ _).trans (max_le ds₁ ds₂), D2_add dt₁ dt₂, by ring⟩

theorem OddRep.add {d : ℕ} {p q : ℝ[X]} (hp : OddRep a b d p) (hq : OddRep a b d q) :
    OddRep a b d (p + q) := by
  obtain ⟨s₁, t₁, hs₁, ht₁, ds₁, dt₁, rfl⟩ := hp
  obtain ⟨s₂, t₂, hs₂, ht₂, ds₂, dt₂, rfl⟩ := hq
  refine ⟨s₁ + s₂, t₁ + t₂, hs₁.add hs₂, ht₁.add ht₂, ?_, ?_, by ring⟩
  · have := natDegree_add_le s₁ s₂
    have : max s₁.natDegree s₂.natDegree + 1 ≤ d := by omega
    omega
  · have := natDegree_add_le t₁ t₂
    have : max t₁.natDegree t₂.natDegree + 1 ≤ d := by omega
    omega

/-- Multiplication by a sum of squares of degree at most two raises the degree by two. -/
theorem EvenRep.mul_sumSq {d : ℕ} {p q : ℝ[X]} (hq : IsSumSq q) (dq : q.natDegree ≤ 2)
    (hp : EvenRep a b d p) : EvenRep a b (d + 2) (q * p) := by
  obtain ⟨s, t, hs, ht, ds, dt, rfl⟩ := hp
  refine ⟨q * s, q * t, hq.mul hs, hq.mul ht, ?_, D2_mul dq dt, by ring⟩
  exact (natDegree_mul_le_of_le dq ds).trans (by omega)

theorem OddRep.mul_sumSq {d : ℕ} {p q : ℝ[X]} (hq : IsSumSq q) (dq : q.natDegree ≤ 2)
    (hp : OddRep a b d p) : OddRep a b (d + 2) (q * p) := by
  obtain ⟨s, t, hs, ht, ds, dt, rfl⟩ := hp
  refine ⟨q * s, q * t, hq.mul hs, hq.mul ht, ?_, ?_, by ring⟩
  · have := natDegree_mul_le_of_le dq (le_refl s.natDegree); omega
  · have := natDegree_mul_le_of_le dq (le_refl t.natDegree); omega

theorem EvenRep.C_mul {d : ℕ} {p : ℝ[X]} {c : ℝ} (hc : 0 ≤ c) (hp : EvenRep a b d p) :
    EvenRep a b d (C c * p) := by
  obtain ⟨s, t, hs, ht, ds, dt, rfl⟩ := hp
  refine ⟨C c * s, C c * t, (isSumSq_C hc).mul hs, (isSumSq_C hc).mul ht,
    (natDegree_C_mul_le c s).trans ds, ?_, by ring⟩
  have := D2_mul (k := 0) (g := C c) (by rw [natDegree_C]) dt
  simpa using this

theorem OddRep.C_mul {d : ℕ} {p : ℝ[X]} {c : ℝ} (hc : 0 ≤ c) (hp : OddRep a b d p) :
    OddRep a b d (C c * p) := by
  obtain ⟨s, t, hs, ht, ds, dt, rfl⟩ := hp
  refine ⟨C c * s, C c * t, (isSumSq_C hc).mul hs, (isSumSq_C hc).mul ht, ?_, ?_, by ring⟩
  · have := natDegree_C_mul_le c s; omega
  · have := natDegree_C_mul_le c t; omega

/-- Odd form of degree `d` times `X - a` is the even form of degree `d + 1`. -/
theorem OddRep.mul_X_sub {d : ℕ} {p : ℝ[X]} (hp : OddRep a b d p) :
    EvenRep a b (d + 1) ((X - C a) * p) := by
  obtain ⟨s, t, hs, ht, ds, dt, rfl⟩ := hp
  refine ⟨(X - C a) ^ 2 * s, t, (isSumSq_sq _).mul hs, ht, ?_, Or.inr (by omega), by ring⟩
  have := natDegree_mul_le_of_le (natDegree_sq_le (natDegree_lin_a a)) (le_refl s.natDegree)
  omega

/-- Odd form of degree `d` times `b - X` is the even form of degree `d + 1`. -/
theorem OddRep.mul_sub_X {d : ℕ} {p : ℝ[X]} (hp : OddRep a b d p) :
    EvenRep a b (d + 1) ((C b - X) * p) := by
  obtain ⟨s, t, hs, ht, ds, dt, rfl⟩ := hp
  refine ⟨(C b - X) ^ 2 * t, s, (isSumSq_sq _).mul ht, hs, ?_, Or.inr (by omega), by ring⟩
  have := natDegree_mul_le_of_le (natDegree_sq_le (natDegree_lin_b b)) (le_refl t.natDegree)
  omega

/-- The odd form of degree `d` is an even form of degree `d + 1`. -/
theorem OddRep.lift (hab : a < b) {d : ℕ} {p : ℝ[X]} (hp : OddRep a b d p) :
    EvenRep a b (d + 1) p := by
  obtain ⟨s, t, hs, ht, ds, dt, rfl⟩ := hp
  refine ⟨C (b - a)⁻¹ * ((X - C a) ^ 2 * s + (C b - X) ^ 2 * t), C (b - a)⁻¹ * (s + t),
    (isSumSq_inv_width hab).mul (((isSumSq_sq _).mul hs).add ((isSumSq_sq _).mul ht)),
    (isSumSq_inv_width hab).mul (hs.add ht), ?_, Or.inr ?_, ?_⟩
  · refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
    · have := natDegree_mul_le_of_le (natDegree_sq_le (natDegree_lin_a a)) (le_refl s.natDegree)
      omega
    · have := natDegree_mul_le_of_le (natDegree_sq_le (natDegree_lin_b b)) (le_refl t.natDegree)
      omega
  · have h1 := natDegree_C_mul_le (b - a)⁻¹ (s + t)
    have h2 := natDegree_add_le s t
    have : max s.natDegree t.natDegree + 1 ≤ d := by omega
    omega
  · linear_combination (-((X - C a) * s + (C b - X) * t)) * inv_mul_width hab

/-- Even form of degree `d` times `X - a` is the odd form of degree `d + 1`. -/
theorem EvenRep.mul_X_sub {d : ℕ} {p : ℝ[X]} (hp : EvenRep a b d p) :
    OddRep a b (d + 1) ((X - C a) * p) := by
  obtain ⟨s, t, hs, ht, ds, dt, rfl⟩ := hp
  refine ⟨s, (X - C a) ^ 2 * t, hs, (isSumSq_sq _).mul ht, by omega, ?_, by ring⟩
  have := natDegree_mul_le_of_D2 (natDegree_sq_le (natDegree_lin_a a)) dt
  omega

/-- Even form of degree `d` times `b - X` is the odd form of degree `d + 1`. -/
theorem EvenRep.mul_sub_X {d : ℕ} {p : ℝ[X]} (hp : EvenRep a b d p) :
    OddRep a b (d + 1) ((C b - X) * p) := by
  obtain ⟨s, t, hs, ht, ds, dt, rfl⟩ := hp
  refine ⟨(C b - X) ^ 2 * t, s, (isSumSq_sq _).mul ht, hs, ?_, by omega, by ring⟩
  have := natDegree_mul_le_of_D2 (natDegree_sq_le (natDegree_lin_b b)) dt
  omega

/-- The even form of degree `d` is an odd form of degree `d + 1`. -/
theorem EvenRep.lift (hab : a < b) {d : ℕ} {p : ℝ[X]} (hp : EvenRep a b d p) :
    OddRep a b (d + 1) p := by
  obtain ⟨s, t, hs, ht, ds, dt, rfl⟩ := hp
  refine ⟨C (b - a)⁻¹ * (s + (C b - X) ^ 2 * t), C (b - a)⁻¹ * (s + (X - C a) ^ 2 * t),
    (isSumSq_inv_width hab).mul (hs.add ((isSumSq_sq _).mul ht)),
    (isSumSq_inv_width hab).mul (hs.add ((isSumSq_sq _).mul ht)), ?_, ?_, ?_⟩
  · have h1 := natDegree_C_mul_le (b - a)⁻¹ (s + (C b - X) ^ 2 * t)
    have h2 := natDegree_add_le s ((C b - X) ^ 2 * t)
    have h3 := natDegree_mul_le_of_D2 (natDegree_sq_le (natDegree_lin_b b)) dt
    have : max s.natDegree ((C b - X) ^ 2 * t).natDegree ≤ d := max_le ds h3
    omega
  · have h1 := natDegree_C_mul_le (b - a)⁻¹ (s + (X - C a) ^ 2 * t)
    have h2 := natDegree_add_le s ((X - C a) ^ 2 * t)
    have h3 := natDegree_mul_le_of_D2 (natDegree_sq_le (natDegree_lin_a a)) dt
    have : max s.natDegree ((X - C a) ^ 2 * t).natDegree ≤ d := max_le ds h3
    omega
  · linear_combination (-(s + (X - C a) * (C b - X) * t)) * inv_mul_width hab

/-! ### The parity-indexed form -/

theorem odd_of_even_succ {d : ℕ} (h : Even (d + 1)) : Odd d :=
  Nat.not_even_iff_odd.mp (Nat.even_add_one.mp h)

theorem even_of_odd_succ {d : ℕ} (h : Odd (d + 1)) : Even d :=
  Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp h)

theorem Rep.add {d : ℕ} {p q : ℝ[X]} (hp : Rep a b d p) (hq : Rep a b d q) :
    Rep a b d (p + q) :=
  ⟨fun h => (hp.1 h).add (hq.1 h), fun h => (hp.2 h).add (hq.2 h)⟩

theorem Rep.C_mul {d : ℕ} {p : ℝ[X]} {c : ℝ} (hc : 0 ≤ c) (hp : Rep a b d p) :
    Rep a b d (C c * p) :=
  ⟨fun h => (hp.1 h).C_mul hc, fun h => (hp.2 h).C_mul hc⟩

theorem Rep.mul_sumSq {d : ℕ} {p q : ℝ[X]} (hq : IsSumSq q) (dq : q.natDegree ≤ 2)
    (hp : Rep a b d p) : Rep a b (d + 2) (q * p) := by
  refine ⟨fun h => (hp.1 ?_).mul_sumSq hq dq, fun h => (hp.2 ?_).mul_sumSq hq dq⟩
  · exact (Nat.even_add.mp h).mpr even_two
  · rcases h with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩

theorem Rep.mul_X_sub {d : ℕ} {p : ℝ[X]} (hp : Rep a b d p) :
    Rep a b (d + 1) ((X - C a) * p) :=
  ⟨fun h => (hp.2 (odd_of_even_succ h)).mul_X_sub,
    fun h => (hp.1 (even_of_odd_succ h)).mul_X_sub⟩

theorem Rep.mul_sub_X {d : ℕ} {p : ℝ[X]} (hp : Rep a b d p) :
    Rep a b (d + 1) ((C b - X) * p) :=
  ⟨fun h => (hp.2 (odd_of_even_succ h)).mul_sub_X,
    fun h => (hp.1 (even_of_odd_succ h)).mul_sub_X⟩

theorem Rep.lift (hab : a < b) {d : ℕ} {p : ℝ[X]} (hp : Rep a b d p) : Rep a b (d + 1) p :=
  ⟨fun h => (hp.2 (odd_of_even_succ h)).lift hab, fun h => (hp.1 (even_of_odd_succ h)).lift hab⟩

/-! ### The theorem -/

theorem rep_of_nonneg (hab : a < b) :
    ∀ n : ℕ, ∀ p : ℝ[X], p.natDegree = n → (∀ x ∈ Icc a b, 0 ≤ p.eval x) → Rep a b n p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hn hp
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hn
    have hc : 0 ≤ c := by simpa using hp a ⟨le_rfl, hab.le⟩
    refine ⟨fun _ => ⟨C c, 0, isSumSq_C hc, IsSumSq.zero, by rw [natDegree_C], Or.inl rfl,
      by ring⟩, fun h => absurd h (by decide)⟩
  have hp0 : p ≠ 0 := by rintro rfl; rw [natDegree_zero] at hn; omega
  rcases root_or_quadratic_factor (hn ▸ hpos) with ⟨x₀, r, hr⟩ | ⟨u, v, r, hv, hr⟩
  · have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hp0 hr
    have hdeg : n = r.natDegree + 1 := by
      rw [← hn, hr, natDegree_mul (X_sub_C_ne_zero x₀) hr0, natDegree_X_sub_C]; ring
    subst hr
    rcases le_or_gt x₀ a with hxa | hxa
    · -- root at or left of `a`
      have hrn : ∀ x ∈ Icc a b, 0 ≤ r.eval x := by
        refine nonneg_Icc_of_nonneg_Ioo hab fun x hx => ?_
        have h := hp x (Ioo_subset_Icc_self hx)
        rw [eval_mul, eval_sub, eval_X, eval_C] at h
        exact (mul_nonneg_iff_of_pos_left (by linarith [hx.1])).mp h
      have hR := ih r.natDegree (by omega) r rfl hrn
      have heq : (X - C x₀) * r = (X - C a) * r + C (a - x₀) * r := by rw [C_sub]; ring
      rw [hdeg, heq]
      exact hR.mul_X_sub.add ((hR.lift hab).C_mul (sub_nonneg.mpr hxa))
    rcases le_or_gt b x₀ with hbx | hbx
    · -- root at or right of `b`
      have hrn : ∀ x ∈ Icc a b, 0 ≤ (-r).eval x := by
        refine nonneg_Icc_of_nonneg_Ioo hab fun x hx => ?_
        have h := hp x (Ioo_subset_Icc_self hx)
        rw [eval_mul, eval_sub, eval_X, eval_C] at h
        rw [eval_neg]
        have h' : 0 ≤ (x₀ - x) * -r.eval x := by linarith
        exact (mul_nonneg_iff_of_pos_left (by linarith [hx.2])).mp h'
      have hR := ih (-r).natDegree (by rw [natDegree_neg]; omega) (-r) rfl hrn
      rw [natDegree_neg] at hR
      have heq : (X - C x₀) * r = (C b - X) * -r + C (x₀ - b) * -r := by rw [C_sub]; ring
      rw [hdeg, heq]
      exact hR.mul_sub_X.add ((hR.lift hab).C_mul (sub_nonneg.mpr hbx))
    · -- interior root: it is double
      have hmin : ∀ᶠ x in 𝓝 x₀, 0 ≤ ((X - C x₀) * r).eval x :=
        Filter.mem_of_superset (Icc_mem_nhds hxa hbx) fun x hx => hp x hx
      obtain ⟨s, hs⟩ := sq_dvd_of_isLocalMin rfl hmin
      have hs0 : s ≠ 0 := by rintro rfl; rw [mul_zero] at hs; exact hp0 hs
      have hdeg2 : n = s.natDegree + 2 := by
        rw [← hn, hs, natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero x₀)) hs0, natDegree_pow,
          natDegree_X_sub_C]; ring
      have hoff : ∀ x, x ≠ x₀ → x ∈ Icc a b → 0 ≤ s.eval x := by
        intro x hx hxI
        have h := hp x hxI
        rw [hs, eval_mul] at h
        have hq : 0 < ((X - C x₀) ^ 2 : ℝ[X]).eval x := by
          have := eval_quadratic_pos (v := 0) hx
          simpa using this
        exact (mul_nonneg_iff_of_pos_left hq).mp h
      have hsn : ∀ x ∈ Icc a b, 0 ≤ s.eval x := by
        intro x hx
        rcases le_total x x₀ with hle | hle
        · exact nonneg_Icc_of_nonneg_Ioo hxa
            (fun y hy => hoff y hy.2.ne ⟨hy.1.le, hy.2.le.trans hbx.le⟩) x ⟨hx.1, hle⟩
        · exact nonneg_Icc_of_nonneg_Ioo hbx
            (fun y hy => hoff y hy.1.ne' ⟨hxa.le.trans hy.1.le, hy.2.le⟩) x ⟨hle, hx.2⟩
      have hR := ih s.natDegree (by omega) s rfl hsn
      rw [hdeg2, hs]
      exact hR.mul_sumSq (isSumSq_sq _) (natDegree_sq_le (natDegree_lin_a x₀))
  · -- factor `(X - u)^2 + v^2` with `v ≠ 0`, positive everywhere
    have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hp0 hr
    have hdeg : n = r.natDegree + 2 := by
      rw [← hn, hr, natDegree_mul (quadratic_ne_zero u v) hr0, natDegree_quadratic]; ring
    have hrn : ∀ x ∈ Icc a b, 0 ≤ r.eval x := by
      intro x hx
      have h := hp x hx
      rw [hr, eval_mul] at h
      have hq : 0 < ((X - C u) ^ 2 + C v ^ 2 : ℝ[X]).eval x := by
        simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C]
        exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (lt_of_le_of_ne (sq_nonneg v) (Ne.symm (pow_ne_zero 2 hv)))
      exact (mul_nonneg_iff_of_pos_left hq).mp h
    have hR := ih r.natDegree (by omega) r rfl hrn
    rw [hdeg, hr]
    exact hR.mul_sumSq ((isSumSq_sq _).add (isSumSq_sq _))
      (natDegree_quadratic u v).le

/-- **Lukács' theorem on `[a, b]`** with the classical degree bounds. -/
theorem lukacs_interval (hab : a < b) (p : ℝ[X]) (hp : ∀ x ∈ Icc a b, 0 ≤ p.eval x) :
    (Even p.natDegree → ∃ s t : ℝ[X], IsSumSq s ∧ IsSumSq t ∧ s.natDegree ≤ p.natDegree ∧
        (t = 0 ∨ t.natDegree + 2 ≤ p.natDegree) ∧ p = s + (X - C a) * (C b - X) * t) ∧
      (Odd p.natDegree → ∃ s t : ℝ[X], IsSumSq s ∧ IsSumSq t ∧
        s.natDegree + 1 ≤ p.natDegree ∧ t.natDegree + 1 ≤ p.natDegree ∧
        p = (X - C a) * s + (C b - X) * t) :=
  rep_of_nonneg hab _ p rfl hp

end UnivariateSOS
