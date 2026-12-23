import ExactGapFamilyTwo.Odd
import ExactGapFamilyTwo.Reduction

/-!
# Reduction of the top step to the base `G(d)`, without the base `B2`

The top step `U(d + 4, d + 1)` of the main routine (the upper half of `Statement` at `n = d + 4`)
is decomposed here inside the kernel calculus `Solv`, with no base of the subroutine `R`:

* one uniform query over a fixed set `B = {b₀, b₁, b₂, b₃}` of four variables of `A` gives the
  kernel `¼ ∑_{j ∈ B} x_j y_j = 1/16 (s_B s_B' + ½ ∑_{i, j ∈ B} (x_i - x_j)(y_i - y_j))`
  (`pair_sum`);
* the part of the pair `i, j` lives on the inputs with `x_i ≠ x_j`, where the sum over `A` equals
  the sum over `A \ {i, j}`: it is `U(d + 2, d)` (`U_minority_all`);
* the part `s_B s_B'` is split by one measured product `x_{b₀} x_{b₁}`:
  - unequal (`x_{b₁} = -x_{b₀}`): the part lives on `x_{b₂} = x_{b₃} = z`, the sum over `A` is
    `2z + s_C` with `C = A \ B`, and the input is accepted iff `z s_C = d - 2`, that is, iff the
    `d` signs on `C` have exactly one sign different from the reference `x_{b₂}`. This is decided
    with `d - 1` queries by the invariant `V d` of the recursion of Yao and Ye followed by one
    measured product of the returned majority index with the reference (`exact_one_of_V`);
  - equal (`x_{b₁} = x_{b₀} = w`): the part lives on the inputs where `x_{b₂}, x_{b₃}` are not
    both `-w`, and the input is accepted iff `w (x_{b₂} + x_{b₃} + s_C) = d - 2`, i.e. iff exactly
    two of the `d + 2` signs on `{b₂, b₃} ∪ C` differ from the reference `x_{b₀}`. This is the
    base `G(d)` (`BaseG`), with `d - 1` queries.

The reference variable plays the part of the constants of the sketch: a query of the reference
multiplies the kernel by `w w'`, which in the variables `y = w x` is an idle step, so no
bookkeeping of the phase `z` is needed in this form.

Main results: `exact_one_of_V`, `U_top_of_G`, `upper_of_G_at`, `upper_of_G`, `statement_of_G`.
The hypothesis `BaseG` (or `BaseGAll`) is the subject of these implications, not a premise of
`Statement`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

variable {X ι : Type}

/-- `V m` for every `m ≥ 4`. -/
theorem V_of_four_le [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {m : ℕ}
    (hm : 4 ≤ m) : V χ f m := by
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h := V_even hχ (f := f) (k - 2)
    rwa [show 2 * (k - 2) + 4 = m by omega] at h
  · have h := V_odd hχ (f := f) (k - 2)
    rwa [show 2 * (k - 2) + 5 = m by omega] at h

/-- A Gram kernel that vanishes at every accepting input decides `f` with no query. -/
theorem solv_of_acc [Fintype ι] {χ : X → ι → ℝ} {f : X → Bool} {K : X → X → ℝ}
    (hK : IsGram K) (h : ∀ x y, f x = true → K x y = 0) : Solv χ f 0 K := by
  refine ⟨hK, fun x y hxy => ?_⟩
  cases hfx : f x with
  | true => exact h x y hfx
  | false =>
    have hfy : f y = true := by
      cases hfy : f y with
      | true => rfl
      | false => exact absurd (hfx.trans hfy.symm) hxy
    rw [hK.symm]
    exact h y x hfy

/-- A Gram kernel that vanishes at every rejecting input decides `f` with no query. -/
theorem solv_of_rej [Fintype ι] {χ : X → ι → ℝ} {f : X → Bool} {K : X → X → ℝ}
    (hK : IsGram K) (h : ∀ x y, f x = false → K x y = 0) : Solv χ f 0 K := by
  refine ⟨hK, fun x y hxy => ?_⟩
  cases hfx : f x with
  | false => exact h x y hfx
  | true =>
    have hfy : f y = false := by
      cases hfy : f y with
      | true => exact absurd (hfx.trans hfy.symm) hxy
      | false => rfl
    rw [hK.symm]
    exact h y x hfy

/-- **Exactly one sign against a reference** (`EXACT_1` on `m` signs relative to the sign of a
reference variable `r`) with `m - 1` queries: the invariant `V m` of the recursion of Yao and Ye,
then one measured product of the returned majority index `i` with the reference. -/
theorem exact_one_of_V [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {m : ℕ}
    (hm : 3 ≤ m) (hV : V χ f m) (C : Finset ι) (hC : C.card = m) (r : ι) (g : X → ℝ)
    (hacc : ∀ x, g x ≠ 0 → (f x = true ↔ χ x r * sA χ C x = (m : ℝ) - 2)) (T : ℕ) :
    Solv χ f (T + (m - 1)) fun x y => g x * g y := by
  have hcard : (C.card : ℝ) - 2 = (m : ℝ) - 2 := by rw [hC]
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have H0 : ∀ K : X → X → ℝ, IsGram K → (∀ x y, (g x = 0 ∨ IsP χ C x) → K x y = 0) →
      Solv χ f (T + 1) K := by
    intro K hK hv
    refine Solv.mono (Nat.zero_le _) (solv_of_acc hK fun x y hx => hv x y ?_)
    by_cases h0 : g x = 0
    · exact Or.inl h0
    · right
      have h1 := (hacc x h0).1 hx
      unfold IsP
      rw [hcard, ← h1]
      linear_combination (-(sA χ C x) ^ 2) * hχ.sq x r
  have H1 : ∀ i ∈ C, ∀ K : X → X → ℝ, IsGram K →
      (∀ x y, (g x = 0 ∨ ¬ IsMaj χ C i x) → K x y = 0) → Solv χ f (T + 1) K := by
    intro i _ K hK hv
    let pe : X → ℝ := fun x => (χ x i + χ x r) / 2
    let pn : X → ℝ := fun x => (χ x i - χ x r) / 2
    have hsp : ∀ x y, K x y * pairK χ i r x y = pe x * pe y * K x y + pn x * pn y * K x y := by
      intro x y
      simp only [pe, pn, pairK]
      ring
    refine Solv.pair hK i r ((Solv.add ?_ ?_).of_eq hsp)
    · refine Solv.mono (Nat.zero_le _) (solv_of_rej (hK.congr pe) fun x y hx => ?_)
      show pe x * pe y * K x y = 0
      by_cases hpe : χ x i + χ x r = 0
      · simp only [pe, hpe, zero_div, zero_mul]
      · rw [hv x y ?_, mul_zero]
        by_cases h0 : g x = 0
        · exact Or.inl h0
        · right
          intro hM
          have hr := sign_eq_of_add_ne (hχ x i) (hχ x r) hpe
          have h1 : f x = true := (hacc x h0).2 (by
            unfold IsMaj at hM
            rw [hcard] at hM
            rw [hr]
            exact hM)
          rw [hx] at h1
          exact Bool.false_ne_true h1
    · refine Solv.mono (Nat.zero_le _) (solv_of_acc (hK.congr pn) fun x y hx => ?_)
      show pn x * pn y * K x y = 0
      by_cases hpn : χ x i - χ x r = 0
      · simp only [pn, hpn, zero_div, zero_mul]
      · rw [hv x y ?_, mul_zero]
        by_cases h0 : g x = 0
        · exact Or.inl h0
        · right
          intro hM
          have hr := sign_neg_of_sub_ne (hχ x i) (hχ x r) hpn
          have h1 := (hacc x h0).1 hx
          unfold IsMaj at hM
          rw [hcard] at hM
          rw [hr] at h1
          have h2 : (m : ℝ) - 2 = 0 := by
            linear_combination (-1 / 2 : ℝ) * hM + (-1 / 2 : ℝ) * h1
          linarith
  have h := hV C g (T + 1) hC H0 H1
  rwa [show T + 1 + (m - 2) = T + (m - 1) by omega] at h

/-- **The base `G(d)`.** On the `d + 2` signs of `{p, q} ∪ C` (`|C| = d`), relative to the sign of
a reference variable `r`, with the promise that `x_p, x_q` do not both differ from `x_r`, decide
whether exactly two of the `d + 2` signs differ from `x_r`, with `d - 1` queries. Queries of the
reference play the part of free constants. -/
def BaseG [Fintype ι] (χ : X → ι → ℝ) (f : X → Bool) (d : ℕ) : Prop :=
  ∀ (C : Finset ι) (p q r : ι) (g : X → ℝ), C.card = d → p ∉ C → q ∉ C → r ∉ C → p ≠ q →
    r ≠ p → r ≠ q →
    (∀ x, g x ≠ 0 → χ x p = χ x r ∨ χ x q = χ x r) →
    (∀ x, g x ≠ 0 → (f x = true ↔ χ x r * (χ x p + χ x q + sA χ C x) = (d : ℝ) - 2)) →
    Solv χ f (d - 1) fun x y => g x * g y

/-- `G(d)` in every model of signs. -/
def BaseGAll (d : ℕ) : Prop :=
  ∀ (X ι : Type) [Fintype ι] (χ : X → ι → ℝ) (f : X → Bool), IsSign χ → BaseG χ f d

/-- If `z = ±1` and `z S = 2 + t` with `t ≥ -D`, then `S² = D²` iff `t = D - 2`. -/
theorem acc_iff {z S t D : ℝ} (hz : z * z = 1) (hS : z * S = 2 + t) (ht : -D ≤ t) :
    S ^ 2 = D ^ 2 ↔ t = D - 2 := by
  have e : S ^ 2 = (2 + t) ^ 2 := by
    rw [← hS]
    linear_combination (-S ^ 2) * hz
  rw [e]
  constructor
  · intro h
    have h1 : (2 + t - D) * (2 + t + D) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h1 with h2 | h2
    · linarith
    · linarith
  · intro h
    rw [h]
    ring

theorem neg_le_sign_mul {a s D : ℝ} (ha : a = 1 ∨ a = -1) (hs : |s| ≤ D) : -D ≤ a * s := by
  have e : |a * s| = |s| := by
    rw [abs_mul]
    rcases ha with rfl | rfl <;> norm_num
  have := neg_abs_le (a * s)
  linarith

/-- The signs of the equal branch of the measured product `x_{b₀} x_{b₁}`. -/
theorem eq_signs {a b c e : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (he : e = 1 ∨ e = -1) (hab : a + b ≠ 0) (hB : a + b + c + e ≠ 0) :
    b = a ∧ (c = a ∨ e = a) ∧ 0 ≤ a * c + a * e := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases he with rfl | rfl <;>
    first
    | (exfalso; apply hab; linarith)
    | (exfalso; apply hB; linarith)
    | norm_num

/-- The signs of the unequal branch of the measured product `x_{b₀} x_{b₁}`. -/
theorem ne_signs {a b c e : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (he : e = 1 ∨ e = -1) (hab : a - b ≠ 0) (hB : a + b + c + e ≠ 0) :
    b = -a ∧ e = c := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases he with rfl | rfl <;>
    first
    | (exfalso; apply hab; linarith)
    | (exfalso; apply hB; linarith)
    | norm_num

/-- Acceptance in the equal branch. -/
theorem eq_branch_acc {a b c e s D : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (he : e = 1 ∨ e = -1) (hs : |s| ≤ D) (hab : a + b ≠ 0)
    (hB : a + b + c + e ≠ 0) :
    (c = a ∨ e = a) ∧ ((a + b + c + e + s) ^ 2 = D ^ 2 ↔ a * (c + e + s) = D - 2) := by
  obtain ⟨hba, hca, hce⟩ := eq_signs ha hb hc he hab hB
  have ha2 : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  refine ⟨hca, acc_iff ha2 ?_ ?_⟩
  · rw [hba]
    linear_combination 2 * ha2
  · have h1 := neg_le_sign_mul ha hs
    have e : a * (c + e + s) = (a * c + a * e) + a * s := by ring
    linarith

/-- Acceptance in the unequal branch. -/
theorem ne_branch_acc {a b c e s D : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (he : e = 1 ∨ e = -1) (hs : |s| ≤ D) (hab : a - b ≠ 0)
    (hB : a + b + c + e ≠ 0) :
    (a + b + c + e + s) ^ 2 = D ^ 2 ↔ c * s = D - 2 := by
  obtain ⟨hba, hec⟩ := ne_signs ha hb hc he hab hB
  have hc2 : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  refine acc_iff hc2 ?_ (neg_le_sign_mul hc hs)
  rw [hba, hec]
  linear_combination 2 * hc2

/-- **The top step from `G(d)`**: for every gap `d ≥ 4`, the main routine `U(d + 4, d + 1)`
follows from `U(d + 2, d)` (`U_minority_all`), the invariant `V d` and the base `G(d)`. -/
theorem U_top_of_G [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    {d : ℕ} (hd : 4 ≤ d) (hf : IsUnb χ f d) (hG : BaseG χ f d) : U χ f (d + 4) (d + 1) := by
  classical
  intro A h hA hh
  -- four distinct variables `b₀, b₁, b₂, b₃` of `A` and the rest `C`
  obtain ⟨b0, h0⟩ : A.Nonempty := by
    rw [← Finset.card_pos, hA]
    omega
  obtain ⟨b1, h1⟩ : (A.erase b0).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem h0, hA]
    omega
  obtain ⟨b2, h2⟩ : ((A.erase b0).erase b1).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem h1, Finset.card_erase_of_mem h0, hA]
    omega
  obtain ⟨b3, h3⟩ : (((A.erase b0).erase b1).erase b2).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
      Finset.card_erase_of_mem h0, hA]
    omega
  obtain ⟨n10, a1⟩ := Finset.mem_erase.1 h1
  obtain ⟨n21, h2'⟩ := Finset.mem_erase.1 h2
  obtain ⟨n20, a2⟩ := Finset.mem_erase.1 h2'
  obtain ⟨n32, h3'⟩ := Finset.mem_erase.1 h3
  obtain ⟨n31, h3''⟩ := Finset.mem_erase.1 h3'
  obtain ⟨n30, a3⟩ := Finset.mem_erase.1 h3''
  obtain ⟨C, hCdef⟩ : ∃ C : Finset ι, C = (((A.erase b0).erase b1).erase b2).erase b3 :=
    ⟨_, rfl⟩
  have hCc : C.card = d := by
    have e0 := Finset.card_erase_of_mem h0
    have e1 := Finset.card_erase_of_mem h1
    have e2 := Finset.card_erase_of_mem h2
    have e3 := Finset.card_erase_of_mem h3
    rw [hCdef]
    omega
  have hb0C : b0 ∉ C := by
    rw [hCdef]
    simp
  have hb2C : b2 ∉ C := by
    rw [hCdef]
    simp
  have hb3C : b3 ∉ C := by
    rw [hCdef]
    simp
  have hsA : ∀ x, sA χ A x = χ x b0 + χ x b1 + χ x b2 + χ x b3 + sA χ C x := by
    intro x
    unfold sA
    rw [hCdef, ← Finset.add_sum_erase A _ h0, ← Finset.add_sum_erase (A.erase b0) _ h1,
      ← Finset.add_sum_erase ((A.erase b0).erase b1) _ h2,
      ← Finset.add_sum_erase (((A.erase b0).erase b1).erase b2) _ h3]
    ring
  have hsC : ∀ x, |sA χ C x| ≤ (d : ℝ) := by
    intro x
    have := abs_sA_le hχ C x
    rwa [hCc] at this
  obtain ⟨B, hBdef⟩ : ∃ B : Finset ι, B = {b0, b1, b2, b3} := ⟨_, rfl⟩
  have nb1 : b1 ∉ ({b2, b3} : Finset ι) := by simp [n21.symm, n31.symm]
  have nb0 : b0 ∉ ({b1, b2, b3} : Finset ι) := by simp [n10.symm, n20.symm, n30.symm]
  have hB4 : B.card = 4 := by
    rw [hBdef, Finset.card_insert_of_notMem nb0, Finset.card_insert_of_notMem nb1,
      Finset.card_pair n32.symm]
  have hBA : ∀ i ∈ B, i ∈ A := by
    intro i hi
    rw [hBdef] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact h0
    · exact a1
    · exact a2
    · exact a3
  have hsB : ∀ x, sA χ B x = χ x b0 + χ x b1 + χ x b2 + χ x b3 := by
    intro x
    unfold sA
    rw [hBdef, Finset.sum_insert nb0, Finset.sum_insert nb1, Finset.sum_pair n32.symm]
    ring
  -- the pair parts: `U(d + 2, d)` on `A \ {i, j}`
  have hpairs : Solv χ f d fun x y =>
      h x * h y * (1 / 2 * ∑ i ∈ B, ∑ j ∈ B, (χ x i - χ x j) * (χ y i - χ y j)) := by
    have hU := U_minority_all hχ (by omega : 2 ≤ d) hf
    have hs1 : Solv χ f d fun x y => ∑ i ∈ B, ∑ j ∈ B,
        h x * (χ x i - χ x j) * (h y * (χ y i - χ y j)) := by
      refine solv_sum B d _ fun i hi => solv_sum B d _ fun j hj => ?_
      by_cases hij : i = j
      · subst hij
        exact (solv_zero d).of_eq fun x y => by ring
      · have hiA := hBA i hi
        have hjA := hBA j hj
        refine hU ((A.erase i).erase j) (fun x => h x * (χ x i - χ x j)) ?_ fun x hx => ?_
        · have := card_erase_erase hiA hjA hij
          omega
        · have hx1 := left_ne_zero_of_mul hx
          have hx2 := right_ne_zero_of_mul hx
          rw [hh x hx1, sA_erase hχ hiA hjA hx2]
    refine (hs1.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).of_eq fun x y => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  -- the part `s_B s_B'`: one measured product `x_{b₀} x_{b₁}`
  let g : X → ℝ := fun x => h x * sA χ B x
  have hsBpart : Solv χ f d fun x y => g x * g y := by
    let ue : X → ℝ := fun x => g x * ((χ x b0 + χ x b1) / 2)
    let un : X → ℝ := fun x => g x * ((χ x b0 - χ x b1) / 2)
    have hsplit : ∀ x y, g x * g y * pairK χ b0 b1 x y = ue x * ue y + un x * un y := by
      intro x y
      simp only [ue, un, pairK]
      ring
    have hfacts : ∀ (σ : ℝ) (x : X), g x * ((χ x b0 + σ * χ x b1) / 2) ≠ 0 →
        h x ≠ 0 ∧ χ x b0 + χ x b1 + χ x b2 + χ x b3 ≠ 0 ∧ χ x b0 + σ * χ x b1 ≠ 0 := by
      intro σ x hx
      have hx1 := left_ne_zero_of_mul hx
      have hx2 := right_ne_zero_of_mul hx
      refine ⟨left_ne_zero_of_mul hx1, ?_, fun h0 => hx2 (by rw [h0]; norm_num)⟩
      rw [← hsB x]
      exact right_ne_zero_of_mul hx1
    have heq : Solv χ f (d - 1) fun x y => ue x * ue y := by
      refine hG C b2 b3 b0 ue hCc hb2C hb3C hb0C n32.symm n20.symm n30.symm
        (fun x hx => ?_) (fun x hx => ?_)
      · obtain ⟨_, hB, hab⟩ := hfacts 1 x (by simpa only [one_mul] using hx)
        rw [one_mul] at hab
        exact (eq_branch_acc (hχ x b0) (hχ x b1) (hχ x b2) (hχ x b3) (hsC x) hab hB).1
      · obtain ⟨hh0, hB, hab⟩ := hfacts 1 x (by simpa only [one_mul] using hx)
        rw [one_mul] at hab
        rw [hf x, hh x hh0, hsA x]
        exact (eq_branch_acc (hχ x b0) (hχ x b1) (hχ x b2) (hχ x b3) (hsC x) hab hB).2
    have hne : Solv χ f (d - 1) fun x y => un x * un y := by
      have h1 := exact_one_of_V hχ (f := f) (by omega : 3 ≤ d) (V_of_four_le hχ hd) C hCc b2 un
        (fun x hx => ?_) 0
      · rwa [zero_add] at h1
      · have hx' : g x * ((χ x b0 + -1 * χ x b1) / 2) ≠ 0 := by
          have e : χ x b0 + -1 * χ x b1 = χ x b0 - χ x b1 := by ring
          rw [e]
          exact hx
        obtain ⟨hh0, hB, hab⟩ := hfacts (-1) x hx'
        have hab' : χ x b0 - χ x b1 ≠ 0 := by
          have e : χ x b0 + -1 * χ x b1 = χ x b0 - χ x b1 := by ring
          rwa [e] at hab
        rw [hf x, hh x hh0, hsA x]
        exact ne_branch_acc (hχ x b0) (hχ x b1) (hχ x b2) (hχ x b3) (hsC x) hab' hB
    have h1 := Solv.pair (isGram_rank_one g) b0 b1 ((heq.add hne).of_eq hsplit)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h1
  -- the uniform query over `B`
  have hBne : B.Nonempty := ⟨b0, by rw [hBdef]; simp⟩
  have key : ∀ x y, h x * h y * (1 / (B.card : ℝ) * ∑ j ∈ B, χ x j * χ y j) =
      1 / 16 * (g x * g y) +
        1 / 16 * (h x * h y * (1 / 2 * ∑ i ∈ B, ∑ j ∈ B, (χ x i - χ x j) * (χ y i - χ y j))) := by
    intro x y
    rw [pair_sum B (χ x) (χ y), hB4]
    simp only [g, sA]
    push_cast
    ring
  refine Solv.unif (isGram_rank_one h) B hBne ?_
  exact ((hsBpart.smul (by norm_num : (0 : ℝ) ≤ 1 / 16)).add
    (hpairs.smul (by norm_num : (0 : ℝ) ≤ 1 / 16))).of_eq key

/-- **The upper half of `Statement` at `n ≥ 8` from the base `G(n - 4)`** at this `n`. -/
theorem upper_of_G_at {n : ℕ} (hn : 8 ≤ n)
    (hG : BaseG bitSign (exactFn n 2 (n - 2)) (n - 4)) :
    ComputesExactly (exactFn n 2 (n - 2)) (n - 3) := by
  have hf := isUnb_exactFn (n := n) (by omega)
  have hU := U_top_of_G (isSign_bitSign n) (d := n - 4) (by omega) hf hG
  rw [show n - 4 + 4 = n by omega, show n - 4 + 1 = n - 3 by omega] at hU
  exact computesExactly_of_U hU

/-- **The upper half of `Statement` at every `n ≥ 9` from `G* := ∀ d ≥ 5, G(d)`.** -/
theorem upper_of_G (hG : ∀ d, 5 ≤ d → BaseGAll d) (n : ℕ) (hn : 9 ≤ n) :
    ComputesExactly (exactFn n 2 (n - 2)) (n - 3) :=
  upper_of_G_at (by omega) (hG (n - 4) (by omega) (Input n) (Fin n) bitSign _ (isSign_bitSign n))

/-- **`Statement` from `G*` and the upper half at `n = 8`.** -/
theorem statement_of_G (hG : ∀ d, 5 ≤ d → BaseGAll d)
    (h8 : ComputesExactly (exactFn 8 2 (8 - 2)) (8 - 3)) : Statement := by
  intro n hn
  refine ⟨?_, lower_half n hn⟩
  change ComputesExactly (exactFn n 2 (n - 2)) (n - 3)
  rcases Nat.lt_or_ge n 8 with h | h
  · exact upper_six_seven n hn (by omega)
  · rcases Nat.lt_or_ge n 9 with h' | h'
    · obtain rfl : n = 8 := by omega
      exact h8
    · exact upper_of_G hG n h'

end ExactGapFamilyTwo
