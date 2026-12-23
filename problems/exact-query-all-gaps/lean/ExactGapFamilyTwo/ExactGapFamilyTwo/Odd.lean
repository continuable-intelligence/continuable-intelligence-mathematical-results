import ExactGapFamilyTwo.Minority
import ExactGapFamilyTwo.Small

/-!
# One minority sign for odd sizes: `V 5` and `U(d + 2, d)` for every odd `d ≥ 3`

Lemma 2 of Yao and Ye (arXiv:2303.10935v5, Sec. 4) for odd sizes. The source takes the base
`n = 5` from Ambainis, Iraids and Nagaj; here the base `V 5` is proved directly, with three
queries on the five signs `a, b, p, q, r` of `A`:

* the measured product `x_a x_b`;
* if the two signs differ, the remaining three signs have one minority sign iff they are equal,
  decided by two pair queries as in `U_equality` (`unequal_branch`, the unequal branch of
  `V_succ` for every size `m ≥ 3`);
* if the two signs are equal, `x_a` is a majority sign of every input with one minority sign,
  and the question is whether the four signs `w = (-x_a, x_p, x_q, x_r)` are balanced
  (`∑ w = 0`, i.e. `x_a (x_p + x_q + x_r) = 1`). One query in the uniform superposition of
  `a, p, q, r` gives the kernel `¼ ∑ w_i w'_i = 1/16 (∑ w ∑ w' + ∑_{i<j} (w_i - w_j)(w'_i - w'_j))`.
  The part `∑ w` vanishes on balanced inputs; the part of the pair `i, j` is nonzero only if
  `w_i ≠ w_j`, and then the input is balanced iff the other two signs `w_k, w_l` differ, which one
  measured product `x_k x_l` decides.

`V_succ` then gives `V m` for every odd `m ≥ 5` (`V_odd`) and `U(d + 2, d)` for every odd `d ≥ 3`
(`U_minority_odd`), so `U(d + 2, d)` holds for every gap `d ≥ 2` (`U_minority_all`). One step of
the main routine then reduces the upper half of `Statement` at every `n ≥ 8` to one base of the
subroutine, `R(n, γ, n - 4)` with `γ ≤ 1` (`U_top_of_B2_all`, `upper_of_B2`).
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

variable {X ι : Type}

/-- **A uniform query** over a nonempty set `S` of variables multiplies a Gram kernel by
`(1 / |S|) ∑_{j ∈ S} x_j y_j`. -/
theorem Solv.unif [Fintype ι] {χ : X → ι → ℝ} {f : X → Bool} {T : ℕ}
    {K : X → X → ℝ} (hK : IsGram K) (S : Finset ι) (hS : S.Nonempty)
    (h : Solv χ f T fun x y => K x y * (1 / (S.card : ℝ) * ∑ j ∈ S, χ x j * χ y j)) :
    Solv χ f (T + 1) K := by
  classical
  have hc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hS).ne'
  refine ⟨fun i x y => match i with
      | none => 0
      | some j => if j ∈ S then 1 / (S.card : ℝ) * K x y else 0, fun i => ?_, fun x y => ?_,
    h.of_eq fun x y => ?_⟩
  · cases i with
    | none => exact isGram_zero
    | some j =>
      by_cases hj : j ∈ S
      · simpa only [hj, if_true] using hK.smul (show (0 : ℝ) ≤ 1 / (S.card : ℝ) by positivity)
      · simpa only [hj, if_false] using (isGram_zero : IsGram fun _ _ : X => (0 : ℝ))
  · rw [Fintype.sum_option, zero_add, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
    field_simp
  · rw [Fintype.sum_option]
    simp only [sgn, mul_zero, zero_add, mul_ite, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The sign patterns of the base `m = 5` (the signs `a, b` are those of the first measured
product, `p, q, r` the other three). -/
theorem five_signs {a b p q r : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) (hr : r = 1 ∨ r = -1) :
    ((a + b + p + q + r) ^ 2 = 9 → (a + b) * (p + q + r - a) = 0) ∧
    ((a + b) * (p - q) * (a + r) = 0 ∨ a * (a + b + p + q + r) = 3) ∧
    ((a + b + p + q + r) ^ 2 = 9 → (a + b) * (p - q) * (a - r) = 0) ∧
    ((a + b) * (p - r) * (a + q) = 0 ∨ a * (a + b + p + q + r) = 3) ∧
    ((a + b + p + q + r) ^ 2 = 9 → (a + b) * (p - r) * (a - q) = 0) ∧
    ((a + b) * (q - r) * (a + p) = 0 ∨ a * (a + b + p + q + r) = 3) ∧
    ((a + b + p + q + r) ^ 2 = 9 → (a + b) * (q - r) * (a - p) = 0) ∧
    ((a + b + p + q + r) ^ 2 = 9 → (a + b) * (p + a) * (q + r) = 0) ∧
    ((a + b) * (p + a) * (q - r) = 0 ∨ a * (a + b + p + q + r) = 3) ∧
    ((a + b + p + q + r) ^ 2 = 9 → (a + b) * (q + a) * (p + r) = 0) ∧
    ((a + b) * (q + a) * (p - r) = 0 ∨ a * (a + b + p + q + r) = 3) ∧
    ((a + b + p + q + r) ^ 2 = 9 → (a + b) * (r + a) * (p + q) = 0) ∧
    ((a + b) * (r + a) * (p - q) = 0 ∨ a * (a + b + p + q + r) = 3) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hp with rfl | rfl <;>
    rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> norm_num

/-- **The unequal branch of a measured product** `x_a x_b`, for every size `m ≥ 3`: the remaining
`m - 2` signs have one minority sign iff they are equal, decided by `m - 3` pair queries; then any
of them is a majority index. (The same argument as the unequal branch of `V_succ`.) -/
theorem unequal_branch [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    {m : ℕ} (hm : 3 ≤ m) (A : Finset ι) (g : X → ℝ) (T : ℕ) (hA : A.card = m)
    (H0 : ∀ K : X → X → ℝ, IsGram K → (∀ x y, (g x = 0 ∨ IsP χ A x) → K x y = 0) →
      Solv χ f T K)
    (H1 : ∀ i ∈ A, ∀ K : X → X → ℝ, IsGram K →
      (∀ x y, (g x = 0 ∨ ¬ IsMaj χ A i x) → K x y = 0) → Solv χ f T K)
    {a b : ι} (ha : a ∈ A) (hb : b ∈ A.erase a) :
    Solv χ f (T + (m - 3)) fun x y =>
      g x * ((χ x a - χ x b) / 2) * (g y * ((χ y a - χ y b) / 2)) := by
  classical
  have hba : b ≠ a := (Finset.mem_erase.1 hb).1
  have hbA : b ∈ A := (Finset.mem_erase.1 hb).2
  set A' := (A.erase a).erase b with hA'def
  have hA' : A'.card = m - 2 := by rw [hA'def, card_erase_erase ha hbA hba.symm, hA]
  have hsub : ∀ i ∈ A', i ∈ A := fun i hi =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
  have hs : ∀ x, sA χ A x = χ x a + χ x b + sA χ A' x := by
    intro x
    unfold sA
    rw [← Finset.add_sum_erase A _ ha, ← Finset.add_sum_erase (A.erase a) _ hb]
    ring
  have hm2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hcardA : (A.card : ℝ) - 2 = (m : ℝ) - 2 := by rw [hA]
  let un : X → ℝ := fun x => g x * ((χ x a - χ x b) / 2)
  obtain ⟨c, hc⟩ : A'.Nonempty := by
    rw [← Finset.card_pos, hA']
    omega
  set B := A'.erase c with hBdef
  have hB : B.card = m - 3 := by
    rw [hBdef, Finset.card_erase_of_mem hc, hA']
    omega
  let F : X → X → ℝ := fun x y => un x * un y * ∏ j ∈ B, pairK χ c j x y
  have hF : IsGram F := (isGram_rank_one un).mul (isGram_prod_pairK χ c B)
  let C : X → Prop := fun x => ∀ j ∈ A', χ x j = χ x c
  let ind : X → ℝ := fun x => if C x then 1 else 0
  let nind : X → ℝ := fun x => if C x then 0 else 1
  have hcross : ∀ x y, C x → ¬ C y → F x y = 0 := by
    intro x y hx hy
    simp only [C, not_forall] at hy
    obtain ⟨j, hj, hjc⟩ := hy
    have hjB : j ∈ B := Finset.mem_erase.2 ⟨fun e => hjc (by rw [e]), hj⟩
    have hsum : χ y j + χ y c = 0 := by
      have e : (χ y j - χ y c) * (χ y j + χ y c) = 0 := by
        linear_combination hχ.sq y j - hχ.sq y c
      exact (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 hjc)
    have hz : pairK χ c j x y = 0 := by
      unfold pairK
      rw [hx j hj]
      linear_combination (1 / 2 * χ x c) * hsum
    simp only [F]
    rw [Finset.prod_eq_zero hjB hz, mul_zero]
  have hdec : ∀ x y, F x y = ind x * ind y * F x y + nind x * nind y * F x y := by
    intro x y
    simp only [ind, nind]
    by_cases hx : C x <;> by_cases hy : C y
    · rw [if_pos hx, if_pos hy, if_pos hx, if_pos hy]
      ring
    · rw [if_pos hx, if_neg hy, if_pos hx, if_neg hy, hcross x y hx hy]
      ring
    · rw [if_neg hx, if_pos hy, if_neg hx, if_pos hy, hF.symm, hcross y x hy hx]
      ring
    · rw [if_neg hx, if_neg hy, if_neg hx, if_neg hy]
      ring
  have hpart1 : Solv χ f T fun x y => ind x * ind y * F x y :=
    H1 c (hsub c hc) _ (hF.congr ind) fun x y hx => by
      show ind x * ind y * F x y = 0
      by_cases hCx : C x
      · have hun : un x = 0 := by
          rcases hx with hg | hM
          · simp only [un, hg, zero_mul]
          · by_cases hab : χ x a - χ x b = 0
            · simp only [un, hab, zero_div, mul_zero]
            · exfalso
              apply hM
              have hb' := sign_neg_of_sub_ne (hχ x a) (hχ x b) hab
              have hs' : sA χ A' x = (A'.card : ℝ) * χ x c := by
                unfold sA
                rw [Finset.sum_congr rfl hCx, Finset.sum_const, nsmul_eq_mul]
              unfold IsMaj
              rw [hcardA, hs x, hb', hs', hA', hm2]
              linear_combination ((m : ℝ) - 2) * hχ.sq x c
        simp only [F, hun]
        ring
      · simp only [ind, if_neg hCx]
        ring
  have hpart2 : Solv χ f T fun x y => nind x * nind y * F x y :=
    H0 _ (hF.congr nind) fun x y hx => by
      show nind x * nind y * F x y = 0
      by_cases hCx : C x
      · simp only [nind, if_pos hCx]
        ring
      · have hun : un x = 0 := by
          rcases hx with hg | hP
          · simp only [un, hg, zero_mul]
          · by_cases hab : χ x a - χ x b = 0
            · simp only [un, hab, zero_div, mul_zero]
            · exfalso
              apply hCx
              have hb' := sign_neg_of_sub_ne (hχ x a) (hχ x b) hab
              have hP' : sA χ A' x ^ 2 = (A'.card : ℝ) ^ 2 := by
                unfold IsP at hP
                rw [hcardA, hs x, hb'] at hP
                rw [hA', hm2]
                linear_combination hP
              exact const_of_sq hχ hP' hc
        simp only [F, hun]
        ring
  have hFs : Solv χ f T F := (hpart1.add hpart2).of_eq hdec
  have h := Solv.pairs c B T (fun x y => un x * un y) (isGram_rank_one un) hFs
  rwa [hB] at h

/-- **The base `V 5`**: three queries. -/
theorem V_five [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} : V χ f 5 := by
  classical
  intro A g T hA H0 H1
  obtain ⟨a, ha⟩ : A.Nonempty := by
    rw [← Finset.card_pos, hA]
    norm_num
  obtain ⟨b, hb⟩ : (A.erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha, hA]
    norm_num
  have hba : b ≠ a := (Finset.mem_erase.1 hb).1
  have hbA : b ∈ A := (Finset.mem_erase.1 hb).2
  set A' := (A.erase a).erase b with hA'def
  have hA' : A'.card = 3 := by rw [hA'def, card_erase_erase ha hbA hba.symm, hA]
  obtain ⟨p, q, r, hpq, hpr, hqr, hE⟩ := Finset.card_eq_three.1 hA'
  have haA' : a ∉ A' := fun h => by
    rw [hA'def] at h
    exact (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1 rfl
  have hs : ∀ x, sA χ A x = χ x a + χ x b + χ x p + χ x q + χ x r := by
    intro x
    have h1 : sA χ A x = χ x a + χ x b + sA χ A' x := by
      unfold sA
      rw [← Finset.add_sum_erase A _ ha, ← Finset.add_sum_erase (A.erase a) _ hb]
      ring
    rw [h1, hE, sA, Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_pair hqr]
    ring
  have hP9 : ∀ x, IsP χ A x → (χ x a + χ x b + χ x p + χ x q + χ x r) ^ 2 = 9 := by
    intro x hx
    unfold IsP at hx
    rw [hs x, hA] at hx
    rw [hx]
    norm_num
  have hM3 : ∀ x, χ x a * (χ x a + χ x b + χ x p + χ x q + χ x r) = 3 → IsMaj χ A a x := by
    intro x hx
    unfold IsMaj
    rw [hs x, hA, hx]
    norm_num
  have five := fun x => five_signs (hχ x a) (hχ x b) (hχ x p) (hχ x q) (hχ x r)
  let ue : X → ℝ := fun x => g x * ((χ x a + χ x b) / 2)
  let un : X → ℝ := fun x => g x * ((χ x a - χ x b) / 2)
  have hsplit : ∀ x y, g x * g y * pairK χ a b x y = ue x * ue y + un x * un y := by
    intro x y
    simp only [ue, un, pairK]
    ring
  -- the continuations of a rank-one part
  have r0 : ∀ u : X → ℝ, (∀ x, (g x = 0 ∨ IsP χ A x) → u x = 0) →
      Solv χ f T fun x y => u x * u y := fun u hu =>
    H0 _ (isGram_rank_one u) fun x y hx => by rw [hu x hx, zero_mul]
  have r1 : ∀ u : X → ℝ, (∀ x, (g x = 0 ∨ ¬ IsMaj χ A a x) → u x = 0) →
      Solv χ f T fun x y => u x * u y := fun u hu =>
    H1 a ha _ (isGram_rank_one u) fun x y hx => by rw [hu x hx, zero_mul]
  -- one measured product after a part `u` of the state
  have part : ∀ (u : X → ℝ) (k l : ι),
      (Solv χ f T fun x y => u x * ((χ x k + χ x l) / 2) * (u y * ((χ y k + χ y l) / 2))) →
      (Solv χ f T fun x y => u x * ((χ x k - χ x l) / 2) * (u y * ((χ y k - χ y l) / 2))) →
      Solv χ f (T + 1) fun x y => u x * u y := by
    intro u k l h1 h2
    refine Solv.pair (isGram_rank_one u) k l ((h1.add h2).of_eq fun x y => ?_)
    rw [pairK_split]
    ring
  -- the vanishing of the parts, from the sign patterns
  have z0 : ∀ (D F : X → ℝ),
      (∀ x, (χ x a + χ x b + χ x p + χ x q + χ x r) ^ 2 = 9 →
        (χ x a + χ x b) * D x * F x = 0) →
      ∀ x, (g x = 0 ∨ IsP χ A x) → ue x * D x / 4 * (F x / 2) = 0 := by
    intro D F hDF x hx
    rcases hx with hg | hP
    · simp only [ue, hg, zero_mul, zero_div]
    · have h1 := hDF x (hP9 x hP)
      simp only [ue]
      linear_combination (g x / 16) * h1
  have z1 : ∀ (D F : X → ℝ),
      (∀ x, (χ x a + χ x b) * D x * F x = 0 ∨
        χ x a * (χ x a + χ x b + χ x p + χ x q + χ x r) = 3) →
      ∀ x, (g x = 0 ∨ ¬ IsMaj χ A a x) → ue x * D x / 4 * (F x / 2) = 0 := by
    intro D F hDF x hx
    rcases hx with hg | hM
    · simp only [ue, hg, zero_mul, zero_div]
    · rcases hDF x with h1 | h1
      · simp only [ue]
        linear_combination (g x / 16) * h1
      · exact absurd (hM3 x h1) hM
  -- the parts of the six pairs of `w = (-x_a, x_p, x_q, x_r)`
  have P1 : Solv χ f (T + 1) fun x y =>
      ue x * (χ x p - χ x q) / 4 * (ue y * (χ y p - χ y q) / 4) :=
    part _ a r (r1 _ (z1 (fun x => χ x p - χ x q) (fun x => χ x a + χ x r) fun x => (five x).2.1))
      (r0 _ (z0 (fun x => χ x p - χ x q) (fun x => χ x a - χ x r) fun x => (five x).2.2.1))
  have P2 : Solv χ f (T + 1) fun x y =>
      ue x * (χ x p - χ x r) / 4 * (ue y * (χ y p - χ y r) / 4) :=
    part _ a q (r1 _ (z1 (fun x => χ x p - χ x r) (fun x => χ x a + χ x q)
      fun x => (five x).2.2.2.1))
      (r0 _ (z0 (fun x => χ x p - χ x r) (fun x => χ x a - χ x q) fun x => (five x).2.2.2.2.1))
  have P3 : Solv χ f (T + 1) fun x y =>
      ue x * (χ x q - χ x r) / 4 * (ue y * (χ y q - χ y r) / 4) :=
    part _ a p (r1 _ (z1 (fun x => χ x q - χ x r) (fun x => χ x a + χ x p)
      fun x => (five x).2.2.2.2.2.1))
      (r0 _ (z0 (fun x => χ x q - χ x r) (fun x => χ x a - χ x p) fun x => (five x).2.2.2.2.2.2.1))
  have P4 : Solv χ f (T + 1) fun x y =>
      ue x * (χ x p + χ x a) / 4 * (ue y * (χ y p + χ y a) / 4) :=
    part _ q r (r0 _ (z0 (fun x => χ x p + χ x a) (fun x => χ x q + χ x r)
      fun x => (five x).2.2.2.2.2.2.2.1))
      (r1 _ (z1 (fun x => χ x p + χ x a) (fun x => χ x q - χ x r)
        fun x => (five x).2.2.2.2.2.2.2.2.1))
  have P5 : Solv χ f (T + 1) fun x y =>
      ue x * (χ x q + χ x a) / 4 * (ue y * (χ y q + χ y a) / 4) :=
    part _ p r (r0 _ (z0 (fun x => χ x q + χ x a) (fun x => χ x p + χ x r)
      fun x => (five x).2.2.2.2.2.2.2.2.2.1))
      (r1 _ (z1 (fun x => χ x q + χ x a) (fun x => χ x p - χ x r)
        fun x => (five x).2.2.2.2.2.2.2.2.2.2.1))
  have P6 : Solv χ f (T + 1) fun x y =>
      ue x * (χ x r + χ x a) / 4 * (ue y * (χ y r + χ y a) / 4) :=
    part _ p q (r0 _ (z0 (fun x => χ x r + χ x a) (fun x => χ x p + χ x q)
      fun x => (five x).2.2.2.2.2.2.2.2.2.2.2.1))
      (r1 _ (z1 (fun x => χ x r + χ x a) (fun x => χ x p - χ x q)
        fun x => (five x).2.2.2.2.2.2.2.2.2.2.2.2))
  -- the part `∑ w`, which vanishes on every input with one minority sign
  have P0 : Solv χ f (T + 1) fun x y =>
      ue x * (χ x p + χ x q + χ x r - χ x a) / 4 *
        (ue y * (χ y p + χ y q + χ y r - χ y a) / 4) := by
    refine (r0 _ fun x hx => ?_).succ
    rcases hx with hg | hP
    · simp only [ue, hg, zero_mul, zero_div]
    · have h1 := (five x).1 (hP9 x hP)
      simp only [ue]
      linear_combination (g x / 8) * h1
  -- the equal branch: one uniform query over `a, p, q, r`
  have hS : insert a A' = {a, p, q, r} := by rw [hE]
  have hcard : (insert a A').card = 4 := by rw [Finset.card_insert_of_notMem haA', hA']
  have heq : Solv χ f (T + 2) fun x y => ue x * ue y := by
    refine Solv.unif (isGram_rank_one ue) (insert a A') (Finset.insert_nonempty a A') ?_
    refine ((((((P0.add P1).add P2).add P3).add P4).add P5).add P6).of_eq fun x y => ?_
    rw [hcard, hS, Finset.sum_insert (by rw [← hE]; exact haA'),
      Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_pair hqr]
    ring
  have hne := unequal_branch hχ (m := 5) (by norm_num) A g T hA H0 H1 ha hb
  rw [show T + (5 - 2) = T + 2 + 1 by omega]
  exact Solv.pair (isGram_rank_one g) a b ((heq.add hne).of_eq hsplit)

/-- **`V m` for every odd `m ≥ 5`.** -/
theorem V_odd [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} :
    ∀ k : ℕ, V χ f (2 * k + 5) := by
  intro k
  induction k with
  | zero => exact V_five hχ
  | succ k ih =>
    refine V_succ hχ (by omega) ?_
    rw [show 2 * (k + 1) + 5 - 2 = 2 * k + 5 by omega]
    exact ih

/-- **Lemma 2 of Yao and Ye for odd gaps: `U(d + 2, d)` for every odd `d ≥ 3`.** -/
theorem U_minority_odd [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {d : ℕ}
    (hd : 3 ≤ d) (hodd : Odd d) (hf : IsUnb χ f d) : U χ f (d + 2) d := by
  obtain ⟨k, rfl⟩ := hodd
  have hV := V_odd hχ (f := f) (k - 1)
  rw [show 2 * (k - 1) + 5 = 2 * k + 1 + 2 by omega] at hV
  have h1 := U_of_V hχ (m := 2 * k + 1 + 2) (by omega)
    (by rw [show 2 * k + 1 + 2 - 2 = 2 * k + 1 by omega]; exact hf) hV
  rwa [show 2 * k + 1 + 2 - 2 = 2 * k + 1 by omega] at h1

/-- **`U(d + 2, d)` for every gap `d ≥ 2`.** -/
theorem U_minority_all [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {d : ℕ}
    (hd : 2 ≤ d) (hf : IsUnb χ f d) : U χ f (d + 2) d := by
  rcases Nat.even_or_odd d with he | ho
  · exact U_minority hχ hd he hf
  · exact U_minority_odd hχ (by obtain ⟨k, rfl⟩ := ho; omega) ho hf

/-- For every gap `d ≥ 2` the top step of the main routine needs only the base `R(d + 4, γ, d)`. -/
theorem U_top_of_B2_all [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ)
    {f : X → Bool} {d : ℕ} (hd : 2 ≤ d) (hf : IsUnb χ f d) {γ : ℝ} (hγ : γ ≤ 1)
    (hR : R χ f (d + 4) γ d) : U χ f (d + 4) (d + 1) := by
  have hU := U_minority_all hχ hd hf
  rw [show d + 2 = d + 4 - 2 by omega] at hU
  exact U_succ hχ (m := d + 4) (by omega) hγ hR hU

/-- **The upper half of `Statement` at `n ≥ 8` from the base `R(n, γ, n - 4)`, `γ ≤ 1`.** -/
theorem upper_of_B2 {n : ℕ} (hn : 8 ≤ n) {γ : ℝ} (hγ : γ ≤ 1)
    (hR : R bitSign (exactFn n 2 (n - 2)) n γ (n - 4)) :
    ComputesExactly (exactFn n 2 (n - 2)) (n - 3) := by
  have hf := isUnb_exactFn (n := n) (by omega)
  have hR' : R bitSign (exactFn n 2 (n - 2)) (n - 4 + 4) γ (n - 4) := by
    rwa [show n - 4 + 4 = n by omega]
  have hU := U_top_of_B2_all (isSign_bitSign n) (d := n - 4) (by omega) hf hγ hR'
  rw [show n - 4 + 4 = n by omega, show n - 4 + 1 = n - 3 by omega] at hU
  exact computesExactly_of_U hU

end ExactGapFamilyTwo
