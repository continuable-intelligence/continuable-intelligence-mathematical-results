import ExactGapFamilyTwo.Equality

/-!
# One minority sign: `U(m, m - 2)` for every even `m ≥ 4`

Lemma 2 of Yao and Ye (arXiv:2303.10935v5, Sec. 4): `EXACT^m_{1,m-1}` is computed exactly with
`m - 2` queries. In the `±1` form, with the sum `s` over a set `A` of `m` signs, the question is
whether `s² = (m - 2)²` (one sign differs from the others, `IsP`). The recursion of the source also
finds a majority index `i` (`IsMaj`: `x_i s = m - 2`), and that is the invariant `V m` proved here,
in continuation form: whatever is done after the `m - 2` queries with a part of the state that
vanishes on the inputs with one minority sign, or with a part that vanishes unless `x_i` is a
majority sign, the whole state `g g'` is solved with `m - 2` more queries.

* `V_four`: the queries `x_a x_b` and `x_c x_e` (as pair queries, each a measured product of two
  signs, `pairK_split`) decide the four signs (Yao–Ye, case `n = 4`).
* `V_succ`: one measured product `x_a x_b`. If the signs differ, the remaining `m - 2` signs have
  one minority sign iff they are equal, decided by `m - 3` pair queries as in `U_equality`, and then
  any of them is a majority index. If they are equal, `V (m - 2)` on the remaining signs, and the
  index `i` it returns is checked by one more measured product `x_a x_i`.
* `U_of_V`: when the sum of all signs equals the sum over `A`, `V m` gives `U(m, m - 2)`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

variable {X ι : Type}

theorem IsGram.symm {K : X → X → ℝ} (hK : IsGram K) (x y : X) : K x y = K y x := by
  obtain ⟨W, _, v, hv⟩ := hK
  rw [hv, hv]
  exact Finset.sum_congr rfl fun w _ => mul_comm _ _

/-- A measured product of two signs: the pair query splits into the parts `x_a = x_b` and
`x_a ≠ x_b`. -/
theorem pairK_split (χ : X → ι → ℝ) (a b : ι) (x y : X) :
    pairK χ a b x y = (χ x a + χ x b) / 2 * ((χ y a + χ y b) / 2) +
      (χ x a - χ x b) / 2 * ((χ y a - χ y b) / 2) := by
  unfold pairK
  ring

theorem sign_eq_of_add_ne {p q : ℝ} (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1)
    (h : p + q ≠ 0) : q = p := by
  have e : (q - p) * (q + p) = 0 := by
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> norm_num
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right (by rwa [add_comm]))

theorem sign_neg_of_sub_ne {p q : ℝ} (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1)
    (h : p - q ≠ 0) : q = -p := by
  have e : (q + p) * (q - p) = 0 := by
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> norm_num
  have h1 : q - p ≠ 0 := fun h0 => h (by linarith)
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 e).resolve_right h1)

/-- The input has one minority sign on `A`. -/
def IsP (χ : X → ι → ℝ) (A : Finset ι) (x : X) : Prop :=
  sA χ A x ^ 2 = ((A.card : ℝ) - 2) ^ 2

/-- `x_i` is a majority sign of an input with one minority sign on `A`. -/
def IsMaj (χ : X → ι → ℝ) (A : Finset ι) (i : ι) (x : X) : Prop :=
  χ x i * sA χ A x = (A.card : ℝ) - 2

theorem IsMaj.isP {χ : X → ι → ℝ} (hχ : IsSign χ) {A : Finset ι} {i : ι} {x : X}
    (h : IsMaj χ A i x) : IsP χ A x := by
  unfold IsMaj at h
  unfold IsP
  rw [← h]
  linear_combination (-(sA χ A x) ^ 2) * hχ.sq x i

/-- **The invariant of the recursion of Yao and Ye**, in continuation form. -/
def V [Fintype ι] (χ : X → ι → ℝ) (f : X → Bool) (m : ℕ) : Prop :=
  ∀ (A : Finset ι) (g : X → ℝ) (T : ℕ), A.card = m →
    (∀ K : X → X → ℝ, IsGram K → (∀ x y, (g x = 0 ∨ IsP χ A x) → K x y = 0) → Solv χ f T K) →
    (∀ i ∈ A, ∀ K : X → X → ℝ, IsGram K →
      (∀ x y, (g x = 0 ∨ ¬ IsMaj χ A i x) → K x y = 0) → Solv χ f T K) →
    Solv χ f (T + (m - 2)) fun x y => g x * g y

/-- The four sign patterns of the base `m = 4`. -/
theorem four_signs {p q r t : ℝ} (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1)
    (hr : r = 1 ∨ r = -1) (ht : t = 1 ∨ t = -1) :
    ((p + q + r + t) ^ 2 = 4 → (p + q) * (r + t) = 0) ∧
      ((p + q + r + t) ^ 2 = 4 → (p - q) * (r - t) = 0) ∧
      ((p + q) * (r - t) = 0 ∨ p * (p + q + r + t) = 2) ∧
      ((p - q) * (r + t) = 0 ∨ r * (p + q + r + t) = 2) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
    rcases ht with rfl | rfl <;> norm_num

/-- **The base `V 4`**: two measured products. -/
theorem V_four [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} : V χ f 4 := by
  classical
  intro A g T hA H0 H1
  obtain ⟨a, ha⟩ : A.Nonempty := by
    rw [← Finset.card_pos, hA]
    norm_num
  have h3 : (A.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hA]
  obtain ⟨b, c, e, hbc, hbe, hce, hE⟩ := Finset.card_eq_three.1 h3
  have hc : c ∈ A := Finset.mem_of_mem_erase (by rw [hE]; simp)
  have hs : ∀ x, sA χ A x = χ x a + χ x b + χ x c + χ x e := by
    intro x
    unfold sA
    rw [← Finset.add_sum_erase A _ ha, hE, Finset.sum_insert (by simp [hbc, hbe]),
      Finset.sum_pair hce]
    ring
  have hcard : (A.card : ℝ) - 2 = 2 := by
    rw [hA]
    norm_num
  have hfour := fun x => four_signs (hχ x a) (hχ x b) (hχ x c) (hχ x e)
  have hP : ∀ x, IsP χ A x → (χ x a + χ x b + χ x c + χ x e) ^ 2 = 4 := by
    intro x hx
    unfold IsP at hx
    rw [← hs x, hx, hcard]
    norm_num
  let u : ℝ → ℝ → X → ℝ := fun σ τ x =>
    g x * ((χ x a + σ * χ x b) / 2) * ((χ x c + τ * χ x e) / 2)
  have hsplit : ∀ x y, g x * g y * pairK χ a b x y * pairK χ c e x y =
      u 1 1 x * u 1 1 y + u 1 (-1) x * u 1 (-1) y + u (-1) 1 x * u (-1) 1 y +
        u (-1) (-1) x * u (-1) (-1) y := by
    intro x y
    simp only [u, pairK]
    ring
  have s11 : Solv χ f T fun x y => u 1 1 x * u 1 1 y :=
    H0 _ (isGram_rank_one _) fun x y hx => by
      have hz : u 1 1 x = 0 := by
        rcases hx with hg | hx
        · simp only [u, hg, zero_mul]
        · have h1 := (hfour x).1 (hP x hx)
          simp only [u]
          linear_combination (g x / 4) * h1
      rw [hz, zero_mul]
  have smm : Solv χ f T fun x y => u (-1) (-1) x * u (-1) (-1) y :=
    H0 _ (isGram_rank_one _) fun x y hx => by
      have hz : u (-1) (-1) x = 0 := by
        rcases hx with hg | hx
        · simp only [u, hg, zero_mul]
        · have h1 := (hfour x).2.1 (hP x hx)
          simp only [u]
          linear_combination (g x / 4) * h1
      rw [hz, zero_mul]
  have s1m : Solv χ f T fun x y => u 1 (-1) x * u 1 (-1) y :=
    H1 a ha _ (isGram_rank_one _) fun x y hx => by
      have hz : u 1 (-1) x = 0 := by
        rcases hx with hg | hx
        · simp only [u, hg, zero_mul]
        · rcases (hfour x).2.2.1 with h1 | h1
          · simp only [u]
            linear_combination (g x / 4) * h1
          · exfalso
            apply hx
            unfold IsMaj
            rw [hs x, hcard]
            exact h1
      rw [hz, zero_mul]
  have sm1 : Solv χ f T fun x y => u (-1) 1 x * u (-1) 1 y :=
    H1 c hc _ (isGram_rank_one _) fun x y hx => by
      have hz : u (-1) 1 x = 0 := by
        rcases hx with hg | hx
        · simp only [u, hg, zero_mul]
        · rcases (hfour x).2.2.2 with h1 | h1
          · simp only [u]
            linear_combination (g x / 4) * h1
          · exfalso
            apply hx
            unfold IsMaj
            rw [hs x, hcard]
            exact h1
      rw [hz, zero_mul]
  rw [show T + (4 - 2) = T + 1 + 1 by omega]
  refine Solv.pair (isGram_rank_one g) a b ?_
  refine Solv.pair ((isGram_rank_one g).mul (isGram_pairK χ a b)) c e ?_
  exact (((s11.add s1m).add sm1).add smm).of_eq hsplit

/-- The equal branch of a measured product: `(2α + s)² = (m - 2)²` with `|s| ≤ m - 2` forces
`s² = (m - 4)²`. -/
theorem eq_branch_sq {α s M : ℝ} (hα : α = 1 ∨ α = -1) (hs : |s| ≤ M - 2)
    (h : (α + α + s) ^ 2 = (M - 2) ^ 2) : s ^ 2 = (M - 4) ^ 2 := by
  have h1 : (α + α + s - (M - 2)) * (α + α + s + (M - 2)) = 0 := by linear_combination h
  obtain ⟨hl, hu⟩ := abs_le.1 hs
  rcases hα with rfl | rfl <;> rcases mul_eq_zero.1 h1 with h2 | h2
  · rw [show s = M - 4 by linarith]
  · exfalso
    linarith
  · exfalso
    linarith
  · rw [show s = -(M - 4) by linarith]
    ring

/-- **The step `V (m - 2) → V m`** for `m ≥ 6`. -/
theorem V_succ [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {m : ℕ}
    (hm : 6 ≤ m) (hV : V χ f (m - 2)) : V χ f m := by
  classical
  intro A g T hA H0 H1
  obtain ⟨a, ha⟩ : A.Nonempty := by
    rw [← Finset.card_pos, hA]
    omega
  obtain ⟨b, hb⟩ : (A.erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha, hA]
    omega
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
  have hcardA' : (A'.card : ℝ) - 2 = (m : ℝ) - 4 := by
    rw [hA', hm2]
    ring
  have hm6 : (6 : ℝ) ≤ m := by exact_mod_cast hm
  let ue : X → ℝ := fun x => g x * ((χ x a + χ x b) / 2)
  let un : X → ℝ := fun x => g x * ((χ x a - χ x b) / 2)
  have hsplit : ∀ x y, g x * g y * pairK χ a b x y = ue x * ue y + un x * un y := by
    intro x y
    simp only [ue, un, pairK]
    ring
  -- the equal branch: the recursive call on `A'`, then one measured product `x_a x_i`
  have H0' : ∀ K : X → X → ℝ, IsGram K → (∀ x y, (ue x = 0 ∨ IsP χ A' x) → K x y = 0) →
      Solv χ f (T + 1) K := by
    intro K hK hv
    refine (H0 K hK fun x y hx => hv x y ?_).succ
    rcases hx with hg | hP
    · left
      simp only [ue, hg, zero_mul]
    · by_cases hab : χ x a + χ x b = 0
      · left
        simp only [ue, hab, zero_div, mul_zero]
      · right
        have hb' := sign_eq_of_add_ne (hχ x a) (hχ x b) hab
        unfold IsP at hP ⊢
        rw [hcardA']
        rw [hs x, hb', hcardA] at hP
        have hle := abs_sA_le hχ A' x
        rw [hA', hm2] at hle
        exact eq_branch_sq (hχ x a) hle hP
  have H1' : ∀ i ∈ A', ∀ K : X → X → ℝ, IsGram K →
      (∀ x y, (ue x = 0 ∨ ¬ IsMaj χ A' i x) → K x y = 0) → Solv χ f (T + 1) K := by
    intro i hi K hK hv
    let pe : X → ℝ := fun x => (χ x a + χ x i) / 2
    let pn : X → ℝ := fun x => (χ x a - χ x i) / 2
    have hsp : ∀ x y, K x y * pairK χ a i x y = pe x * pe y * K x y + pn x * pn y * K x y := by
      intro x y
      simp only [pe, pn, pairK]
      ring
    refine Solv.pair hK a i ((Solv.add ?_ ?_).of_eq hsp)
    · refine H1 i (hsub i hi) _ (hK.congr pe) fun x y hx => ?_
      show pe x * pe y * K x y = 0
      by_cases hpe : χ x a + χ x i = 0
      · simp only [pe, hpe, zero_div, zero_mul]
      · rw [hv x y ?_, mul_zero]
        rcases hx with hg | hM
        · left
          simp only [ue, hg, zero_mul]
        · by_cases hab : χ x a + χ x b = 0
          · left
            simp only [ue, hab, zero_div, mul_zero]
          · right
            intro hM'
            apply hM
            have hb' := sign_eq_of_add_ne (hχ x a) (hχ x b) hab
            have hi' := sign_eq_of_add_ne (hχ x a) (hχ x i) hpe
            unfold IsMaj at hM' ⊢
            rw [hcardA]
            rw [hcardA'] at hM'
            rw [hs x, hb', ← hi']
            linear_combination hM' + 2 * hχ.sq x i
    · refine H0 _ (hK.congr pn) fun x y hx => ?_
      show pn x * pn y * K x y = 0
      by_cases hpn : χ x a - χ x i = 0
      · simp only [pn, hpn, zero_div, zero_mul]
      · rw [hv x y ?_, mul_zero]
        rcases hx with hg | hP
        · left
          simp only [ue, hg, zero_mul]
        · by_cases hab : χ x a + χ x b = 0
          · left
            simp only [ue, hab, zero_div, mul_zero]
          · right
            intro hM'
            have hb' := sign_eq_of_add_ne (hχ x a) (hχ x b) hab
            have hi' := sign_neg_of_sub_ne (hχ x a) (hχ x i) hpn
            unfold IsMaj at hM'
            unfold IsP at hP
            rw [hcardA'] at hM'
            rw [hcardA, hs x, hb'] at hP
            rw [hi'] at hM'
            have hsq := hχ.sq x a
            have hs' : sA χ A' x = -(χ x a) * ((m : ℝ) - 4) := by
              linear_combination (-χ x a) * hM' + (-sA χ A' x) * hsq
            rw [hs'] at hP
            have h6 : ((m : ℝ) - 6) ^ 2 = ((m : ℝ) - 2) ^ 2 := by
              linear_combination hP - ((m : ℝ) - 6) ^ 2 * hsq
            nlinarith
  have heq : Solv χ f (T + (m - 3)) fun x y => ue x * ue y := by
    have h := hV A' ue (T + 1) hA' H0' H1'
    rwa [show T + 1 + (m - 2 - 2) = T + (m - 3) by omega] at h
  -- the unequal branch: the remaining signs must be equal
  have hne : Solv χ f (T + (m - 3)) fun x y => un x * un y := by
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
  rw [show T + (m - 2) = T + (m - 3) + 1 by omega]
  exact Solv.pair (isGram_rank_one g) a b ((heq.add hne).of_eq hsplit)

/-- **`V m` for every even `m ≥ 4`.** -/
theorem V_even [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} :
    ∀ k : ℕ, V χ f (2 * k + 4) := by
  intro k
  induction k with
  | zero => exact V_four hχ
  | succ k ih =>
    refine V_succ hχ (by omega) ?_
    rw [show 2 * (k + 1) + 4 - 2 = 2 * k + 4 by omega]
    exact ih

/-- **From the invariant to the main routine.** -/
theorem U_of_V [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {m : ℕ}
    (hm : 2 ≤ m) (hf : IsUnb χ f (m - 2)) (hV : V χ f m) : U χ f m (m - 2) := by
  intro A h hA hh
  have hm2 : ((m - 2 : ℕ) : ℝ) = (A.card : ℝ) - 2 := by
    rw [hA, Nat.cast_sub hm]
    norm_num
  have hacc : ∀ x, h x ≠ 0 → (f x = true ↔ IsP χ A x) := by
    intro x hx
    rw [hf x, hh x hx, IsP, hm2]
  have H0 : ∀ K : X → X → ℝ, IsGram K → (∀ x y, (h x = 0 ∨ IsP χ A x) → K x y = 0) →
      Solv χ f 0 K := by
    intro K hK hv
    refine ⟨hK, fun x y hxy => ?_⟩
    have key : ∀ x y, f x = true → K x y = 0 := by
      intro x y hx
      refine hv x y ?_
      by_cases h0 : h x = 0
      · exact Or.inl h0
      · exact Or.inr ((hacc x h0).1 hx)
    cases hfx : f x with
    | true => exact key x y hfx
    | false =>
      have hfy : f y = true := by
        cases hfy : f y with
        | true => rfl
        | false => exact absurd (hfx.trans hfy.symm) hxy
      rw [hK.symm]
      exact key y x hfy
  have H1 : ∀ i ∈ A, ∀ K : X → X → ℝ, IsGram K →
      (∀ x y, (h x = 0 ∨ ¬ IsMaj χ A i x) → K x y = 0) → Solv χ f 0 K := by
    intro i _ K hK hv
    refine ⟨hK, fun x y hxy => ?_⟩
    have key : ∀ x y, f x = false → K x y = 0 := by
      intro x y hx
      refine hv x y ?_
      by_cases h0 : h x = 0
      · exact Or.inl h0
      · right
        intro hM
        have h1 := (hacc x h0).2 (hM.isP hχ)
        rw [hx] at h1
        exact Bool.false_ne_true h1
    cases hfx : f x with
    | false => exact key x y hfx
    | true =>
      have hfy : f y = false := by
        cases hfy : f y with
        | true => exact absurd (hfx.trans hfy.symm) hxy
        | false => rfl
      rw [hK.symm]
      exact key y x hfy
  have h1 := hV A h 0 hA H0 H1
  rwa [zero_add] at h1

/-- **Lemma 2 of Yao and Ye in the kernel calculus: `U(d + 2, d)` for every even `d ≥ 2`.** -/
theorem U_minority [Fintype ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool} {d : ℕ}
    (hd : 2 ≤ d) (hev : Even d) (hf : IsUnb χ f d) : U χ f (d + 2) d := by
  obtain ⟨k, rfl⟩ := hev
  have hV := V_even hχ (f := f) (k - 1)
  rw [show 2 * (k - 1) + 4 = k + k + 2 by omega] at hV
  have h1 := U_of_V hχ (m := k + k + 2) (by omega)
    (by rw [show k + k + 2 - 2 = k + k by omega]; exact hf) hV
  rwa [show k + k + 2 - 2 = k + k by omega] at h1

end ExactGapFamilyTwo
