import ExactGapFamilyTwo.RowChain

/-!
# The layer law: a chain of layers from a polynomial row

`layP_deg`: if `Σ fᵢ² + (n² - X²) Σ hⱼ² = λ` with `deg fᵢ ≤ d + 1` and `deg hⱼ ≤ d`,
the layer whose vectors are the top coefficients `α = f_{d+1}`, `β = h_d`
(`|α|² = |β|² = ν ≠ 0`) lowers the degrees to `d` and `d - 1`.

`vls` (law VLS): from any start `Ps` agreeing with the two-level state `Φ₀`, `Φ₁`, with
`Φ₀(n) = f(n)`, there are `t` valid queries whose last level-0 kernel `K` satisfies
`K(n, s) = K(s, n) = f(s) · Φ₀(s) + (n² - s²) h(s) · Φ₁(s)` at every admissible `s`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

namespace RowChain

open Polynomial Finset

variable {Θ : Type}

theorem agree_refl (n : ℕ) (Ps : List (TFun Θ)) : AgreeOn n Ps Ps :=
  fun _ _ _ _ _ _ _ => rfl

theorem agree_trans {n : ℕ} {Ps Qs Rs : List (TFun Θ)} (h1 : AgreeOn n Ps Qs)
    (h2 : AgreeOn n Qs Rs) : AgreeOn n Ps Rs :=
  fun j θ θ' s s' hs hs' => (h1 j θ θ' s s' hs hs').trans (h2 j θ θ' s s' hs hs')

theorem dot_self_nonneg {r : ℕ} (a : Fin r → ℝ) : 0 ≤ dot a a :=
  sum_nonneg fun i _ => mul_self_nonneg (a i)

theorem eq_zero_of_dot_self {r : ℕ} {a : Fin r → ℝ} (h : dot a a = 0) (i : Fin r) : a i = 0 :=
  mul_self_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (a j)).1 h i
    (mem_univ i))

theorem bP_X {r : ℕ} (β : Fin r → ℝ) (h : Fin r → ℝ[X]) :
    bP β (fun j => X * h j) = X * bP β h := by
  simp only [bP, Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- **The layer lowers the degrees.** -/
theorem layP_deg {r₀ r₁ : ℕ} {n : ℝ} (hn : n ≠ 0) {f : Fin r₀ → ℝ[X]} {h : Fin r₁ → ℝ[X]}
    {lam : ℝ} {d : ℕ} (hid : formP n f h = C lam) (hf : ∀ i, (f i).natDegree ≤ d + 1)
    (hh : ∀ j k, d + 1 ≤ k → (h j).coeff k = 0)
    (hν : dot (fun i => (f i).coeff (d + 1)) (fun i => (f i).coeff (d + 1)) ≠ 0) :
    (∀ i, (layP0 n (fun i => (f i).coeff (d + 1)) (fun j => (h j).coeff d)
        (dot (fun i => (f i).coeff (d + 1)) (fun i => (f i).coeff (d + 1))) f h i).natDegree ≤ d) ∧
      ∀ j k, d ≤ k → (layP1 n (fun i => (f i).coeff (d + 1)) (fun j => (h j).coeff d)
        (dot (fun i => (f i).coeff (d + 1)) (fun i => (f i).coeff (d + 1))) f h j).coeff k = 0 := by
  set α : Fin r₀ → ℝ := fun i => (f i).coeff (d + 1) with hαdef
  set β : Fin r₁ → ℝ := fun j => (h j).coeff d with hβdef
  set ν := dot α α with hνdef
  have hhd : ∀ j, (h j).natDegree ≤ d :=
    fun j => natDegree_le_iff_coeff_eq_zero.2 fun N hN => hh j N hN
  obtain ⟨T1, T2⟩ := top_coeffs hid hf hhd
  rw [bP_X] at T2
  have hfc : ∀ i k, d + 1 < k → (f i).coeff k = 0 :=
    fun i k hk => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hf i) hk)
  have hBf_top : (bP α f).coeff (d + 1) = ν := by
    rw [coeff_bP]; rfl
  have hBf_hi : ∀ k, d + 1 < k → (bP α f).coeff k = 0 := by
    intro k hk
    rw [coeff_bP]
    exact sum_eq_zero fun i _ => by rw [hfc i k hk, mul_zero]
  have hBh_top : (bP β h).coeff d = ν := by
    rw [coeff_bP]; exact T1
  have hBh_hi : ∀ k, d + 1 ≤ k → (bP β h).coeff k = 0 := by
    intro k hk
    rw [coeff_bP]
    exact sum_eq_zero fun j _ => by rw [hh j k hk, mul_zero]
  refine ⟨fun i => natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_, fun j k hk => ?_⟩
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [layP0, coeff_add, coeff_C_mul, coeff_sub, coeff_X_mul]
    rcases Nat.lt_or_ge M (d + 1) with h1 | h1
    · obtain rfl : d = M := by omega
      rw [T2, hBh_hi (d + 1) le_rfl, hBf_top]
      change α i + _ = 0
      field_simp
      ring
    rcases Nat.lt_or_ge M (d + 2) with h2 | h2
    · obtain rfl : M = d + 1 := by omega
      rw [hfc i (d + 1 + 1) (by omega), hBf_top, hBh_hi (d + 1 + 1) (by omega), coeff_X_mul,
        hBh_top, hBf_hi (d + 1 + 1) (by omega)]
      ring
    · obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      rw [hfc i _ (by omega), hBf_hi _ (by omega), hBh_hi _ (by omega), coeff_X_mul,
        hBh_hi _ (by omega), hBf_hi _ (by omega)]
      ring
  · simp only [layP1, coeff_add, coeff_C_mul, coeff_sub]
    rcases Nat.lt_or_ge k (d + 1) with h1 | h1
    · obtain rfl : d = k := by omega
      rw [T2, hBh_top]
      change β j + _ = 0
      field_simp
      ring
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [coeff_X_mul]
    rcases Nat.lt_or_ge k' (d + 1) with h2 | h2
    · obtain rfl : d = k' := by omega
      rw [hh j (d + 1) le_rfl, hBf_top, hBh_top, hBh_hi (d + 1) le_rfl]
      ring
    · rw [hh j _ (by omega), hBf_hi _ (by omega), hBh_hi _ (by omega), hBh_hi _ (by omega)]
      ring

theorem adm_top (n : ℕ) : Adm n (n : ℝ) := ⟨n, le_rfl, by ring⟩

/-- **Law VLS.** -/
theorem vls (n : ℕ) (hn : 0 < n) (cp cq : Θ → ℝ) :
    ∀ (t : ℕ) {r₀ r₁ : ℕ} (f : Fin r₀ → ℝ[X]) (h : Fin r₁ → ℝ[X]) (lam : ℝ),
      formP (n : ℝ) f h = C lam → (∀ i, (f i).natDegree ≤ t) →
      (∀ j k, t ≤ k → (h j).coeff k = 0) →
      ∀ (Φ₀ : ℝ → Fin r₀ → ℝ) (Φ₁ : ℝ → Fin r₁ → ℝ) (Ps : List (TFun Θ)),
        AgreeOn n Ps (stateL Φ₀ Φ₁) → Φ₀ n = evalV f n →
        ∃ sts : List (TStep Θ), sts.length = t ∧ (∀ st ∈ sts, st.Valid) ∧
          ChainOK n cp cq Ps sts ∧ ∀ (θ θ' : Θ) (s : ℝ), Adm n s →
            (finalS n cp cq Ps sts).getD 0 tzero θ θ' n s = pair n f h Φ₀ Φ₁ s ∧
            (finalS n cp cq Ps sts).getD 0 tzero θ θ' s n = pair n f h Φ₀ Φ₁ s := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  intro t
  induction t with
  | zero =>
    intro r₀ r₁ f h lam _ hf hh Φ₀ Φ₁ Ps hPs hn0
    have hfc : ∀ i (s : ℝ), (f i).eval s = (f i).eval (n : ℝ) := by
      intro i s
      rw [eq_C_of_natDegree_le_zero (hf i)]
      simp
    have hh0 : ∀ j (s : ℝ), (h j).eval s = 0 := by
      intro j s
      have : h j = 0 := Polynomial.ext fun k => by simpa using hh j k (Nat.zero_le k)
      simp [this]
    have hpair : ∀ s, pair n f h Φ₀ Φ₁ s = dot (Φ₀ n) (Φ₀ s) := by
      intro s
      have e1 : evalV f s = Φ₀ n := by
        rw [hn0]; funext i; exact hfc i s
      have e2 : evalV h s = fun _ => 0 := by
        funext j; exact hh0 j s
      simp [pair, e1, e2, dot]
    refine ⟨[], rfl, by simp, trivial, fun θ θ' s hs => ?_⟩
    have hs0 : Adm (n - 2 * 0) s := by simpa using hs
    have hn0' : Adm (n - 2 * 0) (n : ℝ) := by simpa using adm_top n
    refine ⟨?_, ?_⟩
    · rw [finalS, hPs 0 θ θ' _ _ hn0' hs0, hpair]; rfl
    · rw [finalS, hPs 0 θ θ' _ _ hs0 hn0', hpair, dot_comm]; rfl
  | succ d ih =>
    intro r₀ r₁ f h lam hid hf hh Φ₀ Φ₁ Ps hPs hn0
    set α : Fin r₀ → ℝ := fun i => (f i).coeff (d + 1) with hαdef
    set β : Fin r₁ → ℝ := fun j => (h j).coeff d with hβdef
    set ν := dot α α with hνdef
    have hhd : ∀ j, (h j).natDegree ≤ d :=
      fun j => natDegree_le_iff_coeff_eq_zero.2 fun N hN => hh j N hN
    have T1 := (top_coeffs hid hf hhd).1
    by_cases hν : ν = 0
    · have hα0 := eq_zero_of_dot_self hν
      have hβ0 := eq_zero_of_dot_self (T1.trans hν)
      have hf' : ∀ i, (f i).natDegree ≤ d := by
        intro i
        refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
        rcases Nat.lt_or_ge N (d + 2) with h1 | h1
        · obtain rfl : N = d + 1 := by omega
          exact hα0 i
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hf i) (by omega))
      have hh' : ∀ j k, d ≤ k → (h j).coeff k = 0 := by
        intro j k hk
        rcases Nat.lt_or_ge k (d + 1) with h1 | h1
        · obtain rfl : d = k := by omega
          exact hβ0 j
        · exact hh j k h1
      obtain ⟨sts, hl, hV, hC, hE⟩ := ih f h lam hid hf' hh' Φ₀ Φ₁
        (postS n cp cq (stepI Φ₀ Φ₁)) (postS_stepI n cp cq Φ₀ Φ₁) hn0
      refine ⟨stepI Φ₀ Φ₁ :: sts, by simp [hl], ?_, ⟨agree_trans hPs (preS_stepI n Φ₀ Φ₁), hC⟩,
        fun θ θ' s hs => hE θ θ' s hs⟩
      intro st hst
      rcases List.mem_cons.1 hst with rfl | hst
      · exact valid_stepI Φ₀ Φ₁
      · exact hV st hst
    · have hνpos : 0 < ν := lt_of_le_of_ne (dot_self_nonneg α) (Ne.symm hν)
      have hβν : dot β β = ν := T1
      have hid' : formP (n : ℝ) (layP0 n α β ν f h) (layP1 n α β ν f h) = C lam :=
        (formP_layP hnR hν rfl hβν f h).trans hid
      obtain ⟨hd0, hd1⟩ := layP_deg hnR hid hf hh hν
      have hn0' : (fun s => lay0 n α β ν s (Φ₀ s) (Φ₁ s)) n =
          evalV (layP0 n α β ν f h) n := by
        rw [evalV_layP0]
        simp only [lay0_top hnR, hn0]
      obtain ⟨sts, hl, hV, hC, hE⟩ := ih (layP0 n α β ν f h) (layP1 n α β ν f h) lam hid' hd0 hd1
        (fun s => lay0 n α β ν s (Φ₀ s) (Φ₁ s)) (fun s => lay1 n α β ν s (Φ₀ s) (Φ₁ s))
        (postS n cp cq (stepL n α β ν Φ₀ Φ₁))
        (by rw [postS_stepL n hnR cp cq α β hν rfl hβν]; exact agree_refl n _) hn0'
      have hpair : ∀ s, pair n (layP0 n α β ν f h) (layP1 n α β ν f h)
          (fun s => lay0 n α β ν s (Φ₀ s) (Φ₁ s)) (fun s => lay1 n α β ν s (Φ₀ s) (Φ₁ s)) s =
            pair n f h Φ₀ Φ₁ s := by
        intro s
        simp only [pair, evalV_layP0, evalV_layP1]
        exact pair_layer hnR hν rfl hβν s _ _ _ _
      refine ⟨stepL n α β ν Φ₀ Φ₁ :: sts, by simp [hl], ?_,
        ⟨agree_trans hPs (by rw [preS_stepL n hnR α β hν]; exact agree_refl n _), hC⟩,
        fun θ θ' s hs => ?_⟩
      · intro st hst
        rcases List.mem_cons.1 hst with rfl | hst
        · exact valid_stepL n α β hνpos rfl hβν Φ₀ Φ₁
        · exact hV st hst
      · rw [← hpair s]
        exact hE θ θ' s hs

end RowChain

end ExactGapFamilyTwo
