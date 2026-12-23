import ExactGapFamilyTwo.DiagLam

/-!
# The necessary law of the scaled column

`baseESDAll_diag_lam` (`DiagLam.lean`) asks for a first query `st0` of `ESD_{k+1}(m + 2)`
that leaves `G1 + lam · startE m a α'` on the level `1`, with `G1` decided by a column. On
the three points `s = m - 6, m - 4, m - 2` (admissible on the levels `0, 1, 2`) the start of
`ESD_{k+1}(m + 2)` has no level `1` and no level `2`, so every term of the first query that
reaches the level `1` or `2` there vanishes (`kill_at`): the level `1` after the query is
`(1 / n) U` and the level `0` before it is `R0 + n U` with `R0` a Gram part (`rows_at`),
`n = m + 2`. Quadratic forms on the three points then give
`n ^ 2 lam q(startE m a α') ≤ q(startE n a α)` for every weight vector (`colLam_qf3_le`);
the second difference `(1, -2, 1)` reads the coefficient of `s ^ 2 s' ^ 2`, the Lagrange
weights at `0` read the constant coefficient. With `c = lam n ^ 2` (`colLam_le`):
`c α' ≤ α` and `c n ^ 2 (1 - α') ≤ (1 - α) m ^ 2`, hence `c (n ^ 2 - 4 (m + 1) α') ≤ m ^ 2`
(`colLam_B`), the closed form of the bound `B(m, α')`.

No data, no `decide`, no `fin_cases`, no `maxHeartbeats`. Four `omega`: three in `adm_pt`
(natural-number bookkeeping of the index of an admissible point), one in
`colLam_le_of_diag` (the column is not empty).

Main results: `colLam_qf3_le`, `colLam_le`, `colLam_B`, `colLam_le_of_diag`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

variable {Θ : Type}

/-! ### Quadratic forms on three points -/

/-- The quadratic form of a two-point function on three points with three weights. -/
def qf3 (x s : Fin 3 → ℝ) (K : ℝ → ℝ → ℝ) : ℝ := ∑ i, ∑ j, x i * x j * K (s i) (s j)

theorem qf3_congr (x s : Fin 3 → ℝ) {K L : ℝ → ℝ → ℝ} (h : ∀ i j, K (s i) (s j) = L (s i) (s j)) :
    qf3 x s K = qf3 x s L := by
  simp only [qf3, Fin.sum_univ_three, h]

theorem qf3_add_smul (x s : Fin 3 → ℝ) (K L : ℝ → ℝ → ℝ) (c : ℝ) :
    qf3 x s (fun a b => K a b + c * L a b) = qf3 x s K + c * qf3 x s L := by
  simp only [qf3, Fin.sum_univ_three]
  ring

theorem qf3_smul (x s : Fin 3 → ℝ) (K : ℝ → ℝ → ℝ) (c : ℝ) :
    qf3 x s (fun a b => c * K a b) = c * qf3 x s K := by
  simp only [qf3, Fin.sum_univ_three]
  ring

theorem qf3_add (x s : Fin 3 → ℝ) (K L : ℝ → ℝ → ℝ) :
    qf3 x s (fun a b => K a b + L a b) = qf3 x s K + qf3 x s L := by
  simp only [qf3, Fin.sum_univ_three]
  ring

theorem levelGram_qf3 {P : TFun Θ} (h : LevelGram P) (θ : Θ) (x s : Fin 3 → ℝ) :
    0 ≤ qf3 x s (fun a b => P θ θ a b) := by
  obtain ⟨W, _, v, hv⟩ := h
  have hv' : ∀ a b, P θ θ a b = ∑ w, v (θ, a) w * v (θ, b) w := fun a b => hv (θ, a) (θ, b)
  have e : qf3 x s (fun a b => P θ θ a b) =
      ∑ w, (x 0 * v (θ, s 0) w + x 1 * v (θ, s 1) w + x 2 * v (θ, s 2) w) ^ 2 := by
    simp only [qf3, Fin.sum_univ_three, hv', Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [e]
  exact Finset.sum_nonneg fun w _ => sq_nonneg _

theorem levelGram_eq_zero {P : TFun Θ} (h : LevelGram P) {θ : Θ} {s : ℝ} (h0 : P θ θ s s = 0)
    (θ' : Θ) (s' : ℝ) : P θ θ' s s' = 0 := by
  obtain ⟨W, _, v, hv⟩ := h
  have hv' : ∀ a b c d, P a b c d = ∑ w, v (a, c) w * v (b, d) w :=
    fun a b c d => hv (a, c) (b, d)
  rw [hv'] at h0
  have hz : ∀ w, v (θ, s) w = 0 := fun w => mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun w _ => mul_self_nonneg (v (θ, s) w)).1 h0 w
      (Finset.mem_univ w))
  rw [hv']
  simp [hz]

theorem levelGram_getD : ∀ (Ps : List (TFun Θ)), (∀ P ∈ Ps, LevelGram P) →
    ∀ j, LevelGram (Ps.getD j tzero)
  | [], _, j => by rw [List.getD_nil]; exact isGram_zero
  | P :: _, h, 0 => by rw [List.getD_cons_zero]; exact h P List.mem_cons_self
  | _ :: Ps, h, j + 1 => by
    rw [List.getD_cons_succ]
    exact levelGram_getD Ps (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)) j

theorem qf3_level_nonneg (x s : Fin 3 → ℝ) (W : TLevel Θ) (hW : ∀ a ∈ W, 0 ≤ a.1)
    (F : ℝ × (Θ → ℝ → ℝ) × (Θ → ℝ → ℝ) → ℝ → ℝ) :
    0 ≤ qf3 x s (fun a b => (W.map fun w => w.1 * F w a * F w b).sum) := by
  induction W with
  | nil => simp [qf3]
  | cons w W ih =>
    have hw := hW w List.mem_cons_self
    have ih' := ih fun a ha => hW a (List.mem_cons_of_mem _ ha)
    have e : qf3 x s (fun a b => ((w :: W).map fun y => y.1 * F y a * F y b).sum) =
        w.1 * (x 0 * F w (s 0) + x 1 * F w (s 1) + x 2 * F w (s 2)) ^ 2 +
          qf3 x s (fun a b => (W.map fun y => y.1 * F y a * F y b).sum) := by
      simp only [qf3, Fin.sum_univ_three, List.map_cons, List.sum_cons]
      ring
    rw [e]
    exact add_nonneg (mul_nonneg hw (sq_nonneg _)) ih'

theorem qf3_preT_nonneg (x s : Fin 3 → ℝ) (θ : Θ) : ∀ (n : ℕ) (κ : TFun Θ) (Ws : List (TLevel Θ)),
    0 ≤ qf3 x s (fun a b => κ θ θ a b) → (∀ W ∈ Ws, ∀ a ∈ W, 0 ≤ a.1) →
    ∀ j, 0 ≤ qf3 x s (fun a b => (preT n κ Ws).getD j tzero θ θ a b)
  | n, κ, [], hκ, _, 0 => by simpa [preT] using hκ
  | n, κ, [], _, _, j + 1 => by simp [preT, tzero, qf3]
  | n, κ, W :: Ws, hκ, hW, 0 => by
    simp only [preT, List.getD_cons_zero]
    refine le_of_le_of_eq ?_ (qf3_add_smul x s (fun a b => κ θ θ a b) (fun a b =>
      (W.map fun y => y.1 * ((n : ℝ) * y.2.1 θ a + a * y.2.2 θ a) *
        ((n : ℝ) * y.2.1 θ b + b * y.2.2 θ b)).sum) (1 / (n : ℝ))).symm
    exact add_nonneg hκ (mul_nonneg (by positivity) (qf3_level_nonneg x s W
      (hW W List.mem_cons_self) fun y a => (n : ℝ) * y.2.1 θ a + a * y.2.2 θ a))
  | n, κ, W :: Ws, _, hW, j + 1 => by
    simp only [preT, List.getD_cons_succ]
    refine qf3_preT_nonneg x s θ (n - 2) _ Ws ?_ (fun W' h => hW W' (List.mem_cons_of_mem _ h)) j
    refine le_of_le_of_eq ?_ (qf3_smul x s (fun a b =>
      (W.map fun y => y.1 * y.2.2 θ a * y.2.2 θ b).sum) (1 / (n : ℝ))).symm
    exact mul_nonneg (by positivity)
      (qf3_level_nonneg x s W (hW W List.mem_cons_self) fun y a => y.2.2 θ a)

theorem qf3_preS_nonneg (x s : Fin 3 → ℝ) (θ : Θ) (n : ℕ) {st : TStep Θ} (hV : st.Valid) (j : ℕ) :
    0 ≤ qf3 x s (fun a b => (preS n st).getD j tzero θ θ a b) := by
  obtain ⟨hN, hPp, hPq, hW⟩ := hV
  simp only [preS, addL_getD]
  have e1 := levelGram_qf3 (levelGram_getD _ hN j) θ x s
  have e2 := levelGram_qf3 (levelGram_getD _ hPp j) θ x s
  have e3 := levelGram_qf3 (levelGram_getD _ hPq j) θ x s
  have e4 := qf3_preT_nonneg x s θ n tzero st.W (by simp [qf3, tzero]) hW j
  rw [qf3_add, qf3_add, qf3_add]
  linarith


/-! ### The first query on the level-`2`-admissible points -/

theorem getD_weights : ∀ (Ws : List (TLevel Θ)), (∀ W ∈ Ws, ∀ a ∈ W, 0 ≤ a.1) →
    ∀ i, ∀ a ∈ Ws.getD i [], 0 ≤ a.1
  | [], _, i => by simp
  | W :: _, hW, 0 => by simpa using hW W List.mem_cons_self
  | _ :: Ws, hW, i + 1 => by
    simpa using getD_weights Ws (fun W' h => hW W' (List.mem_cons_of_mem _ h)) i

theorem getD_map_swapT : ∀ (Ws : List (TLevel Θ)) (i : ℕ),
    (Ws.map swapT).getD i [] = swapT (Ws.getD i [])
  | [], i => by simp [swapT]
  | W :: _, 0 => by simp
  | _ :: Ws, i + 1 => by simpa using getD_map_swapT Ws i

theorem preT_getD_zero_pad (n : ℕ) (κ : TFun Θ) (Ws : List (TLevel Θ)) (θ θ' : Θ) (s s' : ℝ) :
    (preT n κ Ws).getD 0 tzero θ θ' s s' = κ θ θ' s s' + 1 / (n : ℝ) * ((Ws.getD 0 []).map
      fun a => a.1 * (n * a.2.1 θ s + s * a.2.2 θ s) *
        (n * a.2.1 θ' s' + s' * a.2.2 θ' s')).sum := by
  rcases Ws with _ | ⟨W, Ws⟩ <;> simp [preT]

theorem preT_getD_one_pad (n : ℕ) (κ : TFun Θ) (Ws : List (TLevel Θ)) (θ θ' : Θ) (s s' : ℝ) :
    (preT n κ Ws).getD 1 tzero θ θ' s s' =
      1 / (n : ℝ) * ((Ws.getD 0 []).map fun a => a.1 * a.2.2 θ s * a.2.2 θ' s').sum +
      1 / ((n - 2 : ℕ) : ℝ) * ((Ws.getD 1 []).map fun a =>
        a.1 * (((n - 2 : ℕ) : ℝ) * a.2.1 θ s + s * a.2.2 θ s) *
          (((n - 2 : ℕ) : ℝ) * a.2.1 θ' s' + s' * a.2.2 θ' s')).sum := by
  rcases Ws with _ | ⟨W0, _ | ⟨W1, Ws⟩⟩ <;> simp [preT, tzero]

theorem preT_getD_two_ge (n : ℕ) (κ : TFun Θ) (Ws : List (TLevel Θ))
    (hW : ∀ W ∈ Ws, ∀ a ∈ W, 0 ≤ a.1) (θ : Θ) (s : ℝ) :
    1 / ((n - 2 : ℕ) : ℝ) * ((Ws.getD 1 []).map fun a => a.1 * a.2.2 θ s * a.2.2 θ s).sum ≤
      (preT n κ Ws).getD 2 tzero θ θ s s := by
  rcases Ws with _ | ⟨W0, _ | ⟨W1, Ws⟩⟩
  · simp [preT, tzero]
  · simp [preT, tzero]
  · simp only [preT, List.getD_cons_succ, List.getD_cons_zero]
    rw [preT_getD_kappa, if_pos rfl]
    have := preT_diag_nonneg (n - 2 - 2) tzero Ws (fun _ _ => by simp [tzero])
      (fun W h => hW W (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) 0 θ s
    linarith

theorem kill_of_sq {W : TLevel Θ} (hW : ∀ a ∈ W, 0 ≤ a.1)
    {f : ℝ × (Θ → ℝ → ℝ) × (Θ → ℝ → ℝ) → ℝ} (h : (W.map fun a => a.1 * f a * f a).sum = 0) :
    ∀ a ∈ W, a.1 * f a = 0 := by
  induction W with
  | nil => intro a ha; simp at ha
  | cons b W ih =>
    simp only [List.map_cons, List.sum_cons] at h
    have hb := hW b List.mem_cons_self
    have hW' : ∀ a ∈ W, 0 ≤ a.1 := fun a ha => hW a (List.mem_cons_of_mem _ ha)
    have h1 : 0 ≤ b.1 * f b * f b := by
      simpa only [mul_assoc] using mul_nonneg hb (mul_self_nonneg (f b))
    have h2 := level_sum_nonneg W hW' f
    have h3 : b.1 * f b * f b = 0 := by linarith
    have h4 : (W.map fun a => a.1 * f a * f a).sum = 0 := by linarith
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · have : (a.1 * f a) * (a.1 * f a) = 0 := by linear_combination a.1 * h3
      exact mul_self_eq_zero.1 this
    · exact ih hW' h4 a ha

theorem sum_map_zero {W : TLevel Θ} {F : ℝ × (Θ → ℝ → ℝ) × (Θ → ℝ → ℝ) → ℝ}
    (h : ∀ a ∈ W, F a = 0) : (W.map F).sum = 0 := by
  rw [List.map_congr_left h]
  simp

/-- **The terms of a first query vanish where the start has no level `1` and no level `2`.** -/
theorem kill_at (m : ℕ) (hm : 0 < m) {st : TStep Θ} (hV : st.Valid) (θ : Θ) (s : ℝ)
    (h1 : (preS (m + 2) st).getD 1 tzero θ θ s s = 0)
    (h2 : (preS (m + 2) st).getD 2 tzero θ θ s s = 0) :
    st.N.getD 1 tzero θ θ s s = 0 ∧ st.Pp.getD 1 tzero θ θ s s = 0 ∧
      st.Pq.getD 1 tzero θ θ s s = 0 ∧ (∀ a ∈ st.W.getD 0 [], a.1 * a.2.2 θ s = 0) ∧
      (∀ a ∈ st.W.getD 1 [], a.1 * a.2.2 θ s = 0) ∧
      (∀ a ∈ st.W.getD 1 [], a.1 * a.2.1 θ s = 0) := by
  obtain ⟨hN, hPp, hPq, hW⟩ := hV
  have hW0 := getD_weights st.W hW 0
  have hW1 := getD_weights st.W hW 1
  simp only [preS, addL_getD] at h1 h2
  rw [preT_getD_one_pad] at h1
  have g2 := preT_getD_two_ge (m + 2) tzero st.W hW θ s
  have em : ((m + 2 - 2 : ℕ) : ℝ) = m := by simp
  have en : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  rw [em, en] at h1
  rw [em] at g2
  have n1 := getD_diag_nonneg _ hN 1 θ s
  have p1 := getD_diag_nonneg _ hPp 1 θ s
  have q1 := getD_diag_nonneg _ hPq 1 θ s
  have n2 := getD_diag_nonneg _ hN 2 θ s
  have p2 := getD_diag_nonneg _ hPp 2 θ s
  have q2 := getD_diag_nonneg _ hPq 2 θ s
  have hv0 := level_sum_nonneg _ hW0 fun a => a.2.2 θ s
  have hv1 := level_sum_nonneg _ hW1 fun a => a.2.2 θ s
  have hg1 := level_sum_nonneg _ hW1 fun a => (m : ℝ) * a.2.1 θ s + s * a.2.2 θ s
  beta_reduce at hv0 hv1 hg1
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have c0 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
  have c1 : (0 : ℝ) < 1 / (m : ℝ) := by positivity
  have t0 := mul_nonneg c0.le hv0
  have t1 := mul_nonneg c1.le hg1
  have t2 := mul_nonneg c1.le hv1
  have z0 : 1 / ((m : ℝ) + 2) *
      ((st.W.getD 0 []).map fun a => a.1 * a.2.2 θ s * a.2.2 θ s).sum = 0 := by linarith
  have z1 : 1 / (m : ℝ) * ((st.W.getD 1 []).map fun a =>
      a.1 * ((m : ℝ) * a.2.1 θ s + s * a.2.2 θ s) * ((m : ℝ) * a.2.1 θ s + s * a.2.2 θ s)).sum =
      0 := by linarith
  have z2 : 1 / (m : ℝ) * ((st.W.getD 1 []).map fun a => a.1 * a.2.2 θ s * a.2.2 θ s).sum =
      0 := by linarith
  have k0 := kill_of_sq hW0 ((mul_eq_zero.1 z0).resolve_left c0.ne')
  have kg := kill_of_sq hW1 ((mul_eq_zero.1 z1).resolve_left c1.ne')
  have kv := kill_of_sq hW1 ((mul_eq_zero.1 z2).resolve_left c1.ne')
  refine ⟨by linarith, by linarith, by linarith, k0, kv, fun a ha => ?_⟩
  have e : (m : ℝ) * (a.1 * a.2.1 θ s) = 0 := by
    linear_combination kg a ha - s * kv a ha
  exact (mul_eq_zero.1 e).resolve_left hmr.ne'

/-- **The rows of a first query on the killed points**: the level `1` after the query is
`(1 / n) U` and the level `0` before it is the Gram part plus `n U`. -/
theorem rows_at (m : ℕ) (hm : 0 < m) {st : TStep Θ} (hV : st.Valid) (cp cq : Θ → ℝ) (θ : Θ)
    (s s' : ℝ) (h1 : (preS (m + 2) st).getD 1 tzero θ θ s s = 0)
    (h2 : (preS (m + 2) st).getD 2 tzero θ θ s s = 0)
    (h1' : (preS (m + 2) st).getD 1 tzero θ θ s' s' = 0)
    (h2' : (preS (m + 2) st).getD 2 tzero θ θ s' s' = 0) :
    (postS (m + 2) cp cq st).getD 1 tzero θ θ s s' =
        1 / ((m : ℝ) + 2) * ((st.W.getD 0 []).map fun a => a.1 * a.2.1 θ s * a.2.1 θ s').sum ∧
      (preS (m + 2) st).getD 0 tzero θ θ s s' =
        st.N.getD 0 tzero θ θ s s' + (st.Pp.getD 0 tzero θ θ s s' + st.Pq.getD 0 tzero θ θ s s') +
          ((m : ℝ) + 2) * ((st.W.getD 0 []).map fun a => a.1 * a.2.1 θ s * a.2.1 θ s').sum := by
  obtain ⟨kN, kP, kQ, k0, kv, ku⟩ := kill_at m hm hV θ s h1 h2
  obtain ⟨-, -, -, k0', -, -⟩ := kill_at m hm hV θ s' h1' h2'
  have hV' := hV
  obtain ⟨hN, hPp, hPq, -⟩ := hV'
  have em : ((m + 2 - 2 : ℕ) : ℝ) = m := by simp
  have en : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  constructor
  · simp only [postS, addL_getD, map_mulT_getD]
    rw [preT_getD_one_pad, getD_map_swapT, getD_map_swapT, em, en,
      levelGram_eq_zero (levelGram_getD _ hN 1) kN, levelGram_eq_zero (levelGram_getD _ hPp 1) kP,
      levelGram_eq_zero (levelGram_getD _ hPq 1) kQ]
    have hz : ((swapT (st.W.getD 1 [])).map fun a => a.1 *
        ((m : ℝ) * a.2.1 θ s + s * a.2.2 θ s) * ((m : ℝ) * a.2.1 θ s' + s' * a.2.2 θ s')).sum =
        0 := by
      simp only [swapT, List.map_map]
      refine sum_map_zero fun a ha => ?_
      simp only [Function.comp_apply]
      linear_combination
        ((m : ℝ) * a.2.2 θ s' + s' * a.2.1 θ s') * ((m : ℝ) * kv a ha + s * ku a ha)
    rw [hz]
    simp only [swapT, List.map_map, Function.comp_def]
    ring
  · simp only [preS, addL_getD]
    rw [preT_getD_zero_pad, en]
    have hs : ((st.W.getD 0 []).map fun a => a.1 * (((m : ℝ) + 2) * a.2.1 θ s + s * a.2.2 θ s) *
        (((m : ℝ) + 2) * a.2.1 θ s' + s' * a.2.2 θ s')).sum =
        ((st.W.getD 0 []).map fun a => ((m : ℝ) + 2) ^ 2 * (a.1 * a.2.1 θ s * a.2.1 θ s')).sum := by
      refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
      linear_combination (((m : ℝ) + 2) * s' * a.2.1 θ s + s * s' * a.2.2 θ s) * k0' a ha +
        (s * ((m : ℝ) + 2) * a.2.1 θ s') * k0 a ha
    rw [hs, List.sum_map_mul_left]
    simp only [tzero]
    field_simp
    ring

/-! ### Three points and the quadratic law -/

/-- The three points `m - 6, m - 4, m - 2`. -/
def colPts (m : ℕ) : Fin 3 → ℝ := fun i => (m : ℝ) - 6 + 2 * ((i : ℕ) : ℝ)

/-- The three points are admissible on the levels `0, 1, 2` of `m + 2` variables (three `omega`:
the index of the point and two natural-number subtractions). -/
theorem adm_pt (m : ℕ) (hm : 4 ≤ m) (i : Fin 3) (j : ℕ) (hj : j ≤ 2) :
    Adm (m + 2 - 2 * j) (colPts m i) := by
  have hi := i.isLt
  refine ⟨m + i - 2 - j, by omega, ?_⟩
  have h1 : m + (i : ℕ) - 2 - j + (2 + j) = m + i := by omega
  have h2 : m + 2 - 2 * j + 2 * j = m + 2 := by omega
  have e1 : ((m + (i : ℕ) - 2 - j : ℕ) : ℝ) = (m : ℝ) + ((i : ℕ) : ℝ) - 2 - j := by
    have := congrArg (fun z : ℕ => (z : ℝ)) h1
    push_cast at this
    linarith
  have e2 : ((m + 2 - 2 * j : ℕ) : ℝ) = (m : ℝ) + 2 - 2 * j := by
    have := congrArg (fun z : ℕ => (z : ℝ)) h2
    push_cast at this
    linarith
  rw [e1, e2, colPts]
  ring

/-- **The quadratic law of the scaled column** on the three points, for every weight vector. -/
theorem colLam_qf3_le (m : ℕ) (hm : 4 ≤ m) (a α α' lam : ℝ) (st0 : TStep (Fin 3))
    (hV0 : st0.Valid) (h0 : AgreeOn (m + 2) [startE (m + 2) a α] (preS (m + 2) st0))
    (G1 : List (TFun (Fin 3)))
    (h1 : AgreeOn (m + 2) (postS (m + 2) cp3 cq3 st0)
      (addL G1 [tzero, smulT lam (startE m a α')]))
    (st1 : TStep (Fin 3)) (hV1 : st1.Valid) (hG : AgreeOn (m + 2) G1 (preS (m + 2) st1))
    (x : Fin 3 → ℝ) :
    ((m : ℝ) + 2) ^ 2 * lam * qf3 x (colPts m) (fun p q => startE m a α' 0 0 p q) ≤
      qf3 x (colPts m) (fun p q => startE (m + 2) a α 0 0 p q) := by
  have hm0 : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have A0 : ∀ i, Adm (m + 2 - 2 * 0) (colPts m i) := fun i => adm_pt m hm i 0 (by norm_num)
  have A1 : ∀ i, Adm (m + 2 - 2 * 1) (colPts m i) := fun i => adm_pt m hm i 1 (by norm_num)
  have A2 : ∀ i, Adm (m + 2 - 2 * 2) (colPts m i) := fun i => adm_pt m hm i 2 (by norm_num)
  have z1 : ∀ i, (preS (m + 2) st0).getD 1 tzero 0 0 (colPts m i) (colPts m i) = 0 := fun i => by
    rw [← h0 1 0 0 _ _ (A1 i) (A1 i)]
    simp [tzero]
  have z2 : ∀ i, (preS (m + 2) st0).getD 2 tzero 0 0 (colPts m i) (colPts m i) = 0 := fun i => by
    rw [← h0 2 0 0 _ _ (A2 i) (A2 i)]
    simp [tzero]
  have R := fun i j => rows_at m hm0 hV0 cp3 cq3 0 (colPts m i) (colPts m j) (z1 i) (z2 i)
    (z1 j) (z2 j)
  have hN := hV0.1
  have hPp := hV0.2.1
  have hPq := hV0.2.2.1
  have eA : qf3 x (colPts m) (fun p q => startE (m + 2) a α 0 0 p q) =
      qf3 x (colPts m) (fun p q => st0.N.getD 0 tzero 0 0 p q +
        (st0.Pp.getD 0 tzero 0 0 p q + st0.Pq.getD 0 tzero 0 0 p q)) +
      ((m : ℝ) + 2) * qf3 x (colPts m)
        (fun p q => ((st0.W.getD 0 []).map fun a => a.1 * a.2.1 0 p * a.2.1 0 q).sum) := by
    refine (qf3_congr x (colPts m) fun i j => ?_).trans (qf3_add_smul _ _ _ _ _)
    have := h0 0 0 0 _ _ (A0 i) (A0 j)
    simp only [List.getD_cons_zero] at this
    rw [this, (R i j).2]
  have eR : 0 ≤ qf3 x (colPts m) (fun p q => st0.N.getD 0 tzero 0 0 p q +
        (st0.Pp.getD 0 tzero 0 0 p q + st0.Pq.getD 0 tzero 0 0 p q)) := by
    rw [qf3_add, qf3_add]
    have := levelGram_qf3 (levelGram_getD _ hN 0) 0 x (colPts m)
    have := levelGram_qf3 (levelGram_getD _ hPp 0) 0 x (colPts m)
    have := levelGram_qf3 (levelGram_getD _ hPq 0) 0 x (colPts m)
    linarith
  have eP : qf3 x (colPts m) (fun p q => (postS (m + 2) cp3 cq3 st0).getD 1 tzero 0 0 p q) =
      1 / ((m : ℝ) + 2) * qf3 x (colPts m)
        (fun p q => ((st0.W.getD 0 []).map fun a => a.1 * a.2.1 0 p * a.2.1 0 q).sum) :=
    (qf3_congr x (colPts m) fun i j => (R i j).1).trans (qf3_smul _ _ _ _)
  have eH : qf3 x (colPts m) (fun p q => (postS (m + 2) cp3 cq3 st0).getD 1 tzero 0 0 p q) =
      qf3 x (colPts m) (fun p q => G1.getD 1 tzero 0 0 p q) +
        lam * qf3 x (colPts m) (fun p q => startE m a α' 0 0 p q) := by
    refine (qf3_congr x (colPts m) fun i j => ?_).trans (qf3_add_smul _ _ _ _ _)
    rw [h1 1 0 0 _ _ (A1 i) (A1 j), addL_getD]
    simp [smulT]
  have eG : qf3 x (colPts m) (fun p q => G1.getD 1 tzero 0 0 p q) =
      qf3 x (colPts m) (fun p q => (preS (m + 2) st1).getD 1 tzero 0 0 p q) :=
    qf3_congr x (colPts m) fun i j => hG 1 0 0 _ _ (A1 i) (A1 j)
  have hG0 := qf3_preS_nonneg x (colPts m) (0 : Fin 3) (m + 2) hV1 1
  rw [← eG] at hG0
  have hn : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have key : ((m : ℝ) + 2) ^ 2 * (1 / ((m : ℝ) + 2)) = (m : ℝ) + 2 := by
    field_simp
  have hGn := mul_nonneg (sq_nonneg ((m : ℝ) + 2)) hG0
  generalize qf3 x (colPts m) (fun p q => G1.getD 1 tzero 0 0 p q) = QG at eH hGn
  generalize qf3 x (colPts m) (fun p q => (postS (m + 2) cp3 cq3 st0).getD 1 tzero 0 0 p q) =
    QP at eH eP
  generalize qf3 x (colPts m)
    (fun p q => ((st0.W.getD 0 []).map fun a => a.1 * a.2.1 0 p * a.2.1 0 q).sum) = QU at eA eP
  generalize 1 / ((m : ℝ) + 2) = r at eP key
  have hPU : ((m : ℝ) + 2) ^ 2 * QP = ((m : ℝ) + 2) * QU := by
    rw [eP]
    linear_combination QU * key
  nlinarith

/-- The Lagrange weights at `0` on the three points: they read the constant coefficient. -/
noncomputable def colWA (m : ℕ) : Fin 3 → ℝ :=
  ![((m : ℝ) - 4) * ((m : ℝ) - 2) / 8, -(((m : ℝ) - 6) * ((m : ℝ) - 2)) / 4,
    ((m : ℝ) - 6) * ((m : ℝ) - 4) / 8]

/-- The second difference: it reads the coefficient of `s ^ 2 s' ^ 2`. -/
def colWC : Fin 3 → ℝ := ![1, -2, 1]

theorem qf3_startE_A (m M : ℕ) (a α : ℝ) :
    qf3 (colWA m) (colPts m) (fun p q => startE M a α 0 0 p q) = a * α := by
  simp [qf3, Fin.sum_univ_three, startE, colPts, colWA]
  ring

theorem qf3_startE_C (m M : ℕ) (a α : ℝ) :
    qf3 colWC (colPts m) (fun p q => startE M a α 0 0 p q) = 64 * ((1 - α) / (M : ℝ) ^ 2) := by
  simp [qf3, Fin.sum_univ_three, startE, colPts, colWC]
  ring

/-- **Law COL-LE.** With `c = lam (m + 2) ^ 2`: `c α' ≤ α` and
`c (m + 2) ^ 2 (1 - α') ≤ (1 - α) m ^ 2` (the window of the weight `α` of
`ESD_{k+1}(m + 2)`). -/
theorem colLam_le (m : ℕ) (hm : 4 ≤ m) (a α α' lam : ℝ) (ha : 0 < a) (st0 : TStep (Fin 3))
    (hV0 : st0.Valid) (h0 : AgreeOn (m + 2) [startE (m + 2) a α] (preS (m + 2) st0))
    (G1 : List (TFun (Fin 3)))
    (h1 : AgreeOn (m + 2) (postS (m + 2) cp3 cq3 st0)
      (addL G1 [tzero, smulT lam (startE m a α')]))
    (st1 : TStep (Fin 3)) (hV1 : st1.Valid) (hG : AgreeOn (m + 2) G1 (preS (m + 2) st1)) :
    lam * ((m : ℝ) + 2) ^ 2 * α' ≤ α ∧
      lam * ((m : ℝ) + 2) ^ 4 * (1 - α') ≤ (1 - α) * (m : ℝ) ^ 2 := by
  have hA := colLam_qf3_le m hm a α α' lam st0 hV0 h0 G1 h1 st1 hV1 hG (colWA m)
  have hC := colLam_qf3_le m hm a α α' lam st0 hV0 h0 G1 h1 st1 hV1 hG colWC
  rw [qf3_startE_A, qf3_startE_A] at hA
  rw [qf3_startE_C, qf3_startE_C] at hC
  have hmr : (0 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le (by norm_num) hm
  have hn : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  constructor
  · have h : a * (lam * ((m : ℝ) + 2) ^ 2 * α') ≤ a * α := by linarith
    exact le_of_mul_le_mul_left h ha
  · have e1 : (1 - α') / (m : ℝ) ^ 2 * (m : ℝ) ^ 2 = 1 - α' := div_mul_cancel₀ _ (by positivity)
    have e2 : (1 - α) / (((m + 2 : ℕ) : ℝ)) ^ 2 * (((m + 2 : ℕ) : ℝ)) ^ 2 = 1 - α :=
      div_mul_cancel₀ _ (by positivity)
    generalize (1 - α') / (m : ℝ) ^ 2 = D' at hC e1
    generalize (1 - α) / (((m + 2 : ℕ) : ℝ)) ^ 2 = D at hC e2
    push_cast at e2
    rw [← e1, ← e2]
    have hp : (0 : ℝ) ≤ (m : ℝ) ^ 2 * ((m : ℝ) + 2) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hC hp]

/-- **The closed form of the bound** `B(m, α') = m ^ 2 / ((m + 2) ^ 2 - 4 (m + 1) α')`:
`lam (m + 2) ^ 2 ((m + 2) ^ 2 - 4 (m + 1) α') ≤ m ^ 2`. -/
theorem colLam_B (m : ℕ) (hm : 4 ≤ m) (a α α' lam : ℝ) (ha : 0 < a) (st0 : TStep (Fin 3))
    (hV0 : st0.Valid) (h0 : AgreeOn (m + 2) [startE (m + 2) a α] (preS (m + 2) st0))
    (G1 : List (TFun (Fin 3)))
    (h1 : AgreeOn (m + 2) (postS (m + 2) cp3 cq3 st0)
      (addL G1 [tzero, smulT lam (startE m a α')]))
    (st1 : TStep (Fin 3)) (hV1 : st1.Valid) (hG : AgreeOn (m + 2) G1 (preS (m + 2) st1)) :
    lam * ((m : ℝ) + 2) ^ 2 * (((m : ℝ) + 2) ^ 2 - 4 * ((m : ℝ) + 1) * α') ≤ (m : ℝ) ^ 2 := by
  obtain ⟨h1', h2'⟩ := colLam_le m hm a α α' lam ha st0 hV0 h0 G1 h1 st1 hV1 hG
  nlinarith [mul_le_mul_of_nonneg_right h1' (sq_nonneg (m : ℝ))]

/-- **COL-LE on the hypotheses of `baseESDAll_diag_lam`** (one `omega`: the column is not
empty): every satisfying instance has `c α' ≤ α`, `c (m + 2) ^ 2 (1 - α') ≤ (1 - α) m ^ 2`
and `c ((m + 2) ^ 2 - 4 (m + 1) α') ≤ m ^ 2`, `c = lam (m + 2) ^ 2`. -/
theorem colLam_le_of_diag (k m : ℕ) (hkm : k + 2 ≤ m) (hm : 4 ≤ m) (a α α' lam : ℝ) (ha : 0 < a)
    (st0 : TStep (Fin 3)) (hV0 : st0.Valid)
    (h0 : AgreeOn (m + 2) [startE (m + 2) a α] (preS (m + 2) st0))
    (G1 : List (TFun (Fin 3)))
    (h1 : AgreeOn (m + 2) (postS (m + 2) cp3 cq3 st0)
      (addL G1 [tzero, smulT lam (startE m a α')]))
    (col : List (TStep (Fin 3))) (hlc : col.length = m - k - 1) (hVc : ∀ st ∈ col, st.Valid)
    (hCc : ChainOK (m + 2) cp3 cq3 G1 col) :
    lam * ((m : ℝ) + 2) ^ 2 * α' ≤ α ∧
      lam * ((m : ℝ) + 2) ^ 4 * (1 - α') ≤ (1 - α) * (m : ℝ) ^ 2 ∧
      lam * ((m : ℝ) + 2) ^ 2 * (((m : ℝ) + 2) ^ 2 - 4 * ((m : ℝ) + 1) * α') ≤ (m : ℝ) ^ 2 := by
  obtain ⟨c0, rest, rfl⟩ : ∃ c0 rest, col = c0 :: rest := by
    cases col with
    | nil =>
      simp only [List.length_nil] at hlc
      omega
    | cons c0 rest => exact ⟨c0, rest, rfl⟩
  have hV1 := hVc c0 List.mem_cons_self
  have hG := hCc.1
  exact ⟨(colLam_le m hm a α α' lam ha st0 hV0 h0 G1 h1 c0 hV1 hG).1,
    (colLam_le m hm a α α' lam ha st0 hV0 h0 G1 h1 c0 hV1 hG).2,
    colLam_B m hm a α α' lam ha st0 hV0 h0 G1 h1 c0 hV1 hG⟩

end ExactGapFamilyTwo
