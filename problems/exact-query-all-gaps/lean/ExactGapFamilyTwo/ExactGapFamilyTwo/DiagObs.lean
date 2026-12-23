import ExactGapFamilyTwo.Diag

/-!
# The column of the diagonal map at full scale is empty

`baseESDAll_diag` (`Diag.lean`) asks for a first query `st0` of `ESD_{k+1}(m + 2)` whose level
`1` after the query carries the start `startE m a α'` of the moved certificate at full scale,
plus a column chain deciding the rest `G1`. These hypotheses are unsatisfiable as soon as the column
is not empty (`k + 2 ≤ m`), for every weight `a ≥ 0` and every `α ≤ 1`, `α'`
(`diag_column_false`). At the point `(θ, s = m)` the level `1` after a first query is at most
`1 / (m + 2) ^ 2` times the start at the level `0` (`postS_one_le`): a query of `C` carries
the amplitude `(m + 2) u + s v` of the level `0` to the amplitude `u` of the level `1`, and `v`
vanishes there because the start has no level `1`. The moved start equals `a + m ^ 2` at that point.

No data, no `decide`, no `fin_cases`. One `omega` (in `diag_column_false`, the length of the
column is positive).

Main results: `postS_one_le`, `diag_column_false`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

variable {Θ : Type}

/-! ### Diagonal values of levels -/

theorem levelGram_diag {P : TFun Θ} (h : LevelGram P) (θ : Θ) (s : ℝ) : 0 ≤ P θ θ s s := by
  obtain ⟨W, _, v, hv⟩ := h
  have e := hv (θ, s) (θ, s)
  simp only at e
  rw [e]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem getD_diag_nonneg : ∀ (Ps : List (TFun Θ)), (∀ P ∈ Ps, LevelGram P) →
    ∀ (j : ℕ) (θ : Θ) (s : ℝ), 0 ≤ Ps.getD j tzero θ θ s s
  | [], _, j, θ, s => by simp [tzero]
  | P :: _, h, 0, θ, s => by simpa using levelGram_diag (h P List.mem_cons_self) θ s
  | _ :: Ps, h, j + 1, θ, s => by
    simpa only [List.getD_cons_succ] using
      getD_diag_nonneg Ps (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)) j θ s

theorem level_sum_nonneg (W : TLevel Θ) (hW : ∀ a ∈ W, 0 ≤ a.1)
    (g : ℝ × (Θ → ℝ → ℝ) × (Θ → ℝ → ℝ) → ℝ) : 0 ≤ (W.map fun a => a.1 * g a * g a).sum := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  simpa only [mul_assoc] using mul_nonneg (hW a ha) (mul_self_nonneg (g a))

theorem preT_diag_nonneg : ∀ (n : ℕ) (κ : TFun Θ) (Ws : List (TLevel Θ)),
    (∀ θ s, 0 ≤ κ θ θ s s) → (∀ W ∈ Ws, ∀ a ∈ W, 0 ≤ a.1) →
    ∀ (j : ℕ) (θ : Θ) (s : ℝ), 0 ≤ (preT n κ Ws).getD j tzero θ θ s s
  | n, κ, [], hκ, _, 0, θ, s => by simpa [preT] using hκ θ s
  | n, κ, [], _, _, j + 1, θ, s => by simp [preT, tzero]
  | n, κ, W :: Ws, hκ, hW, 0, θ, s => by
    simp only [preT, List.getD_cons_zero]
    have h1 := level_sum_nonneg W (hW W List.mem_cons_self)
      (fun a => (n : ℝ) * a.2.1 θ s + s * a.2.2 θ s)
    have h2 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    exact add_nonneg (hκ θ s) (mul_nonneg h2 h1)
  | n, κ, W :: Ws, _, hW, j + 1, θ, s => by
    simp only [preT, List.getD_cons_succ]
    refine preT_diag_nonneg (n - 2) _ Ws (fun θ s => ?_)
      (fun W' h => hW W' (List.mem_cons_of_mem _ h)) j θ s
    exact mul_nonneg (by positivity)
      (level_sum_nonneg W (hW W List.mem_cons_self) fun a => a.2.2 θ s)

theorem preS_diag_nonneg (n : ℕ) {st : TStep Θ} (hV : st.Valid) (j : ℕ) (θ : Θ) (s : ℝ) :
    0 ≤ (preS n st).getD j tzero θ θ s s := by
  obtain ⟨hN, hPp, hPq, hW⟩ := hV
  simp only [preS, addL_getD]
  have e1 := getD_diag_nonneg _ hN j θ s
  have e2 := getD_diag_nonneg _ hPp j θ s
  have e3 := getD_diag_nonneg _ hPq j θ s
  have e4 := preT_diag_nonneg n tzero st.W (fun _ _ => by simp [tzero]) hW j θ s
  linarith

/-! ### The first query at the point `s = m` -/

/-- At `s = s' = n` the head level of `preT n` does not see the exchange of `u` and `v`. -/
theorem preT_swap_head (n : ℕ) (Ws : List (TLevel Θ)) (θ : Θ) :
    (preT n tzero (Ws.map swapT)).getD 0 tzero θ θ (n : ℝ) (n : ℝ) =
      (preT n tzero Ws).getD 0 tzero θ θ (n : ℝ) (n : ℝ) := by
  rcases Ws with _ | ⟨W, Ws⟩
  · rfl
  · simp only [List.map_cons, preT, List.getD_cons_zero, swapT, List.map_map]
    congr 2
    refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
    simp only [Function.comp]
    ring

/-- If `c v² = 0` for the whole level, the head amplitude is `N u`. -/
theorem sum_head_of_carry (W : TLevel Θ) (hW : ∀ a ∈ W, 0 ≤ a.1) (θ : Θ) (s N : ℝ)
    (h : (W.map fun a => a.1 * a.2.2 θ s * a.2.2 θ s).sum = 0) :
    (W.map fun a => a.1 * (N * a.2.1 θ s + s * a.2.2 θ s) * (N * a.2.1 θ s + s * a.2.2 θ s)).sum =
      N ^ 2 * (W.map fun a => a.1 * a.2.1 θ s * a.2.1 θ s).sum := by
  induction W with
  | nil => simp
  | cons a W ih =>
    simp only [List.map_cons, List.sum_cons] at h ⊢
    have ha := hW a List.mem_cons_self
    have hW' : ∀ b ∈ W, 0 ≤ b.1 := fun b hb => hW b (List.mem_cons_of_mem _ hb)
    have h1 : 0 ≤ a.1 * a.2.2 θ s * a.2.2 θ s := by
      simpa only [mul_assoc] using mul_nonneg ha (mul_self_nonneg (a.2.2 θ s))
    have h2 := level_sum_nonneg W hW' fun b => b.2.2 θ s
    have h3 : a.1 * a.2.2 θ s * a.2.2 θ s = 0 := by linarith
    have h4 : (W.map fun b => b.1 * b.2.2 θ s * b.2.2 θ s).sum = 0 := by linarith
    have h5 : a.1 * a.2.2 θ s = 0 := by
      have : (a.1 * a.2.2 θ s) * (a.1 * a.2.2 θ s) = 0 := by
        linear_combination a.1 * h3
      exact mul_self_eq_zero.1 this
    rw [ih hW' h4]
    linear_combination (2 * N * s * a.2.1 θ s + s ^ 2 * a.2.2 θ s) * h5

/-- **The level `1` after a first query is bounded by the start at the level `0`**: at the point
`(θ, s = n)`, if the kernel before the query has no level `1` there, then
`(n + 2) ^ 2` times the level `1` after the query is at most the level `0` before it. -/
theorem postS_one_le (n : ℕ) (cp cq : Θ → ℝ) (hcp : ∀ θ, cp θ * cp θ = 1)
    (hcq : ∀ θ, cq θ * cq θ = 1) {st : TStep Θ} (hV : st.Valid) (θ : Θ)
    (h1 : (preS (n + 2) st).getD 1 tzero θ θ (n : ℝ) (n : ℝ) = 0) :
    ((n : ℝ) + 2) ^ 2 * (postS (n + 2) cp cq st).getD 1 tzero θ θ (n : ℝ) (n : ℝ) ≤
      (preS (n + 2) st).getD 0 tzero θ θ (n : ℝ) (n : ℝ) := by
  obtain ⟨hN, hPp, hPq, hW⟩ := hV
  have n0 := getD_diag_nonneg _ hN 0 θ (n : ℝ)
  have p0 := getD_diag_nonneg _ hPp 0 θ (n : ℝ)
  have q0 := getD_diag_nonneg _ hPq 0 θ (n : ℝ)
  have n1 := getD_diag_nonneg _ hN 1 θ (n : ℝ)
  have p1 := getD_diag_nonneg _ hPp 1 θ (n : ℝ)
  have q1 := getD_diag_nonneg _ hPq 1 θ (n : ℝ)
  simp only [preS, addL_getD] at h1 ⊢
  simp only [postS, addL_getD, map_mulT_getD, hcp, hcq, one_mul]
  rcases hWs : st.W with _ | ⟨W0, Ws⟩
  · rw [hWs] at h1
    simp only [List.map_nil, preT, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
      tzero] at h1 ⊢
    nlinarith
  · rw [hWs] at h1
    have hW0 : ∀ a ∈ W0, 0 ≤ a.1 := hW W0 (by rw [hWs]; exact List.mem_cons_self)
    have hWs' : ∀ W ∈ Ws, ∀ a ∈ W, 0 ≤ a.1 :=
      fun W h => hW W (by rw [hWs]; exact List.mem_cons_of_mem _ h)
    have eN : n + 2 - 2 = n := Nat.add_sub_cancel n 2
    simp only [List.map_cons, preT, List.getD_cons_zero, List.getD_cons_succ, eN, swapT,
      List.map_map] at h1 ⊢
    rw [preT_getD_kappa] at h1 ⊢
    rw [if_pos rfl] at h1 ⊢
    rw [preT_swap_head]
    simp only [Function.comp_def, tzero, zero_add] at h1 ⊢
    have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast] at h1 ⊢
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hR := preT_diag_nonneg n tzero Ws (fun _ _ => by simp [tzero]) hWs' 0 θ (n : ℝ)
    have hv := level_sum_nonneg W0 hW0 fun a => a.2.2 θ (n : ℝ)
    have hu := level_sum_nonneg W0 hW0 fun a => a.2.1 θ (n : ℝ)
    generalize (preT n tzero Ws).getD 0 tzero θ θ (n : ℝ) (n : ℝ) = R at h1 hR ⊢
    generalize st.N.getD 1 tzero θ θ (n : ℝ) (n : ℝ) = N1 at h1 n1 ⊢
    generalize st.Pp.getD 1 tzero θ θ (n : ℝ) (n : ℝ) = P1 at h1 p1 ⊢
    generalize st.Pq.getD 1 tzero θ θ (n : ℝ) (n : ℝ) = Q1 at h1 q1 ⊢
    have hc : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
    have hv1 : 1 / ((n : ℝ) + 2) * (W0.map fun a => a.1 * a.2.2 θ (n : ℝ) * a.2.2 θ (n : ℝ)).sum =
        0 := by
      have := mul_nonneg hc hv
      linarith
    have hv0 : (W0.map fun a => a.1 * a.2.2 θ (n : ℝ) * a.2.2 θ (n : ℝ)).sum = 0 := by
      rcases mul_eq_zero.1 hv1 with h | h
      · exact absurd h (by positivity)
      · exact h
    have hz : N1 + P1 + Q1 + R = 0 := by linarith
    rw [sum_head_of_carry W0 hW0 θ (n : ℝ) ((n : ℝ) + 2) hv0]
    generalize (W0.map fun a => a.1 * a.2.1 θ (n : ℝ) * a.2.1 θ (n : ℝ)).sum = Su at hu ⊢
    have e1 : ((n : ℝ) + 2) ^ 2 * (N1 + (P1 + (Q1 + (1 / ((n : ℝ) + 2) * Su + R)))) =
        ((n : ℝ) + 2) ^ 2 * (N1 + P1 + Q1 + R) + ((n : ℝ) + 2) * Su := by
      field_simp
      ring
    have e2 : 1 / ((n : ℝ) + 2) * (((n : ℝ) + 2) ^ 2 * Su) = ((n : ℝ) + 2) * Su := by
      field_simp
    rw [e1, e2, hz]
    linarith

theorem cp3_mul_self (θ : Fin 3) : cp3 θ * cp3 θ = 1 := by
  unfold cp3
  split_ifs <;> norm_num

theorem cq3_mul_self (θ : Fin 3) : cq3 θ * cq3 θ = 1 := by
  unfold cq3
  split_ifs <;> norm_num

/-- **Law DIAG-OBS.** The hypotheses of `baseESDAll_diag` on the first query and the column are
unsatisfiable when the column is not empty: no first query of `ESD_{k+1}(m + 2)` leaves the
moved start `startE m a α'` at full scale on the level `1` above a decidable rest. The moved
certificate has to be scaled by a factor at most `1 / (m + 2) ^ 2`. -/
theorem diag_column_false (k m : ℕ) (hkm : k + 2 ≤ m) (a α α' : ℝ) (ha : 0 ≤ a) (hα1 : α ≤ 1)
    (st0 : TStep (Fin 3)) (hV0 : st0.Valid)
    (h0 : AgreeOn (m + 2) [startE (m + 2) a α] (preS (m + 2) st0))
    (G1 : List (TFun (Fin 3)))
    (h1 : AgreeOn (m + 2) (postS (m + 2) cp3 cq3 st0) (addL G1 [tzero, startE m a α']))
    (col : List (TStep (Fin 3))) (hlc : col.length = m - k - 1) (hVc : ∀ st ∈ col, st.Valid)
    (hCc : ChainOK (m + 2) cp3 cq3 G1 col) : False := by
  have hm2 : 2 ≤ m := (Nat.le_add_left 2 k).trans hkm
  have hA1 : Adm (m + 2 - 2 * 1) (m : ℝ) := by
    rw [show m + 2 - 2 * 1 = m from Nat.add_sub_cancel m 2]
    exact ⟨m, le_rfl, by ring⟩
  have hA0 : Adm (m + 2 - 2 * 0) (m : ℝ) := by
    rw [show m + 2 - 2 * 0 = m + 2 from rfl]
    exact ⟨m + 1, Nat.le_succ _, by push_cast; ring⟩
  have e0 := h0 0 0 0 m m hA0 hA0
  have e1 := h0 1 0 0 m m hA1 hA1
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, tzero] at e0 e1
  have hb := postS_one_le m cp3 cq3 cp3_mul_self cq3_mul_self hV0 0 e1.symm
  rw [← e0, h1 1 0 0 m m hA1 hA1, addL_getD] at hb
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hb
  obtain ⟨c0, rest, rfl⟩ : ∃ c0 rest, col = c0 :: rest := by
    cases col with
    | nil =>
      simp only [List.length_nil] at hlc
      omega
    | cons c0 rest => exact ⟨c0, rest, rfl⟩
  have g := preS_diag_nonneg (m + 2) (hVc c0 List.mem_cons_self) 1 0 (m : ℝ)
  rw [← hCc.1 1 0 0 m m hA1 hA1] at g
  simp only [startE] at hb
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hq : (1 - α') / (m : ℝ) ^ 2 * ((m : ℝ) * m) = 1 - α' := by
    field_simp
  rw [hq] at hb
  push_cast at hb
  have hr : (1 - α) / ((m : ℝ) + 2) ^ 2 * ((m : ℝ) * m) ≤ 1 - α := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  generalize G1.getD 1 tzero 0 0 (m : ℝ) (m : ℝ) = G at g hb
  generalize (1 - α) / ((m : ℝ) + 2) ^ 2 * ((m : ℝ) * m) = X at hr hb
  have hP : 0 < a + (m : ℝ) * m := by nlinarith
  nlinarith

end ExactGapFamilyTwo
