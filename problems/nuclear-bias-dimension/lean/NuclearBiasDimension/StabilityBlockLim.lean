import NuclearBiasDimension.StabilityBlock
import NuclearBiasDimension.StabilityRank

set_option autoImplicit false

/-!
# Convergence of the block system

Near `(1, 0, 0, 0)` every trajectory of the block system converges to a feasible point nearby.
-/

namespace NuclearBiasDimension

open Filter Topology Set

theorem tendsto_of_antitoneOn {F : ℝ → ℝ} (hF : AntitoneOn F (Ici 0)) {c : ℝ}
    (hc : ∀ t, 0 ≤ t → c ≤ F t) : ∃ l, Tendsto F atTop (𝓝 l) := by
  have h1 : Antitone fun t => F (max t 0) := fun s t hst =>
    hF (le_max_right s 0) (le_max_right t 0) (max_le_max_right 0 hst)
  have h2 : BddBelow (range fun t => F (max t 0)) := ⟨c, by
    rintro _ ⟨t, rfl⟩
    exact hc _ (le_max_right _ _)⟩
  refine ⟨_, (tendsto_atTop_ciInf h1 h2).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [max_eq_left ht]

/-- A function dominated on both sides by a decreasing nonnegative function converges. -/
theorem tendsto_of_dominated {z L : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (h1 : AntitoneOn (fun t => z t + C * L t) (Ici 0))
    (h2 : AntitoneOn (fun t => -z t + C * L t) (Ici 0)) (hL : ∀ t, 0 ≤ t → 0 ≤ L t) :
    ∃ l, Tendsto z atTop (𝓝 l) ∧ |l - z 0| ≤ C * L 0 := by
  have hz : ∀ t, 0 ≤ t → |z t - z 0| ≤ C * L 0 := fun t ht => by
    have h3 := h1 (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    have h4 := h2 (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    have h5 := mul_nonneg hC.le (hL t ht)
    simp only at h3 h4
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨l₁, hl₁⟩ := tendsto_of_antitoneOn h1 (c := z 0 - C * L 0) fun t ht => by
    have h3 := (abs_le.1 (hz t ht)).1
    have h5 := mul_nonneg hC.le (hL t ht)
    linarith
  obtain ⟨l₂, hl₂⟩ := tendsto_of_antitoneOn h2 (c := -z 0 - C * L 0) fun t ht => by
    have h3 := (abs_le.1 (hz t ht)).2
    have h5 := mul_nonneg hC.le (hL t ht)
    linarith
  have h3 : Tendsto z atTop (𝓝 ((l₁ - l₂) / 2)) := by
    refine ((hl₁.sub hl₂).div_const 2).congr fun t => ?_
    ring
  refine ⟨_, h3, le_of_tendsto (h3.sub_const (z 0)).abs ?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact hz t ht

section Block

variable {a b d w : ℝ → ℝ}

theorem lyap_nonneg {t : ℝ} (hd : 0 ≤ d t) (hw : 0 ≤ w t) : 0 ≤ lyap a b d w t := by
  have h1 := rhoF_nonneg (a := a) (b := b) (d := d) t
  have h2 := abs_nonneg (w t - d t)
  rw [lyap]
  linarith

/-- The trajectory stays in the small region. -/
theorem BlockFlow.region (h : BlockFlow a b d w) (h0 : lyap a b d w 0 ≤ 1 / 10000) :
    ∀ t, 0 ≤ t → d t + w t + rhoF a b d t ≤ 1 / 1536 := by
  have hb : ContinuousOn b (Ici 0) := fun t ht => (h.db t ht).continuousWithinAt
  have ha : ContinuousOn a (Ici 0) := fun t ht => (h.da t ht).continuousWithinAt
  have hd : ContinuousOn d (Ici 0) := fun t ht => (h.dd t ht).continuousWithinAt
  have hw : ContinuousOn w (Ici 0) := fun t ht => (h.dw t ht).continuousWithinAt
  have hc : ContinuousOn (fun t => d t + w t + rhoF a b d t) (Ici 0) := by
    unfold rhoF
    fun_prop
  have hle : ∀ t, 0 ≤ t → d t + w t + rhoF a b d t ≤ 6 * lyap a b d w t := fun t ht => by
    have h1 := rhoF_nonneg (a := a) (b := b) (d := d) t
    have h2 := abs_nonneg (w t - d t)
    have h3 := h.d_nonneg t ht
    have h4 := h.w_nonneg t ht
    rw [lyap]
    linarith
  have h1 := trap hc (κ := 6 * lyap a b d w 0) (ρ := 1 / 1536) (by linarith)
    (fun T hT hT' => ?_) (hle 0 le_rfl)
  · exact fun t ht => (h1 t ht).trans (by linarith)
  · have h2 := h.dissip (z := fun _ => 0) (z' := fun _ => 0) le_rfl hT hT'
      (fun x _ => hasDerivWithinAt_const _ _ _) (fun x hx => by
        have h3 := rhoF_nonneg (a := a) (b := b) (d := d) x
        have h4 := h.d_nonneg x hx.1
        have h5 := h.w_nonneg x hx.1
        positivity)
    have h3 := hle T hT
    linarith

/-- Functions that move slower than the dissipation are dominated. -/
theorem BlockFlow.dominated (h : BlockFlow a b d w) (h0 : lyap a b d w 0 ≤ 1 / 10000)
    {z z' : ℝ → ℝ} (hz : ∀ x, 0 ≤ x → HasDerivWithinAt z (z' x) (Ici 0) x)
    (hz' : ∀ x, 0 ≤ x → |z' x| ≤
      2000 * (|w x - d x| * (d x + w x) + rhoF a b d x / 200)) :
    ∃ l, Tendsto z atTop (𝓝 l) ∧ |l - z 0| ≤ 2000 * lyap a b d w 0 := by
  have hreg := h.region h0
  refine tendsto_of_dominated (by norm_num) (fun s hs t _ hst => ?_) (fun s hs t _ hst => ?_)
    fun t ht => lyap_nonneg (h.d_nonneg t ht) (h.w_nonneg t ht)
  · exact h.dissip hs hst (fun x hx => hreg x (le_trans hs hx.1))
      (fun x hx => hz x (le_trans hs hx.1))
      fun x hx => (le_abs_self _).trans (hz' x (le_trans hs hx.1))
  · exact h.dissip (z := fun x => -z x) hs hst (fun x hx => hreg x (le_trans hs hx.1))
      (fun x hx => (hz x (le_trans hs hx.1)).neg)
      fun x hx => (neg_le_abs _).trans (hz' x (le_trans hs hx.1))

/-- **Convergence near the degenerate point.** -/
theorem BlockFlow.converges (h : BlockFlow a b d w) (h0 : lyap a b d w 0 ≤ 1 / 10000) :
    ∃ la lb ld lw : ℝ, Tendsto a atTop (𝓝 la) ∧ Tendsto b atTop (𝓝 lb) ∧
      Tendsto d atTop (𝓝 ld) ∧ Tendsto w atTop (𝓝 lw) ∧ la + 3 * lb = 1 ∧ lb = ld ∧ lw = ld ∧
      |la - a 0| ≤ 2000 * lyap a b d w 0 ∧ |lb - b 0| ≤ 2000 * lyap a b d w 0 ∧
      |ld - d 0| ≤ 2000 * lyap a b d w 0 ∧ |lw - w 0| ≤ 2000 * lyap a b d w 0 := by
  have hreg := h.region h0
  have hb : ∀ x, 0 ≤ x → ∃ R S' : ℝ, 0 ≤ R ∧ R = rhoF a b d x ∧ S' = |w x - d x| * (d x + w x) ∧
      0 ≤ S' ∧
      |2 * ((1 - a x - 3 * b x) * a x +
        (3 * (1 - a x - 3 * b x) + (d x - b x)) / 2 * b x)| ≤ 2000 * (S' + R / 200) ∧
      |(1 - a x - 3 * b x) * b x + (3 * (1 - a x - 3 * b x) + (d x - b x)) / 2 * (a x + d x) +
        ((w x - d x) - (d x - b x)) * b x| ≤ 2000 * (S' + R / 200) ∧
      |2 * ((3 * (1 - a x - 3 * b x) + (d x - b x)) / 2 * b x +
        ((w x - d x) - (d x - b x)) * d x)| ≤ 2000 * (S' + R / 200) ∧
      |-2 * (w x - d x) * w x| ≤ 2000 * (S' + R / 200) := fun x hx => by
    have hs := h.small hx (hreg x hx)
    have hw0 := h.w_nonneg x hx
    have hd0 := h.d_nonneg x hx
    have hrw : |(w x - d x) * w x| ≤ |w x - d x| * (d x + w x) := by
      rw [abs_mul, abs_of_nonneg hw0]
      gcongr
      linarith
    refine ⟨_, _, hs.hρ0, rfl, rfl, by positivity, ?_⟩
    have hpb := mul_bounds hs.p_le hs.b_le'
    have hpp := mul_bounds hs.p_le hs.p_le'
    have hqb := mul_bounds hs.q_le hs.b_le'
    have hqd := mul_bounds hs.q_le hs.d_le
    have hmb := mul_bounds hs.m_le hs.b_le'
    have hmp := mul_bounds hs.m_le hs.p_le'
    have hmd := mul_bounds hs.m_le hs.d_le
    have hm := abs_le.1 hs.m_le
    have hp := abs_le.1 hs.p_le
    have hrd := hs.rd_le
    have hrq := hs.rq_le
    have hρ0 := hs.hρ0
    have hrw' := abs_le.1 hrw
    have hrS : 0 ≤ |w x - d x| * (d x + w x) := by positivity
    set p := 1 - a x - 3 * b x with hpdef
    set q := d x - b x with hqdef
    set r := w x - d x with hrdef
    set ρ := rhoF a b d x
    set M := (3 * p + q) / 2
    have ha : a x = 1 - p - 3 * b x := by rw [hpdef]; ring
    have e1 : 2 * (p * a x + M * b x) = 2 * p - 2 * (p * p) - 6 * (p * b x) + 2 * (M * b x) := by
      rw [ha]
      ring
    have e2 : p * b x + M * (a x + d x) + (r - q) * b x = p * b x + M - M * p - 3 * (M * b x) +
        M * d x + (r * d x - r * q) - q * b x := by
      rw [ha, hqdef]
      ring
    have e3 : 2 * (M * b x + (r - q) * d x) = 2 * (M * b x) + 2 * (r * d x) - 2 * (q * d x) := by
      ring
    have e4 : -2 * r * w x = -2 * (r * w x) := by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1, abs_le]
      constructor <;> linarith
    · rw [e2, abs_le]
      constructor <;> linarith
    · rw [e3, abs_le]
      constructor <;> linarith
    · rw [e4, abs_le]
      constructor <;> linarith
  obtain ⟨la, hla, ea⟩ := h.dominated h0 h.da fun x hx => by
    obtain ⟨R, S', -, rfl, rfl, -, e, -⟩ := hb x hx
    exact e
  obtain ⟨lb, hlb, eb⟩ := h.dominated h0 h.db fun x hx => by
    obtain ⟨R, S', -, rfl, rfl, -, -, e, -⟩ := hb x hx
    exact e
  obtain ⟨ld, hld, ed⟩ := h.dominated h0 h.dd fun x hx => by
    obtain ⟨R, S', -, rfl, rfl, -, -, -, e, -⟩ := hb x hx
    exact e
  obtain ⟨lw, hlw, ew⟩ := h.dominated h0 h.dw fun x hx => by
    obtain ⟨R, S', -, rfl, rfl, -, -, -, -, e⟩ := hb x hx
    exact e
  -- the dissipation tends to zero
  set R := √((1 - la - 3 * lb) ^ 2 + (ld - lb) ^ 2) with hR
  set δ := |lw - ld| * (ld + lw) + R / 200 with hδ
  have hlim : Tendsto (fun t => |w t - d t| * (d t + w t) + rhoF a b d t / 200) atTop (𝓝 δ) := by
    refine ((hlw.sub hld).abs.mul (hld.add hlw)).add (Tendsto.div_const ?_ 200)
    refine (Real.continuous_sqrt.tendsto _).comp ?_
    exact (((tendsto_const_nhds.sub hla).sub (hlb.const_mul 3)).pow 2).add ((hld.sub hlb).pow 2)
  have hd0 : 0 ≤ ld := ge_of_tendsto hld <| by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact h.d_nonneg t ht
  have hw0 : 0 ≤ lw := ge_of_tendsto hlw <| by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact h.w_nonneg t ht
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hp0 : 0 ≤ |lw - ld| * (ld + lw) := by positivity
  have hδ0 : δ ≤ 0 := by
    by_contra hcon
    have hpos : 0 < δ := not_le.1 hcon
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((hlim.eventually_const_lt (half_lt_self hpos)).and (eventually_ge_atTop 0))
    have hT0 := (hT T le_rfl).2
    have hΛ := lyap_nonneg (a := a) (b := b) (h.d_nonneg T hT0) (h.w_nonneg T hT0)
    set t := T + (2 * lyap a b d w T + 1) / δ with ht
    have hTt : T ≤ t := by
      rw [ht]
      have : 0 ≤ (2 * lyap a b d w T + 1) / δ := by positivity
      linarith
    have h1 := h.dissip (z := fun x => 1000 * δ * x) (z' := fun _ => 1000 * δ) hT0 hTt
      (fun x hx => hreg x (hT0.trans hx.1))
      (fun x _ => by simpa using ((hasDerivAt_id x).const_mul (1000 * δ)).hasDerivWithinAt)
      (fun x hx => by linarith [(hT x hx.1).1])
    have h2 := lyap_nonneg (a := a) (b := b) (h.d_nonneg t (hT0.trans hTt))
      (h.w_nonneg t (hT0.trans hTt))
    have h3 : δ * (t - T) = 2 * lyap a b d w T + 1 := by
      rw [ht, add_sub_cancel_left, mul_div_cancel₀ _ hpos.ne']
    nlinarith
  have hR1 : R = 0 := by linarith
  have hr1 : |lw - ld| * (ld + lw) = 0 := by linarith
  have hsq : (1 - la - 3 * lb) ^ 2 + (ld - lb) ^ 2 = 0 :=
    (Real.sqrt_eq_zero (by positivity)).1 hR1
  have hp1 : 1 - la - 3 * lb = 0 := by nlinarith [sq_nonneg (ld - lb)]
  have hq1 : ld - lb = 0 := by nlinarith [sq_nonneg (1 - la - 3 * lb)]
  have hw1 : lw = ld := by
    rcases mul_eq_zero.1 hr1 with h1 | h1
    · linarith [abs_eq_zero.1 h1]
    · linarith
  exact ⟨la, lb, ld, lw, hla, hlb, hld, hlw, by linarith, by linarith, hw1, ea, eb, ed, ew⟩

end Block

end NuclearBiasDimension
