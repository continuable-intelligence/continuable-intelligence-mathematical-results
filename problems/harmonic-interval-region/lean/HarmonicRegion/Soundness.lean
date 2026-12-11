import HarmonicRegion.Checker

set_option autoImplicit false

namespace HarmonicRegion

open GenContFract

/-- The complete quotients of a real number. -/
noncomputable def comp (s : ℝ) : ℕ → ℝ
  | 0 => s
  | n + 1 => (Int.fract (comp s n))⁻¹

theorem get_comp (s : ℝ) (n : ℕ) : ∀ m : ℕ, (∀ k ≤ m + n, Int.fract (comp s k) ≠ 0) →
    (GenContFract.of (comp s m)).s.get? n = some ⟨1, (⌊comp s (m + n + 1)⌋ : ℝ)⟩ := by
  induction n with
  | zero =>
    intro m h
    exact of_s_head (h m le_rfl)
  | succ n ih =>
    intro m h
    rw [of_s_succ]
    have h1 := ih (m + 1) fun k hk => h k (by omega)
    rw [show m + (n + 1) + 1 = m + 1 + n + 1 by ring]
    exact h1

/-- The numbers excluded by the certificate: fractions at the distance of a solution. -/
def Window (s : ℝ) (X Y : ℕ) : Prop :=
  2 * s - 4 * s / Y ≤ (Y : ℝ) ^ 2 * ((X : ℝ) / Y - s) ∧
    (Y : ℝ) ^ 2 * ((X : ℝ) / Y - s) ≤ 2 * s + 2 * s / Y

theorem window_pos {s : ℝ} {X Y : ℕ} (hs : 0 < s) (hY : 102 ≤ Y) (h : Window s X Y) :
    s ≤ (Y : ℝ) ^ 2 * ((X : ℝ) / Y - s) := by
  have hYR : (102 : ℝ) ≤ Y := by exact_mod_cast hY
  have h1 := h.1
  have h2 : 4 * s / Y ≤ s := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

theorem dens_le_of_window {s : ℝ} {X Y j : ℕ} (hs : 1 / 6 < s) (hY : 102 ≤ Y) (h : Window s X Y)
    (hj : (GenContFract.of s).convs j = (X : ℝ) / Y) : (GenContFract.of s).dens j ≤ 3 * Y := by
  have hYR : (102 : ℝ) ≤ Y := by exact_mod_cast hY
  have hY2 : (0 : ℝ) < (Y : ℝ) ^ 2 := by positivity
  have hw := window_pos (by linarith) hY h
  have hδ : 1 / (9 * (Y : ℝ) ^ 2) ≤ (X : ℝ) / Y - s := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hδ0 : 0 < 1 / (9 * (Y : ℝ) ^ 2) := by positivity
  have hle : 1 / (9 * (Y : ℝ) ^ 2) ≤ |s - (GenContFract.of s).convs j| := by
    rw [hj, abs_sub_comm]
    exact hδ.trans (le_abs_self _)
  have hnt : ¬ (GenContFract.of s).TerminatedAt j := fun ht => by
    rw [← of_correctness_of_terminatedAt ht, sub_self, abs_zero] at hle
    linarith
  have h1 := abs_sub_convs_le hnt
  have h3 : (GenContFract.of s).dens j ≤ (GenContFract.of s).dens (j + 1) := of_den_mono
  have hf : (Nat.fib (j + 1) : ℝ) ≤ (GenContFract.of s).dens j :=
    succ_nth_fib_le_of_nth_den (Or.inr fun ht => hnt (terminated_stable (Nat.sub_le j 1) ht))
  have hf1 : (1 : ℝ) ≤ Nat.fib (j + 1) := by exact_mod_cast Nat.fib_pos.2 (Nat.succ_pos j)
  have hB : 0 < (GenContFract.of s).dens j := by linarith
  have hBB : 0 < (GenContFract.of s).dens j * (GenContFract.of s).dens (j + 1) :=
    mul_pos hB (hB.trans_le h3)
  have h4 := hle.trans h1
  rw [div_le_div_iff₀ (by positivity) hBB] at h4
  have h5 : (GenContFract.of s).dens j ^ 2
      ≤ (GenContFract.of s).dens j * (GenContFract.of s).dens (j + 1) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left h3 hB.le
  refine le_of_sq_le_sq ?_ (by positivity)
  linarith [show (3 * (Y : ℝ)) ^ 2 = 9 * (Y : ℝ) ^ 2 by ring]

/-- The size test excludes every multiple of a convergent above the number. -/
theorem win_sound {s : ℝ} {L D q r X Y : ℕ} {p : ℤ} (hD : 0 < D)
    (hs1 : (L : ℝ) < s * D) (hs2 : s * D < L + 1) (hq : 1 ≤ q)
    (hr : (r : ℤ) = p * D - q * L) (hcop : IsCoprime p q) (hY : 102 ≤ Y)
    (hXY : (X : ℝ) / Y = (p : ℝ) / q) (hw : Window s X Y) (h : win L q r = true) : False := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hYR : (102 : ℝ) ≤ Y := by exact_mod_cast hY
  have hrR : (r : ℝ) = p * D - q * L := by exact_mod_cast hr
  -- the multiple
  have hmul : (X : ℤ) * q = p * Y := by
    rw [div_eq_div_iff (by linarith) (by linarith)] at hXY
    exact_mod_cast hXY
  obtain ⟨g, hg⟩ : ((q : ℕ) : ℤ) ∣ Y :=
    hcop.symm.dvd_of_dvd_mul_left ⟨X, by linear_combination -hmul⟩
  have hgpos : 0 < g := by
    by_contra hneg
    push Not at hneg
    have h1 : (q : ℤ) * g ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hneg
    omega
  have hXg : (X : ℤ) = p * g := by
    have : (X : ℤ) * q = p * g * q := by rw [hmul, hg]; ring
    exact mul_right_cancel₀ (by omega) this
  have hgR : (Y : ℝ) = q * g := by exact_mod_cast hg
  have hXR : (X : ℝ) = p * g := by exact_mod_cast hXg
  obtain ⟨G, rfl⟩ : ∃ G : ℕ, g = G := ⟨g.toNat, by omega⟩
  have hG1 : 1 ≤ G := by omega
  push_cast at hgR hXR
  -- the residual
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = p * D - q * (s * D) := ⟨_, rfl⟩
  have hy1 : y < r := by
    rw [hy, hrR]
    nlinarith
  have hy2 : (r : ℝ) - q < y := by
    rw [hy, hrR]
    nlinarith
  have hτ : (Y : ℝ) ^ 2 * ((X : ℝ) / Y - s) * D = (G : ℝ) ^ 2 * q * y := by
    have e : (Y : ℝ) ^ 2 * ((X : ℝ) / Y - s) = Y * (X - Y * s) := by field_simp
    rw [e, hgR, hXR, hy]
    ring
  -- the tests
  unfold win at h
  rw [force_eq, force_eq] at h
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = Nat.max 102 q := ⟨_, rfl⟩
  rw [← hm] at h
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = isq (L * (2 * m - 4) / (q * r * m)) 100 0 := ⟨_, rfl⟩
  rw [← hH] at h
  unfold winAt at h
  rw [Bool.and_eq_true] at h
  have t1 := Nat.le_of_ble_eq_true h.1
  have t2 := Nat.le_of_ble_eq_true h.2
  have hm102 : 102 ≤ m := by rw [hm]; exact le_max_left _ _
  have hmY : m ≤ Y := by
    rw [hm]
    refine max_le hY ?_
    have : (q : ℤ) ≤ Y := by
      rw [hg]
      have : (1 : ℤ) ≤ G := by exact_mod_cast hG1
      nlinarith
    exact_mod_cast this
  have hmR : (102 : ℝ) ≤ m := by exact_mod_cast hm102
  have hmYR : (m : ℝ) ≤ Y := by exact_mod_cast hmY
  have t1R : (H : ℝ) * H * (q * r * m) ≤ L * (2 * m - 4) := by
    have e : ((2 * m - 4 : ℕ) : ℝ) = 2 * m - 4 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [← e]
    exact_mod_cast t1
  have t2R : ((L : ℝ) + 1) * (2 * m + 2) + (H + 1) * (H + 1) * (q * q * m)
      ≤ (H + 1) * (H + 1) * (q * r * m) := by exact_mod_cast t2
  have hs0 : 0 < s := by
    by_contra hneg
    push Not at hneg
    have h1 := mul_nonpos_of_nonpos_of_nonneg hneg hDR.le
    have h2 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    linarith
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨w1, w2⟩ := hw
  have hdiv : s / Y ≤ s / m := div_le_div_of_nonneg_left hs0.le hm0 hmYR
  have e1 : 4 * s / (Y : ℝ) = 4 * (s / Y) := by ring
  have e2 : 2 * s / (Y : ℝ) = 2 * (s / Y) := by ring
  rw [e1] at w1
  rw [e2] at w2
  have hsm : s / m * m = s := by field_simp
  obtain ⟨τ, hτ'⟩ : ∃ τ : ℝ, τ = (Y : ℝ) ^ 2 * ((X : ℝ) / Y - s) := ⟨_, rfl⟩
  rw [← hτ'] at w1 w2 hτ
  have v1 : s * (2 * m - 4) ≤ τ * m := by
    have h1 : 2 * s - 4 * (s / m) ≤ τ := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hm0.le
    have h3 : (2 * s - 4 * (s / m)) * m = s * (2 * m - 4) := by linear_combination -4 * hsm
    linarith
  have v2 : τ * m ≤ s * (2 * m + 2) := by
    have h1 : τ ≤ 2 * s + 2 * (s / m) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hm0.le
    have h3 : (2 * s + 2 * (s / m)) * m = s * (2 * m + 2) := by linear_combination 2 * hsm
    linarith
  have v1D : s * D * (2 * m - 4) ≤ (G : ℝ) ^ 2 * q * y * m := by
    have := mul_le_mul_of_nonneg_right v1 hDR.le
    calc s * D * (2 * m - 4) = s * (2 * m - 4) * D := by ring
      _ ≤ τ * m * D := this
      _ = (G : ℝ) ^ 2 * q * y * m := by rw [← hτ]; ring
  have v2D : (G : ℝ) ^ 2 * q * y * m ≤ s * D * (2 * m + 2) := by
    have := mul_le_mul_of_nonneg_right v2 hDR.le
    calc (G : ℝ) ^ 2 * q * y * m = τ * m * D := by rw [← hτ]; ring
      _ ≤ s * (2 * m + 2) * D := this
      _ = s * D * (2 * m + 2) := by ring
  have hqm : (0 : ℝ) < q * m := mul_pos (by linarith) hm0
  rcases le_or_gt G H with hle | hgt
  · have hGH : (G : ℝ) ≤ H := by exact_mod_cast hle
    have hGH2 : (G : ℝ) ^ 2 ≤ H * H := by
      rw [← sq]
      gcongr
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have a1 : (G : ℝ) ^ 2 * q * y * m ≤ (G : ℝ) ^ 2 * (q * r * m) := by
      have : (G : ℝ) ^ 2 * (q * m) * y ≤ (G : ℝ) ^ 2 * (q * m) * r := by gcongr
      linarith
    have a2 : (G : ℝ) ^ 2 * (q * r * m) ≤ H * H * (q * r * m) := by gcongr
    have a3 : (L : ℝ) * (2 * m - 4) < s * D * (2 * m - 4) :=
      mul_lt_mul_of_pos_right hs1 (by linarith)
    linarith
  · have hGH : (H : ℝ) + 1 ≤ G := by exact_mod_cast hgt
    have hGH2 : ((H : ℝ) + 1) * (H + 1) ≤ (G : ℝ) ^ 2 := by
      rw [← sq]
      gcongr
    have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    have hGpos : (0 : ℝ) < (G : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ G := by exact_mod_cast hG1
      positivity
    have b0 : s * D * (2 * m + 2) < (L + 1) * (2 * m + 2) :=
      mul_lt_mul_of_pos_right hs2 (by linarith)
    have b1 : ((L : ℝ) + 1) * (2 * m + 2) ≤ (H + 1) * (H + 1) * (q * m * (r - q)) := by linarith
    have hrq : 0 < q * m * ((r : ℝ) - q) := by
      have h1 : 0 < ((L : ℝ) + 1) * (2 * m + 2) := by positivity
      by_contra hneg
      push Not at hneg
      have h2 : ((H : ℝ) + 1) * (H + 1) * (q * m * (r - q)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
      linarith
    have b2 : ((H : ℝ) + 1) * (H + 1) * (q * m * (r - q)) ≤ (G : ℝ) ^ 2 * (q * m * (r - q)) :=
      mul_le_mul_of_nonneg_right hGH2 hrq.le
    have b3 : (G : ℝ) ^ 2 * (q * m * (r - q)) ≤ (G : ℝ) ^ 2 * (q * m * y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy2.le hqm.le) hGpos.le
    have b4 : (G : ℝ) ^ 2 * (q * m * y) = (G : ℝ) ^ 2 * q * y * m := by ring
    linarith

/-- The relation between a state of the checker and the convergents. -/
structure State (s : ℝ) (L D i : ℕ) (up : Bool) (q r q' r' : ℕ) (p p' : ℤ) : Prop where
  /-- The previous pair. -/
  c0 : (GenContFract.of s).contsAux i = ⟨(p : ℝ), (q : ℝ)⟩
  /-- The current pair. -/
  c1 : (GenContFract.of s).contsAux (i + 1) = ⟨(p' : ℝ), (q' : ℝ)⟩
  /-- No complete quotient so far is an integer. -/
  fr : ∀ k < i + 1, Int.fract (comp s k) ≠ 0
  /-- The complete quotient relates the two residuals. -/
  rel : (q : ℝ) * s - p = -comp s (i + 1) * (q' * s - p')
  /-- The determinant. -/
  det : p * q' - p' * q = 1 ∨ p * q' - p' * q = -1
  /-- The current denominator is positive. -/
  pos : 1 ≤ q'
  /-- The residuals. -/
  res : bif up then (r : ℤ) = q * L - p * D ∧ (r' : ℤ) = p' * D - q' * L
    else (r : ℤ) = p * D - q * L ∧ (r' : ℤ) = q' * L - p' * D

theorem State.coprime {s : ℝ} {L D i : ℕ} {up : Bool} {q r q' r' : ℕ} {p p' : ℤ}
    (h : State s L D i up q r q' r' p p') : IsCoprime p' (q' : ℤ) := by
  rcases h.det with hd | hd
  · exact ⟨-q, p, by linear_combination hd⟩
  · exact ⟨q, -p, by linear_combination -hd⟩

theorem State.convs {s : ℝ} {L D i : ℕ} {up : Bool} {q r q' r' : ℕ} {p p' : ℤ}
    (h : State s L D i up q r q' r' p p') : (GenContFract.of s).convs i = (p' : ℝ) / q' := by
  rw [conv_eq_num_div_den, num_eq_conts_a, den_eq_conts_b, nth_cont_eq_succ_nth_contAux, h.c1]

theorem State.dens {s : ℝ} {L D i : ℕ} {up : Bool} {q r q' r' : ℕ} {p p' : ℤ}
    (h : State s L D i up q r q' r' p p') : (GenContFract.of s).dens i = q' := by
  rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, h.c1]

/-- One step of the checker. -/
theorem State.next {s : ℝ} {L D i : ℕ} {up : Bool} {q r q' r' : ℕ} {p p' : ℤ}
    (h : State s L D i up q r q' r' p p') (hs1 : (L : ℝ) < s * D) (hs2 : s * D < L + 1)
    (hD : 0 < D) (ha : 1 ≤ r / r')
    (htest : (bif up then Nat.ble (r + q + (r / r' + 1) * q') ((r / r' + 1) * r')
      else Nat.ble (r / r' * (r' + q') + q) r) = true) :
    State s L D (i + 1) (!up) q' r' (r / r' * q' + q) (r % r') p' ((r / r' : ℕ) * p' + p) := by
  have hq'R : (1 : ℝ) ≤ q' := by exact_mod_cast h.pos
  have hqR : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hmod := Nat.div_add_mod r r'
  obtain ⟨a, haeq⟩ : ∃ a : ℕ, a = r / r' := ⟨_, rfl⟩
  rw [← haeq] at ha htest hmod ⊢
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = comp s (i + 1) := ⟨_, rfl⟩
  have hrel := h.rel
  rw [← hξ] at hrel
  have hmodZ : (r' : ℤ) * a + (r % r' : ℕ) = r := by exact_mod_cast hmod
  -- the floor of the complete quotient
  have hfloor : (a : ℝ) < ξ ∧ ξ < a + 1 := by
    have hres := h.res
    cases up with
    | true =>
      simp only [cond_true] at hres htest
      have t := Nat.le_of_ble_eq_true htest
      obtain ⟨e1, e2⟩ := hres
      have e1R : (r : ℝ) = q * L - p * D := by exact_mod_cast e1
      have e2R : (r' : ℝ) = p' * D - q' * L := by exact_mod_cast e2
      have tR : (r : ℝ) + q + (a + 1) * q' ≤ (a + 1) * r' := by exact_mod_cast t
      have hle : (r' : ℝ) * a ≤ r := by exact_mod_cast hmod ▸ Nat.le_add_right _ _
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (q * s - p) * D := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (p' - q' * s) * D := ⟨_, rfl⟩
      have hxy : x = ξ * y := by rw [hx, hy, hrel]; ring
      have x1 : (r : ℝ) ≤ x := by
        rw [hx, e1R]
        nlinarith
      have x2 : x ≤ r + q := by
        rw [hx, e1R]
        nlinarith
      have y1 : y < r' := by
        rw [hy, e2R]
        nlinarith
      have y2 : (r' : ℝ) - q' < y := by
        rw [hy, e2R]
        nlinarith
      have hy0 : 0 < y := by
        have h1 : 0 ≤ (a + 1) * ((r' : ℝ) - q') := by
          have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          linarith
        have h2 : 0 ≤ (r' : ℝ) - q' := by
          by_contra hneg
          push Not at hneg
          have := mul_neg_of_pos_of_neg (by linarith : (0 : ℝ) < a + 1) hneg
          linarith
        linarith
      constructor
      · refine lt_of_mul_lt_mul_right ?_ hy0.le
        have : (a : ℝ) * y < a * r' := mul_lt_mul_of_pos_left y1 (by linarith)
        linarith
      · refine lt_of_mul_lt_mul_right ?_ hy0.le
        have : ((a : ℝ) + 1) * (r' - q') < (a + 1) * y :=
          mul_lt_mul_of_pos_left y2 (by linarith)
        linarith
    | false =>
      simp only [cond_false] at hres htest
      have t := Nat.le_of_ble_eq_true htest
      obtain ⟨e1, e2⟩ := hres
      have e1R : (r : ℝ) = p * D - q * L := by exact_mod_cast e1
      have e2R : (r' : ℝ) = q' * L - p' * D := by exact_mod_cast e2
      have tR : (a : ℝ) * (r' + q') + q ≤ r := by exact_mod_cast t
      have hr'pos : 0 < r' := by
        rcases Nat.eq_zero_or_pos r' with h0 | h0
        · rw [h0, Nat.div_zero] at haeq
          omega
        · exact h0
      have hlt : r < r' * (a + 1) := by
        have := Nat.mod_lt r hr'pos
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hltR : (r : ℝ) < r' * (a + 1) := by exact_mod_cast hlt
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (p - q * s) * D := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (q' * s - p') * D := ⟨_, rfl⟩
      have hxy : x = ξ * y := by
        rw [hx, hy]
        linear_combination -(D : ℝ) * hrel
      have x1 : (r : ℝ) - q ≤ x := by
        rw [hx, e1R]
        nlinarith
      have x2 : x ≤ r := by
        rw [hx, e1R]
        nlinarith
      have y1 : (r' : ℝ) < y := by
        rw [hy, e2R]
        nlinarith
      have y2 : y < r' + q' := by
        rw [hy, e2R]
        nlinarith
      have hy0 : 0 < y := lt_of_le_of_lt (Nat.cast_nonneg r') y1
      constructor
      · refine lt_of_mul_lt_mul_right ?_ hy0.le
        have : (a : ℝ) * y < a * (r' + q') := mul_lt_mul_of_pos_left y2 (by linarith)
        linarith
      · refine lt_of_mul_lt_mul_right ?_ hy0.le
        have : ((a : ℝ) + 1) * r' < (a + 1) * y := mul_lt_mul_of_pos_left y1 (by linarith)
        linarith
  have hfl : ⌊ξ⌋ = (a : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨hfloor.1.le, hfloor.2⟩
  have hfr : Int.fract ξ = ξ - a := by
    rw [Int.fract, hfl]
    push_cast
    rfl
  have hfr0 : Int.fract ξ ≠ 0 := by
    rw [hfr]
    linarith [hfloor.1]
  have hget : (GenContFract.of s).s.get? i = some ⟨1, (a : ℝ)⟩ := by
    have h1 := get_comp s i 0 fun k hk => h.fr k (by omega)
    rw [Nat.zero_add, ← hξ, hfl] at h1
    push_cast at h1
    exact h1
  have hnext : comp s (i + 1 + 1) * (ξ - a) = 1 := by
    change (Int.fract (comp s (i + 1)))⁻¹ * (ξ - a) = 1
    rw [← hξ, ← hfr]
    exact inv_mul_cancel₀ hfr0
  refine ⟨h.c1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contsAux_recurrence hget h.c0 h.c1]
    push_cast
    congr 1 <;> ring
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | hk'
    · exact h.fr k hk'
    · rw [hk', ← hξ]
      exact hfr0
  · push_cast
    linear_combination (-(q' : ℝ) * s + p') * hnext + comp s (i + 1 + 1) * hrel
  · push_cast
    rcases h.det with hd | hd
    · right
      linear_combination -hd
    · left
      linear_combination -hd
  · have : 1 * 1 ≤ a * q' := Nat.mul_le_mul ha h.pos
    omega
  · have hres := h.res
    cases up with
    | true =>
      simp only [cond_true, Bool.not_true, cond_false] at hres ⊢
      refine ⟨hres.2, ?_⟩
      push_cast at hmodZ ⊢
      linear_combination hmodZ + hres.1 - (a : ℤ) * hres.2
    | false =>
      simp only [cond_false, Bool.not_false, cond_true] at hres ⊢
      refine ⟨hres.2, ?_⟩
      push_cast at hmodZ ⊢
      linear_combination hmodZ + hres.1 - (a : ℤ) * hres.2

theorem chk_succ (L Q f : ℕ) (up : Bool) (q r q' r' : ℕ) : chk L Q (f + 1) up q r q' r' =
    bif Nat.ble Q q' then true else
      force (r / r') fun a => force (a * q' + q) fun q'' => force (r % r') fun r'' =>
        Nat.ble 1 a && (bif up then
          win L q' r' && Nat.ble (r + q + (a + 1) * q') ((a + 1) * r')
        else Nat.ble (a * (r' + q') + q) r) && chk L Q f (!up) q' r' q'' r'' := rfl

/-- The checker is sound. -/
theorem chk_sound {s : ℝ} {L D Q : ℕ} (hs : 1 / 6 < s) (hD : 0 < D) (hs1 : (L : ℝ) < s * D)
    (hs2 : s * D < L + 1) (f : ℕ) : ∀ (i : ℕ) (up : Bool) (q r q' r' : ℕ) (p p' : ℤ),
    State s L D i up q r q' r' p p' → chk L Q f up q r q' r' = true →
    ∀ j X Y : ℕ, i ≤ j → 102 ≤ Y → 3 * Y < Q → Window s X Y →
      (GenContFract.of s).convs j = (X : ℝ) / Y → False := by
  induction f with
  | zero => intro i up q r q' r' p p' _ h; exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro i up q r q' r' p p' hst h j X Y hij hY hYQ hw hj
    rw [chk_succ, force_eq, force_eq, force_eq] at h
    rcases hb : Nat.ble Q q' with _ | _
    · rw [hb, cond_false, Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have ha := Nat.le_of_ble_eq_true h1
      have htest : (bif up then Nat.ble (r + q + (r / r' + 1) * q') ((r / r' + 1) * r')
          else Nat.ble (r / r' * (r' + q') + q) r) = true := by
        cases up with
        | true =>
          rw [cond_true, Bool.and_eq_true] at h2
          exact h2.2
        | false => exact h2
      have hnext := hst.next hs1 hs2 hD ha htest
      rcases Nat.eq_or_lt_of_le hij with heq | hlt
      · subst heq
        rw [hst.convs] at hj
        cases up with
        | true =>
          rw [cond_true, Bool.and_eq_true] at h2
          have hres := hst.res
          simp only [cond_true] at hres
          exact win_sound hD hs1 hs2 hst.pos hres.2 hst.coprime hY hj.symm hw h2.1
        | false =>
          have hres := hst.res
          simp only [cond_false] at hres
          have hwp := window_pos (by linarith) hY hw
          have hYR : (102 : ℝ) ≤ Y := by exact_mod_cast hY
          have hq'R : (1 : ℝ) ≤ q' := by exact_mod_cast hst.pos
          have hDR : (0 : ℝ) < D := by exact_mod_cast hD
          have e2R : (r' : ℝ) = q' * L - p' * D := by exact_mod_cast hres.2
          have hr0 : (0 : ℝ) ≤ r' := Nat.cast_nonneg r'
          have h4 : (p' : ℝ) / q' ≤ s := by
            rw [div_le_iff₀ (by linarith)]
            refine le_of_mul_le_mul_right ?_ hDR
            nlinarith
          rw [← hj] at hwp
          have h5 : (Y : ℝ) ^ 2 * ((p' : ℝ) / q' - s) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          linarith
      · exact ih (i + 1) (!up) q' r' _ _ p' _ hnext h3 j X Y hlt hY hYQ hw hj
    · have hQ := Nat.le_of_ble_eq_true hb
      have h1 := dens_le_of_window hs hY hw hj
      have hmono : Monotone (GenContFract.of s).dens :=
        monotone_nat_of_le_succ fun _ => of_den_mono
      have h2 := hmono hij
      rw [hst.dens] at h2
      have h3 : (Q : ℝ) ≤ q' := by exact_mod_cast hQ
      have h4 : (3 : ℝ) * Y < Q := by exact_mod_cast hYQ
      linarith

/-- The certificate excludes all fractions at the distance of a solution. -/
theorem cert_sound {T Q f : ℕ} (hc : cert T Q f = true) {j X Y : ℕ} (hY : 102 ≤ Y)
    (hYQ : 3 * Y < Q) (hw : Window (Real.sinh 1 / 6) X Y)
    (hj : (GenContFract.of (Real.sinh 1 / 6)).convs j = (X : ℝ) / Y) : False := by
  unfold cert at hc
  rw [force_eq, force_eq, force_eq] at hc
  obtain ⟨b1, b2⟩ := sinh_bounds T
  obtain ⟨c1, c2⟩ := sinh_bounds 0
  simp only [serL, serD, Nat.cast_one, mul_one] at c1 c2
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sinh 1 / 6 := ⟨_, rfl⟩
  rw [← hs] at hw hj
  have hs6 : 1 / 6 < s := by rw [hs]; linarith
  have hs1 : s < 1 := by rw [hs]; linarith
  have e : s * ((6 * serD T : ℕ) : ℝ) = Real.sinh 1 * serD T := by
    rw [hs]
    push_cast
    ring
  have hfr : Int.fract s = s := Int.fract_eq_self.2 ⟨by linarith, hs1⟩
  have hfl : ⌊s⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith, hs1⟩
  have hst : State s (serL T) (6 * serD T) 0 false 0 (6 * serD T) 1 (serL T) 1 0 := by
    refine ⟨?_, ?_, ?_, ?_, by norm_num, le_rfl, ?_⟩
    · rw [zeroth_contAux_eq_one_zero]
      simp
    · rw [first_contAux_eq_h_one, of_h_eq_floor, hfl]
      simp
    · intro k hk
      have : k = 0 := by omega
      subst this
      change Int.fract s ≠ 0
      rw [hfr]
      linarith
    · change ((0 : ℕ) : ℝ) * s - ((1 : ℤ) : ℝ)
        = -(Int.fract s)⁻¹ * (((1 : ℕ) : ℝ) * s - ((0 : ℤ) : ℝ))
      rw [hfr]
      have : s ≠ 0 := by linarith
      push_cast
      field_simp
      ring
    · simp
  exact chk_sound hs6 (Nat.mul_pos (by norm_num) (serD_pos T)) (by rw [e]; exact b1)
    (by rw [e]; exact b2) f 0 false _ _ _ _ _ _ hst hc j X Y (Nat.zero_le j) hY hYQ hw hj

end HarmonicRegion
