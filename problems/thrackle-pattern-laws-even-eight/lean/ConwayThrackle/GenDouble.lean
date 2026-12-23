import ConwayThrackle.GenTwoReg

set_option autoImplicit false

/-!
# Conway doubling of an odd cycle on patterns

Conway's doubling (Fulek-Pach, Section 2, Lemma 5) replaces an odd cycle `C = v⁰ … v^{k-1}` of a
thrackle by the cycle `C'` of length `2k` that runs twice along `C`: every vertex `vⁱ` is split into
`vⁱ₁, vⁱ₂`, and every edge `eᵢ = vⁱ v^{i+1}` into the copies `eᵢ¹ = vⁱ₁ v^{i+1}₂`, `eᵢ² = vⁱ₂
v^{i+1}₁`. Here the doubling is written on abstract patterns of the cycle
(`ConwayThrackle.RankParity.Pattern`).

**Positions.** The edge `s` of `C_{2k}` (`s : Fin (2k)`, from the vertex `s` to `s + 1`) is the copy
`eᵢ^a` with `i = s mod k` (`proj s`) and `a = 1` for even `s`, `a = 2` for odd `s`. The twin of `s`
is `s + k`, the copy `e_{i-1}^a` is `s + k - 1`, and `e_{i+1}^a` is `s + k + 1` (`sh`).

**The local model**. The copies at `vⁱ₁` cross the copies at `vⁱ₂` in a small disc around `vⁱ`: the
edges at `vⁱ₁` leave as a ribbon that turns once clockwise around `vⁱ₂` and crosses every edge at
`vⁱ₂`, except that `e_{i-1}²` stops before `e_{i-1}¹`. The two copies of an edge are parallel
outside these discs. Read off:

* the order `<'ₛ` along `s` is: the twin `s + k`, then `s + k - 1`, then the *middle*: the copies of
  the edges of `I(eᵢ)` in the order `<_{eᵢ}`, the two copies of one edge `eⱼ` consecutive, `eⱼ¹`
  first iff `sgn(eᵢ, eⱼ) = +1` (`first`), and last `s + k + 1` (`blk`, `inner`, `dlt`);
* `sgn'(s, s + k) = sgn'(s, s + k + 1) = +1` and `sgn'(s, s + k - 1) = -1` for even `s`, the
  opposite values for odd `s`; on middle pairs `sgn'(eᵢ^a, eⱼ^b) = sgn(eᵢ, eⱼ)` (`dsgn`).

`dbl` is this pattern on `C_{2k}`, for every odd `k ≥ 3` and every pattern on `C_k`.
-/

namespace ConwayThrackle.Double

open ConwayThrackle.RankParity

/-! ## Positions on the doubled cycle -/

/-- The shift `s ↦ s + m (mod n)`. -/
def sh {n : ℕ} (m : ℕ) (s : Fin n) : Fin n :=
  ⟨(s.val + m) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩

variable {k : ℕ}

/-- The projection `C_{2k} → C_k`, `s ↦ s mod k` (the copy `eᵢ^a` goes to `eᵢ`). -/
def proj (s : Fin (2 * k)) : Fin k :=
  ⟨s.val % k, Nat.mod_lt _ (by have := s.isLt; omega)⟩

theorem sh_val {n : ℕ} {m : ℕ} (hm : m ≤ n) (s : Fin n) :
    (sh m s).val = if s.val + m < n then s.val + m else s.val + m - n := by
  have := s.isLt
  change (s.val + m) % n = _
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem proj_val (s : Fin (2 * k)) : (proj s).val = if s.val < k then s.val else s.val - k := by
  have := s.isLt
  change s.val % k = _
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem eq_sh_iff {n m : ℕ} (hm : m ≤ n) (s t : Fin n) :
    t = sh m s ↔ t.val = s.val + m ∨ t.val + n = s.val + m := by
  rw [Fin.ext_iff, sh_val hm]
  have := t.isLt
  have := s.isLt
  split_ifs <;> constructor <;> intro <;> omega

theorem proj_eq_iff (t u : Fin (2 * k)) :
    proj t = proj u ↔ t.val = u.val ∨ t.val = u.val + k ∨ u.val = t.val + k := by
  rw [Fin.ext_iff, proj_val, proj_val]
  have := t.isLt
  have := u.isLt
  split_ifs <;> constructor <;> intro <;> omega

/-- Independence on `Cₙ` in values. -/
theorem indep_val {n : ℕ} (e f : Fin n) :
    Indep e f ↔ e.val ≠ f.val ∧ e.val + 1 ≠ f.val ∧ f.val + 1 ≠ e.val ∧
      ¬ (e.val + 1 = n ∧ f.val = 0) ∧ ¬ (f.val + 1 = n ∧ e.val = 0) := by
  have := e.isLt
  have := f.isLt
  unfold Indep tl hd
  simp only [ne_eq, Fin.ext_iff, nxt_val]
  split_ifs <;> constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (try simp only [not_false_eq_true, not_true_eq_false, not_and] at *) <;> omega

/-- A middle pair: the projections are independent on `C_k`. -/
theorem indep_proj_iff (hk : 3 ≤ k) (s t : Fin (2 * k)) :
    Indep (proj s) (proj t) ↔
      Indep s t ∧ t ≠ sh k s ∧ t ≠ sh (k - 1) s ∧ t ≠ sh (k + 1) s := by
  have := s.isLt
  have := t.isLt
  simp only [indep_val, ne_eq, eq_sh_iff (show k ≤ 2 * k by omega),
    eq_sh_iff (show k - 1 ≤ 2 * k by omega), eq_sh_iff (show k + 1 ≤ 2 * k by omega), proj_val]
  split_ifs <;> constructor <;> intro <;> omega

/-- Two different edges with the same projection are twins. -/
theorem eq_twin_of_proj (t u : Fin (2 * k)) (h : proj t = proj u) (hne : t ≠ u) :
    u = sh k t := by
  rw [proj_eq_iff] at h
  rw [eq_sh_iff (by omega)]
  have := t.isLt
  have := u.isLt
  have : t.val ≠ u.val := fun h' => hne (Fin.ext h')
  omega

/-- For odd `k` the twin of an edge has the other parity. -/
theorem twin_parity (hodd : k % 2 = 1) (t : Fin (2 * k)) :
    (sh k t).val % 2 ≠ t.val % 2 := by
  rw [sh_val (by omega)]
  have := t.isLt
  split_ifs <;> omega

theorem twin_symm (s t : Fin (2 * k)) (h : t = sh k s) : s = sh k t := by
  have e1 := eq_sh_iff (show k ≤ 2 * k by omega) s t
  have e2 := eq_sh_iff (show k ≤ 2 * k by omega) t s
  have := s.isLt
  have := t.isLt
  rw [e1] at h
  rw [e2]
  omega

theorem pre_iff_post (s t : Fin (2 * k)) : t = sh (k - 1) s ↔ s = sh (k + 1) t := by
  have e1 := eq_sh_iff (show k - 1 ≤ 2 * k by omega) s t
  have e2 := eq_sh_iff (show k + 1 ≤ 2 * k by omega) t s
  have := s.isLt
  have := t.isLt
  rw [e1, e2]
  omega

/-! ## The doubled pattern -/

/-- The sign of the doubled pattern (`sgn'`). -/
def dsgn (P : Pattern k) (s t : Fin (2 * k)) : ℤ :=
  if t = sh k s then (if s.val % 2 = 0 then 1 else -1)
  else if t = sh (k - 1) s then (if s.val % 2 = 0 then -1 else 1)
  else if t = sh (k + 1) s then (if s.val % 2 = 0 then 1 else -1)
  else P.sgn (proj s) (proj t)

/-- The block of `t` in the order along `s`: the twin `s + k` (0), `s + k - 1` (1), the middle (2),
`s + k + 1` (3). -/
def blk (s t : Fin (2 * k)) : ℕ :=
  if t = sh k s then 0 else if t = sh (k - 1) s then 1 else if t = sh (k + 1) s then 3 else 2

/-- Of the two copies of an edge in the middle of the order along `s`, `t` comes first iff
(`t` is the copy `·¹`, i.e. `t` even) ⟺ `sgn(proj s, proj t) = +1`. -/
def first (P : Pattern k) (s t : Fin (2 * k)) : Bool :=
  decide (t.val % 2 = 0) == decide (P.sgn (proj s) (proj t) = 1)

/-- The order of two middle elements `t, u` along `s`. -/
def inner (P : Pattern k) (s t u : Fin (2 * k)) : Bool :=
  if proj t = proj u then first P s t && !first P s u else P.lt (proj s) (proj t) (proj u)

/-- The order `<'ₛ` of the doubled pattern. -/
def dlt (P : Pattern k) (s t u : Fin (2 * k)) : Bool :=
  decide (Indep s t) && decide (Indep s u) &&
    (decide (blk s t < blk s u) || (decide (blk s t = 2) && decide (blk s u = 2) && inner P s t u))

theorem blk_two_iff (s t : Fin (2 * k)) :
    blk s t = 2 ↔ t ≠ sh k s ∧ t ≠ sh (k - 1) s ∧ t ≠ sh (k + 1) s := by
  unfold blk
  split_ifs <;> simp_all

theorem eq_of_blk (s t u : Fin (2 * k)) (h : blk s t = blk s u) (h2 : blk s t ≠ 2) : t = u := by
  unfold blk at h h2
  split_ifs at h h2 <;> omega

theorem first_twin (P : Pattern k) (hodd : k % 2 = 1) (s t : Fin (2 * k)) :
    first P s (sh k t) = !first P s t := by
  have hp := twin_parity hodd t
  have hpr : proj (sh k t) = proj t := by
    rw [proj_eq_iff]
    have := (eq_sh_iff (m := k) (by omega) t (sh k t)).mp rfl
    omega
  unfold first
  rw [hpr]
  have h2 : decide ((sh k t).val % 2 = 0) = !decide (t.val % 2 = 0) := by
    have h3 := Nat.mod_two_eq_zero_or_one (sh k t).val
    have h4 := Nat.mod_two_eq_zero_or_one t.val
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> simp_all
  rw [h2]
  cases decide (t.val % 2 = 0) <;> cases decide (P.sgn (proj s) (proj t) = 1) <;> rfl

theorem inner_irrefl (P : Pattern k) (s t : Fin (2 * k)) : inner P s t t = false := by
  unfold inner
  rw [if_pos rfl]
  cases first P s t <;> rfl

theorem inner_trans (P : Pattern k) (s t u v : Fin (2 * k)) (h1 : inner P s t u = true)
    (h2 : inner P s u v = true) : inner P s t v = true := by
  unfold inner at h1 h2 ⊢
  by_cases htu : proj t = proj u <;> by_cases huv : proj u = proj v
  · rw [if_pos htu] at h1
    rw [if_pos huv] at h2
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h1 h2
    rw [h1.2] at h2
    exact absurd h2.1 Bool.false_ne_true
  · rw [if_pos htu] at h1
    rw [if_neg huv] at h2
    rw [if_neg (by rw [htu]; exact huv), htu]
    exact h2
  · rw [if_neg htu] at h1
    rw [if_pos huv] at h2
    rw [if_neg (by rw [← huv]; exact htu), ← huv]
    exact h1
  · rw [if_neg htu] at h1
    rw [if_neg huv] at h2
    by_cases htv : proj t = proj v
    · rw [htv] at h1
      have := P.lt_trans _ _ _ _ h2 h1
      rw [P.lt_irrefl] at this
      exact absurd this Bool.false_ne_true
    · rw [if_neg htv]
      exact P.lt_trans _ _ _ _ h1 h2

theorem dlt_true_iff (P : Pattern k) (s t u : Fin (2 * k)) :
    dlt P s t u = true ↔ Indep s t ∧ Indep s u ∧
      (blk s t < blk s u ∨ (blk s t = 2 ∧ blk s u = 2 ∧ inner P s t u = true)) := by
  unfold dlt
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]

/-- **Conway's doubling of a pattern on the odd cycle `C_k`**: a pattern on `C_{2k}`. -/
def dbl (hk : 3 ≤ k) (hodd : k % 2 = 1) (P : Pattern k) : Pattern (2 * k) where
  sgn := dsgn P
  lt := dlt P
  sgn_unit s t h := by
    unfold dsgn
    by_cases h1 : t = sh k s
    · rw [if_pos h1]; split_ifs <;> simp
    rw [if_neg h1]
    by_cases h2 : t = sh (k - 1) s
    · rw [if_pos h2]; split_ifs <;> simp
    rw [if_neg h2]
    by_cases h3 : t = sh (k + 1) s
    · rw [if_pos h3]; split_ifs <;> simp
    rw [if_neg h3]
    exact P.sgn_unit _ _ ((indep_proj_iff hk s t).mpr ⟨h, h1, h2, h3⟩)
  sgn_anti s t h := by
    have hs := s.isLt
    have ht := t.isLt
    have e1 := eq_sh_iff (show k ≤ 2 * k by omega) s t
    have e2 := eq_sh_iff (show k - 1 ≤ 2 * k by omega) s t
    have e3 := eq_sh_iff (show k + 1 ≤ 2 * k by omega) s t
    have f1 := eq_sh_iff (show k ≤ 2 * k by omega) t s
    have f2 := eq_sh_iff (show k - 1 ≤ 2 * k by omega) t s
    have f3 := eq_sh_iff (show k + 1 ≤ 2 * k by omega) t s
    unfold dsgn
    by_cases h1 : t = sh k s
    · have g1 : s = sh k t := twin_symm s t h1
      rw [if_pos h1, if_pos g1]
      split_ifs <;> first | rfl | omega
    by_cases h2 : t = sh (k - 1) s
    · have g1 : s ≠ sh k t := fun g => h1 (twin_symm t s g)
      have g2 : s ≠ sh (k - 1) t := by omega
      have g3 : s = sh (k + 1) t := (pre_iff_post s t).mp h2
      rw [if_neg h1, if_pos h2, if_neg g1, if_neg g2, if_pos g3]
      split_ifs <;> first | rfl | omega
    by_cases h3 : t = sh (k + 1) s
    · have g1 : s ≠ sh k t := fun g => h1 (twin_symm t s g)
      have g2 : s = sh (k - 1) t := (pre_iff_post t s).mpr h3
      rw [if_neg h1, if_neg h2, if_pos h3, if_neg g1, if_pos g2]
      split_ifs <;> first | rfl | omega
    have g1 : s ≠ sh k t := fun g => h1 (twin_symm t s g)
    have g2 : s ≠ sh (k - 1) t := fun g => h3 ((pre_iff_post t s).mp g)
    have g3 : s ≠ sh (k + 1) t := fun g => h2 ((pre_iff_post s t).mpr g)
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg g1, if_neg g2, if_neg g3]
    exact P.sgn_anti _ _ ((indep_proj_iff hk s t).mpr ⟨h, h1, h2, h3⟩)
  lt_dom s t u h := by
    rw [dlt_true_iff] at h
    exact ⟨h.1, h.2.1⟩
  lt_irrefl s t := by
    unfold dlt
    rw [inner_irrefl]
    simp
  lt_trans s t u v h1 h2 := by
    rw [dlt_true_iff] at h1 h2 ⊢
    refine ⟨h1.1, h2.2.1, ?_⟩
    rcases h1.2.2 with a | ⟨a1, a2, a3⟩ <;> rcases h2.2.2 with b | ⟨b1, b2, b3⟩
    · exact Or.inl (lt_trans a b)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨a1, b2, inner_trans P s t u v a3 b3⟩
  lt_total s t u ht hu htu := by
    rw [dlt_true_iff, dlt_true_iff]
    rcases Nat.lt_trichotomy (blk s t) (blk s u) with h | h | h
    · exact Or.inl ⟨ht, hu, Or.inl h⟩
    · -- the same block: only the middle has more than one element
      have hmid : blk s t = 2 := by
        by_contra h2
        exact htu (eq_of_blk s t u h h2)
      have hmid' : blk s u = 2 := h ▸ hmid
      by_cases hp : proj t = proj u
      · have htw := eq_twin_of_proj t u hp htu
        have hf := first_twin P hodd s t
        rw [← htw] at hf
        unfold inner
        rw [if_pos hp, if_pos hp.symm, hf]
        cases first P s t
        · exact Or.inr ⟨hu, ht, Or.inr ⟨hmid', hmid, rfl⟩⟩
        · exact Or.inl ⟨ht, hu, Or.inr ⟨hmid, hmid', rfl⟩⟩
      · have it := (indep_proj_iff hk s t).mpr ⟨ht, (blk_two_iff s t).mp hmid⟩
        have iu := (indep_proj_iff hk s u).mpr ⟨hu, (blk_two_iff s u).mp hmid'⟩
        unfold inner
        rw [if_neg hp, if_neg (Ne.symm hp)]
        rcases P.lt_total _ _ _ it iu hp with a | a
        · exact Or.inl ⟨ht, hu, Or.inr ⟨hmid, hmid', a⟩⟩
        · exact Or.inr ⟨hu, ht, Or.inr ⟨hmid', hmid, a⟩⟩
    · exact Or.inr ⟨hu, ht, Or.inl h⟩

end ConwayThrackle.Double
