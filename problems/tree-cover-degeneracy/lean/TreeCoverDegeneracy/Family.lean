import TreeCoverDegeneracy.Greedy

/-!
# Existence of the one-parameter family

The vectors are functions on `ℕ`; only the coordinates below `d` are used.
-/

set_option autoImplicit false

namespace GraphNullity

open Filter Asymptotics Topology Finset Matrix

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem eventually_ne_zero {f : ℝ → ℝ} {D : ℕ} (h : f ~[𝓝[>] 0] fun ε : ℝ => ε ^ D) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ≠ 0 := by
  filter_upwards [h.isBigO_symm.eq_zero_imp, self_mem_nhdsWithin] with ε hε hpos h0
  exact pow_ne_zero D (ne_of_gt hpos) (hε h0)

/-- The weights restricted to an increasing list. -/
theorem weights_comp {M : Fin n → ℕ} (hM : ∀ u, n * ∑ v ∈ Ioi u, M v < M u) {m : ℕ}
    (w : Fin m ↪o Fin n) (s : Fin m) : m * ∑ t ∈ Ioi s, M (w t) < M (w s) := by
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective w w.injective
  have hsum : ∑ t ∈ Ioi s, M (w t) ≤ ∑ v ∈ Ioi (w s), M v := by
    rw [← sum_image (f := M) (g := fun t => w t) (fun a _ b _ hab => w.injective hab)]
    refine sum_le_sum_of_subset fun v hv => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hv
    exact mem_Ioi.2 (w.lt_iff_lt.2 (mem_Ioi.1 ht))
  exact (Nat.mul_le_mul hmn hsum).trans_lt (hM _)

variable (G) in
/-- The free coordinates of the vector of `u`. -/
def Free (M : Fin n → ℕ) (φ : ℝ → Fin n → ℕ → ℝ) (u : Fin n) : Prop :=
  ∀ ε a, kap G u ≤ a → φ ε u a = ε ^ (a * M u)

/-- The vector of `u` stays bounded. -/
def Bdd (φ : ℝ → Fin n → ℕ → ℝ) (u : Fin n) : Prop :=
  ∀ a, (fun ε => φ ε u a) =O[𝓝[>] 0] fun _ => (1 : ℝ)

theorem minor_isEquivalent {M : Fin n → ℕ} (hM : ∀ u, n * ∑ v ∈ Ioi u, M v < M u)
    {φ : ℝ → Fin n → ℕ → ℝ} {m : ℕ} (w : Fin m ↪o Fin n) (hk : ∀ s, kap G (w s) ≤ s)
    (hF : ∀ s, Free G M φ (w s)) (hB : ∀ s, Bdd φ (w s)) :
    (fun ε => (Matrix.of fun t s : Fin m => φ ε (w s) t).det) ~[𝓝[>] 0]
      fun ε : ℝ => ε ^ (∑ s : Fin m, (s : ℕ) * M (w s)) := by
  refine det_isEquivalent (M := fun s => M (w s)) (weights_comp hM w) (fun t s => hB s t) ?_ ?_
  · intro t s hst
    have : (fun ε => φ ε (w s) t) = fun ε : ℝ => ε ^ ((t : ℕ) * M (w s)) := by
      funext ε; exact hF s ε t ((hk s).trans hst)
    simp only [Matrix.of_apply, this]
    exact isBigO_refl _ _
  · intro s
    have : (fun ε => φ ε (w s) s) = fun ε : ℝ => ε ^ ((s : ℕ) * M (w s)) := by
      funext ε; exact hF s ε s (hk s)
    simp only [Matrix.of_apply, this]
    exact IsEquivalent.refl

/-- The next vector of the family. -/
theorem exists_next {M : Fin n → ℕ} (hM : ∀ u, n * ∑ v ∈ Ioi u, M v < M u) (hG : Greedy G)
    {d E : ℕ} (hE : ∀ v, n * M v ≤ E) (η : Fin n → Fin n → ℝ) {φ : ℝ → Fin n → ℕ → ℝ}
    (u : Fin n) (hd : kap G u ≤ d) (hF : ∀ w ∈ W G u, Free G M φ w)
    (hB : ∀ w ∈ W G u, Bdd φ w) :
    ∃ z : ℝ → ℕ → ℝ, (∀ ε a, kap G u ≤ a → z ε a = ε ^ (a * M u)) ∧
      (∀ a, (fun ε => z ε a) =O[𝓝[>] 0] fun _ => (1 : ℝ)) ∧
      ∀ w ∈ W G u, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∑ a ∈ range d, z ε a * φ ε w a = -(ε ^ E) * η u w := by
  classical
  obtain ⟨k, hkdef⟩ : ∃ k, (W G u).card = k := ⟨_, rfl⟩
  have hkap : kap G u = k := hkdef
  rw [hkap] at hd ⊢
  let w : Fin k ↪o Fin n := (W G u).orderEmbOfFin hkdef
  have hwmem : ∀ s, w s ∈ W G u := fun s => (W G u).orderEmbOfFin_mem hkdef s
  have hwk : ∀ s, kap G (w s) ≤ s := fun s =>
    kap_le_index hG (Subset.refl _) (fun x hx => ((mem_filter.1 hx).2.1).le) hkdef s
  let N : ℝ → Matrix (Fin k) (Fin k) ℝ := fun ε => Matrix.of fun t s : Fin k => φ ε (w s) t
  let r : ℝ → Fin k → ℝ := fun ε s =>
    -(ε ^ E) * η u (w s) - ∑ b ∈ Ico k d, ε ^ (b * M u) * φ ε (w s) b
  let y : ℝ → Fin k → ℝ := fun ε => (N ε).det⁻¹ • cramer (N ε)ᵀ (r ε)
  let D := ∑ s : Fin k, (s : ℕ) * M (w s)
  have hdet : (fun ε => (N ε).det) ~[𝓝[>] 0] fun ε : ℝ => ε ^ D :=
    minor_isEquivalent hM w hwk (fun s => hF _ (hwmem s)) (fun s => hB _ (hwmem s))
  have hkn : k ≤ n := by
    simpa using Fintype.card_le_of_injective w w.injective
  have hr : ∀ s, (fun ε => r ε s) =O[𝓝[>] 0] fun ε : ℝ => ε ^ (k * M (w s)) := by
    intro s
    refine IsBigO.sub ?_ (IsBigO.fun_sum fun b hb => ?_)
    · have h1 : (fun ε : ℝ => ε ^ E) =O[𝓝[>] 0] fun ε : ℝ => ε ^ (k * M (w s)) :=
        pow_isBigO_pow ((Nat.mul_le_mul_right _ hkn).trans (hE _))
      simpa [mul_comm] using h1.const_mul_left (-η u (w s))
    · have hb' := mem_Ico.1 hb
      have h1 : (fun ε : ℝ => ε ^ (b * M u) * φ ε (w s) b) =
          fun ε : ℝ => ε ^ (b * M u + b * M (w s)) := by
        funext ε
        rw [hF _ (hwmem s) ε b (((hwk s).trans s.2.le).trans hb'.1), ← pow_add]
      rw [h1]
      exact pow_isBigO_pow ((Nat.mul_le_mul_right _ hb'.1).trans (Nat.le_add_left _ _))
  refine ⟨fun ε a => if h : a < k then y ε ⟨a, h⟩ else ε ^ (a * M u), ?_, ?_, ?_⟩
  · intro ε a ha
    simp [not_lt.2 ha]
  · intro a
    by_cases h : a < k
    · simp only [h, dif_pos]
      have hupd : (fun ε => ((N ε).updateRow ⟨a, h⟩ (r ε)).det) =o[𝓝[>] 0]
          fun ε : ℝ => ε ^ D := by
        refine det_isLittleO (M := fun s => M (w s)) (weights_comp hM w) ⟨a, h⟩ ?_ ?_ ?_
        · intro t s
          by_cases ht : t = ⟨a, h⟩
          · subst ht
            simp only [updateRow_self]
            exact (hr s).trans (pow_isBigO_one _)
          · simp only [updateRow_ne ht]
            exact hB _ (hwmem s) t
        · intro t s ht hst
          simp only [updateRow_ne ht, N, Matrix.of_apply]
          have : (fun ε => φ ε (w s) t) = fun ε : ℝ => ε ^ ((t : ℕ) * M (w s)) := by
            funext ε; exact hF _ (hwmem s) ε t ((hwk s).trans hst)
          rw [this]
        · intro s
          simp only [updateRow_self]
          exact hr s
      have hlim := (hupd.trans_isBigO hdet.isBigO_symm).tendsto_div_nhds_zero
      refine (hlim.isBigO_one ℝ).congr_left fun ε => ?_
      simp only [y, Pi.smul_apply, smul_eq_mul, cramer_transpose_apply]
      rw [div_eq_inv_mul]
    · simp only [h, dif_neg, not_false_eq_true]
      exact pow_isBigO_one _
  · intro v hv
    have hv' : v ∈ Set.range w := by
      have : v ∈ Set.range ((W G u).orderEmbOfFin hkdef) := by
        rw [range_orderEmbOfFin]; exact hv
      exact this
    obtain ⟨s, rfl⟩ := hv'
    filter_upwards [eventually_ne_zero hdet] with ε hε
    have hsol : (N ε)ᵀ *ᵥ y ε = r ε := by
      simp only [y, mulVec_smul, mulVec_cramer, det_transpose, smul_smul, inv_mul_cancel₀ hε,
        one_smul]
    have hs := congrFun hsol s
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le k) hd, ← range_eq_Ico, sum_range]
    have h1 : ∑ i : Fin k, (if h : (i : ℕ) < k then y ε ⟨i, h⟩ else ε ^ ((i : ℕ) * M u)) *
        φ ε (w s) i = r ε s := by
      rw [← hs]
      simp only [mulVec, dotProduct, transpose_apply, N, Matrix.of_apply]
      exact sum_congr rfl fun i _ => by simp [mul_comm]
    have h2 : ∑ i ∈ Ico k d, (if h : i < k then y ε ⟨i, h⟩ else ε ^ (i * M u)) *
        φ ε (w s) i = ∑ b ∈ Ico k d, ε ^ (b * M u) * φ ε (w s) b :=
      sum_congr rfl fun b hb => by simp [not_lt.2 (mem_Ico.1 hb).1]
    rw [h1, h2]
    simp [r]

/-- The whole family. -/
theorem exists_family {M : Fin n → ℕ} (hM : ∀ u, n * ∑ v ∈ Ioi u, M v < M u) (hG : Greedy G)
    {d E : ℕ} (hE : ∀ v, n * M v ≤ E) (η : Fin n → Fin n → ℝ) (hd : ∀ u, kap G u ≤ d) :
    ∃ φ : ℝ → Fin n → ℕ → ℝ, ∀ u, Free G M φ u ∧ Bdd φ u ∧
      ∀ w ∈ W G u, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∑ a ∈ range d, φ ε u a * φ ε w a = -(ε ^ E) * η u w := by
  classical
  have main : ∀ p ≤ n, ∃ φ : ℝ → Fin n → ℕ → ℝ, ∀ u : Fin n, (u : ℕ) < p →
      Free G M φ u ∧ Bdd φ u ∧ ∀ w ∈ W G u, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∑ a ∈ range d, φ ε u a * φ ε w a = -(ε ^ E) * η u w := by
    intro p
    induction p with
    | zero => exact fun _ => ⟨fun _ _ _ => 0, fun u hu => absurd hu (Nat.not_lt_zero _)⟩
    | succ p ih =>
      intro hp
      obtain ⟨φ, hφ⟩ := ih (by omega)
      let u : Fin n := ⟨p, hp⟩
      have hlt : ∀ w ∈ W G u, (w : ℕ) < p := fun w hw => (mem_filter.1 hw).2.1
      obtain ⟨z, hz1, hz2, hz3⟩ := exists_next hM hG hE η (φ := φ) u (hd u)
        (fun w hw => (hφ w (hlt w hw)).1) (fun w hw => (hφ w (hlt w hw)).2.1)
      refine ⟨fun ε v => if v = u then z ε else φ ε v, fun v hv => ?_⟩
      by_cases hvu : v = u
      · subst hvu
        refine ⟨fun ε a ha => by simpa using hz1 ε a ha, fun a => by simpa using hz2 a,
          fun w hw => ?_⟩
        have hwu : w ≠ u := fun h => by
          have := hlt w hw
          rw [h] at this
          exact lt_irrefl _ this
        simpa [hwu] using hz3 w hw
      · have hvp : (v : ℕ) < p := by
          have : (v : ℕ) ≠ p := fun h => hvu (Fin.ext h)
          omega
        obtain ⟨h1, h2, h3⟩ := hφ v hvp
        refine ⟨fun ε a ha => by simpa [hvu] using h1 ε a ha,
          fun a => by simpa [hvu] using h2 a, fun w hw => ?_⟩
        have hwu : w ≠ u := fun h => by
          have hwv : w < v := (mem_filter.1 hw).2.1
          have : (w : ℕ) < p := lt_trans hwv hvp
          rw [h] at this
          exact lt_irrefl _ this
        simpa [hvu, hwu] using h3 w hw
  obtain ⟨φ, hφ⟩ := main n le_rfl
  exact ⟨φ, fun u => hφ u u.2⟩

/-- Adjacent vertices avoid the prescribed value of the inner product. -/
theorem eventually_ne_of_adj {M : Fin n → ℕ} (hM : ∀ u, n * ∑ v ∈ Ioi u, M v < M u)
    (hG : Greedy G) {d E : ℕ} (hE : 2 * n * ∑ v, M v < E) (η : Fin n → Fin n → ℝ)
    (hd : ∀ u, kap G u < d) {φ : ℝ → Fin n → ℕ → ℝ}
    (hφ : ∀ u, Free G M φ u ∧ Bdd φ u ∧ ∀ w ∈ W G u, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∑ a ∈ range d, φ ε u a * φ ε w a = -(ε ^ E) * η u w)
    {i j : Fin n} (hij : i < j) (hadj : G.Adj i j) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∑ a ∈ range d, φ ε j a * φ ε i a ≠ -(ε ^ E) * η j i := by
  classical
  obtain ⟨k, hkdef⟩ : ∃ k, (W G j).card = k := ⟨_, rfl⟩
  have hkap : kap G j = k := hkdef
  have hkd : k < d := hkap ▸ hd j
  let X : Finset (Fin n) := insert i (W G j)
  have hiW : i ∉ W G j := fun h => (mem_filter.1 h).2.2 hadj
  have hcard : X.card = k + 1 := by rw [card_insert_of_notMem hiW, hkdef]
  let w : Fin (k + 1) ↪o Fin n := X.orderEmbOfFin hcard
  have hwmem : ∀ s, w s ∈ X := fun s => X.orderEmbOfFin_mem hcard s
  have hXj : ∀ x ∈ X, x < j := fun x hx => by
    rcases mem_insert.1 hx with rfl | h
    · exact hij
    · exact (mem_filter.1 h).2.1
  have hwk : ∀ s, kap G (w s) ≤ s := fun s =>
    kap_le_index hG (subset_insert _ _) (fun x hx => (hXj x hx).le) hcard s
  have hkn : k + 1 ≤ n := by simpa using Fintype.card_le_of_injective w w.injective
  have hMpos : ∀ v, 0 < M v := fun v => (Nat.zero_le _).trans_lt (hM v)
  -- the matrix of the system, with the remaining coordinates of `j` in the last row
  let r : ℝ → Fin (k + 1) → ℝ := fun ε s =>
    ∑ b ∈ Ico k d, ε ^ ((b - k) * M j) * φ ε (w s) b
  let Q : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun ε =>
    Matrix.of fun t s => if (t : ℕ) < k then φ ε (w s) t else r ε s
  have hterm : ∀ (s : Fin (k + 1)) (b : ℕ), k ≤ b →
      (fun ε : ℝ => ε ^ ((b - k) * M j) * φ ε (w s) b) =
        fun ε : ℝ => ε ^ ((b - k) * M j + b * M (w s)) := by
    intro s b hb
    funext ε
    rw [(hφ (w s)).1 ε b (((hwk s).trans (Nat.lt_succ_iff.1 s.2)).trans hb), ← pow_add]
  have hr : ∀ s, (fun ε => r ε s) =O[𝓝[>] 0] fun ε : ℝ => ε ^ (k * M (w s)) := by
    intro s
    refine IsBigO.fun_sum fun b hb => ?_
    rw [hterm s b (mem_Ico.1 hb).1]
    exact pow_isBigO_pow
      ((Nat.mul_le_mul_right _ (mem_Ico.1 hb).1).trans (Nat.le_add_left _ _))
  have hdet : (fun ε => (Q ε).det) ~[𝓝[>] 0]
      fun ε : ℝ => ε ^ (∑ s : Fin (k + 1), (s : ℕ) * M (w s)) := by
    refine det_isEquivalent (M := fun s => M (w s)) (weights_comp hM w) ?_ ?_ ?_
    · intro t s
      by_cases ht : (t : ℕ) < k
      · simpa [Q, ht] using (hφ (w s)).2.1 t
      · simpa [Q, ht] using (hr s).trans (pow_isBigO_one _)
    · intro t s hst
      by_cases ht : (t : ℕ) < k
      · have : (fun ε => φ ε (w s) t) = fun ε : ℝ => ε ^ ((t : ℕ) * M (w s)) := by
          funext ε; exact (hφ (w s)).1 ε t ((hwk s).trans hst)
        simp only [Q, Matrix.of_apply, ht, if_true, this]
        exact isBigO_refl _ _
      · have htk : (t : ℕ) = k := by have := t.2; omega
        simp only [Q, Matrix.of_apply, htk, lt_irrefl, if_false]
        exact hr s
    · intro s
      by_cases hs : (s : ℕ) < k
      · have : (fun ε => φ ε (w s) s) = fun ε : ℝ => ε ^ ((s : ℕ) * M (w s)) := by
          funext ε; exact (hφ (w s)).1 ε s (hwk s)
        simp only [Q, Matrix.of_apply, hs, if_true, this]
        exact IsEquivalent.refl
      · have hsk : (s : ℕ) = k := by have := s.2; omega
        simp only [Q, Matrix.of_apply, hsk, lt_irrefl, if_false]
        have hsplit : (fun ε => r ε s) = (fun ε : ℝ => ε ^ (k * M (w s))) +
            fun ε => ∑ b ∈ Ico (k + 1) d, ε ^ ((b - k) * M j) * φ ε (w s) b := by
          funext ε
          simp only [r, Pi.add_apply]
          rw [sum_eq_sum_Ico_succ_bot hkd]
          congr 1
          have := congrFun (hterm s k le_rfl) ε
          simpa using this
        rw [hsplit]
        refine IsEquivalent.refl.add_isLittleO (IsLittleO.fun_sum fun b hb => ?_)
        have hb' := mem_Ico.1 hb
        rw [hterm s b (by omega)]
        refine pow_isLittleO_pow ?_
        have h1 : k * M (w s) < b * M (w s) := Nat.mul_lt_mul_of_pos_right (by omega) (hMpos _)
        omega
  -- the determinant with the last row replaced by `η` is bounded
  let last : Fin (k + 1) := Fin.last k
  have hupd : (fun ε => ((Q ε).updateRow last fun s => η j (w s)).det) =O[𝓝[>] 0]
      fun _ => (1 : ℝ) := by
    refine det_isBigO_one fun t s => ?_
    by_cases ht : t = last
    · subst ht
      simp only [updateRow_self]
      exact isBigO_const_const _ one_ne_zero _
    · have htk : (t : ℕ) < k := by
        have h1 := t.2
        have h2 : (t : ℕ) ≠ k := fun h => ht (Fin.ext h)
        omega
      simp only [updateRow_ne ht, Q, Matrix.of_apply, htk, if_true]
      exact (hφ (w s)).2.1 t
  -- comparison of the two sides
  let F : ℕ := ∑ s : Fin (k + 1), (s : ℕ) * M (w s) + k * M j
  have hFE : F < E := by
    refine lt_of_le_of_lt ?_ hE
    have h1 : ∑ s : Fin (k + 1), (s : ℕ) * M (w s) ≤ n * ∑ v, M v := by
      rw [mul_sum]
      calc ∑ s : Fin (k + 1), (s : ℕ) * M (w s) ≤ ∑ s : Fin (k + 1), n * M (w s) :=
            sum_le_sum fun s _ => Nat.mul_le_mul_right _ (s.2.le.trans hkn)
        _ = ∑ v ∈ univ.image w, n * M v := by
            rw [sum_image fun a _ b _ hab => w.injective hab]
        _ ≤ ∑ v, n * M v := sum_le_sum_of_subset (subset_univ _)
    have h2 : k * M j ≤ n * ∑ v, M v :=
      Nat.mul_le_mul (by omega) (single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (mem_univ j))
    have h3 : 2 * n * ∑ v, M v = n * ∑ v, M v + n * ∑ v, M v := by ring
    omega
  have hleft : (fun ε => (Q ε).det * ε ^ (k * M j)) ~[𝓝[>] 0] fun ε : ℝ => ε ^ F := by
    have h := hdet.mul (IsEquivalent.refl (u := fun ε : ℝ => ε ^ (k * M j)) (l := 𝓝[>] 0))
    refine h.congr_right (Eventually.of_forall fun ε => ?_)
    simp [F, pow_add]
  have hright : (fun ε => ε ^ E * ((Q ε).updateRow last fun s => η j (w s)).det) =o[𝓝[>] 0]
      fun ε : ℝ => ε ^ F := by
    have h := (pow_isLittleO_pow hFE).mul_isBigO hupd
    simpa using h
  have hne := eventually_ne_zero (hleft.add_isLittleO hright)
  have hW : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ W G j,
      ∑ a ∈ range d, φ ε j a * φ ε x a = -(ε ^ E) * η j x :=
    (Filter.eventually_all_finset _).2 fun x hx => (hφ j).2.2 x hx
  filter_upwards [hne, hW] with ε hε hWε heq
  have hall : ∀ s, ∑ a ∈ range d, φ ε j a * φ ε (w s) a = -(ε ^ E) * η j (w s) := by
    intro s
    rcases mem_insert.1 (hwmem s) with h | h
    · rw [h]; exact heq
    · exact hWε _ h
  let v : Fin (k + 1) → ℝ := fun t => if (t : ℕ) < k then φ ε j t else ε ^ (k * M j)
  have hmul : (Q ε)ᵀ *ᵥ v = (-(ε ^ E)) • fun s => η j (w s) := by
    funext s
    rw [Pi.smul_apply, smul_eq_mul, ← hall s, range_eq_Ico,
      ← sum_Ico_consecutive _ (Nat.zero_le k) hkd.le, ← range_eq_Ico, sum_range]
    simp only [mulVec, dotProduct, transpose_apply, Q, Matrix.of_apply, v]
    rw [Fin.sum_univ_castSucc]
    congr 1
    · exact sum_congr rfl fun t _ => by simp [mul_comm]
    · simp only [Fin.val_last, lt_irrefl, if_false, r, sum_mul]
      refine sum_congr rfl fun b hb => ?_
      have hb' := (mem_Ico.1 hb).1
      rw [(hφ j).1 ε b (hkap ▸ hb')]
      have hbk : b * M j = (b - k) * M j + k * M j := by
        rw [← add_mul, Nat.sub_add_cancel hb']
      rw [hbk, pow_add]
      ring
  have hcr : (Q ε).det * ε ^ (k * M j) =
      -(ε ^ E) * ((Q ε).updateRow last fun s => η j (w s)).det := by
    have h1 : cramer (Q ε)ᵀ ((Q ε)ᵀ *ᵥ v) = (Q ε).det • v := by
      rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, det_transpose, smul_mulVec,
        one_mulVec]
    have h2 := congrFun h1 last
    rw [hmul, map_smul, Pi.smul_apply, cramer_transpose_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul] at h2
    simpa [v, last] using h2.symm
  apply hε
  simp only [Pi.add_apply]
  rw [hcr]
  ring

end GraphNullity
