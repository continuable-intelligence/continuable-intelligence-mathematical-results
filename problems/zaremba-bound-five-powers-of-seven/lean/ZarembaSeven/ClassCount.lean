import ZarembaSeven.ClassPressureFour
import ZarembaSeven.CuspCount

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The count of the class words of `C*(s)`, `s = 2, 3, 4`, at the exponent `21 / 20`.

Weights: for `k : ℕ → ℕ` and `D > 0` the weight of a word is the product of `k a / D` over its
letters (`wword`). When `k a ^ t (a + 1) ^ u ≤ D ^ t` for the letters `1..5`, every word with
letters in `1..5` has `wword w ^ t den w ^ u ≤ 1`, since `den (a :: w) ≤ (a + 1) den w`
(`wword_den`).

The cut-set law: along checked edges, a vector `v` with `D v i ≤ ∑ k a v j` over the edges at
every `i` (the Collatz-Wielandt inequality at the ratio one), with `2 k a ≤ D` and at most five
edges at every configuration, gives `x v i ≤ 5 V η #heavy` (`heavy_count`), where `heavy` lists
the words read from `i` whose weight times `x` is at least `η`: a light child contributes less
than `η V`. With `η = 1 / m`, every heavy word has `den ^ u ≤ m ^ t`, so at least `m v i / (5 V)`
distinct class words have `den ≤ T` whenever `m ^ t ≤ T ^ u` (`class_count_law`), and the count
is at least a constant times `T ^ (u / t)` (`countLowerBound_of_law`). The same vector at a ratio
`r / D` gives `(r / D) ^ n v i ≤ V ∑ wword w` over the words of length `n`
(`wordsIdx_weight_sum`), and `wword w ≤ den w ^ (-(u / t))` (`wword_le_rpow`).

Decide sites: the weights `kExp` (`kExp_pow`, `kExp_half`) and the three vectors `vecCountTwo`,
`vecCountThree`, `vecCountFour` on the fixed tables of `ClassPressure`, `ClassPressureThree`,
`ClassPressureFour` (`vec_count_ok_two`, `vec_count_ok_three`, `vec_count_ok_four`). -/

/-- The weight of a word: the product of `k a / D` over its letters. -/
def wword (k : ℕ → ℕ) (D : ℕ) (w : List ℕ) : ℚ := (w.map fun a => (k a : ℚ) / D).prod

theorem wword_nil (k : ℕ → ℕ) (D : ℕ) : wword k D [] = 1 := by simp [wword]

theorem wword_cons (k : ℕ → ℕ) (D a : ℕ) (w : List ℕ) :
    wword k D (a :: w) = (k a : ℚ) / D * wword k D w := by simp [wword]

theorem wword_nonneg (k : ℕ → ℕ) (D : ℕ) : ∀ w : List ℕ, 0 ≤ wword k D w
  | [] => by simp [wword]
  | a :: w => by
    rw [wword_cons]
    have := wword_nonneg k D w
    positivity

theorem den_cons_le (a : ℕ) (w : List ℕ) (hw : ∀ x ∈ w, 1 ≤ x) :
    den (a :: w) ≤ (a + 1) * den w := by
  obtain ⟨h1, -⟩ := num_le_den_pos w hw
  rw [den_cons]
  nlinarith

/-- The weight against the denominator: `wword w ^ t den w ^ u ≤ 1` for the letters `1..5`. -/
theorem wword_den (k : ℕ → ℕ) (D u t : ℕ) (hD : 0 < D)
    (hk : ∀ a, 1 ≤ a → a ≤ 5 → k a ^ t * (a + 1) ^ u ≤ D ^ t) :
    ∀ w : List ℕ, (∀ x ∈ w, 1 ≤ x ∧ x ≤ 5) → wword k D w ^ t * (den w : ℚ) ^ u ≤ 1
  | [], _ => by simp [wword, den]
  | a :: w, hw => by
    have ha := hw a List.mem_cons_self
    have hw' : ∀ x ∈ w, 1 ≤ x ∧ x ≤ 5 := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have ih := wword_den k D u t hD hk w hw'
    have hd : (den (a :: w) : ℚ) ≤ (a + 1) * den w := by
      exact_mod_cast den_cons_le a w fun x hx => (hw' x hx).1
    have hka : (k a : ℚ) ^ t * ((a : ℚ) + 1) ^ u ≤ (D : ℚ) ^ t := by
      exact_mod_cast hk a ha.1 ha.2
    have hDq : (0 : ℚ) < D := by exact_mod_cast hD
    have hwn := wword_nonneg k D w
    have hc0 : (0 : ℚ) ≤ (k a : ℚ) ^ t / (D : ℚ) ^ t * wword k D w ^ t := by positivity
    have hX : (k a : ℚ) ^ t * ((a : ℚ) + 1) ^ u / (D : ℚ) ^ t ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hka
    have hY0 : (0 : ℚ) ≤ wword k D w ^ t * (den w : ℚ) ^ u := by positivity
    rw [wword_cons, mul_pow, div_pow]
    calc (k a : ℚ) ^ t / (D : ℚ) ^ t * wword k D w ^ t * (den (a :: w) : ℚ) ^ u
        ≤ (k a : ℚ) ^ t / (D : ℚ) ^ t * wword k D w ^ t * (((a : ℚ) + 1) * den w) ^ u :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd u) hc0
      _ = ((k a : ℚ) ^ t * ((a : ℚ) + 1) ^ u / (D : ℚ) ^ t) *
            (wword k D w ^ t * (den w : ℚ) ^ u) := by
          rw [mul_pow]
          ring
      _ ≤ 1 * 1 := mul_le_mul hX ih hY0 zero_le_one
      _ = 1 := one_mul 1

/-- A word of positive letters is not longer than its denominator. -/
theorem length_le_den : ∀ w : List ℕ, (∀ x ∈ w, 1 ≤ x) → w.length ≤ den w
  | [], _ => by simp
  | [a], h => by
    change 1 ≤ a
    exact h a List.mem_cons_self
  | a :: b :: l, h => by
    have ih := length_le_den (b :: l) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha : 1 ≤ a := h a List.mem_cons_self
    have hl : 1 ≤ den l :=
      (num_le_den_pos l fun x hx => h x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))).2
    have e : den (a :: b :: l) = a * den (b :: l) + den l := rfl
    rw [e]
    simp only [List.length_cons] at ih ⊢
    nlinarith

theorem wordsIdx_letters_five (E : List (ℕ × ℕ × ℕ)) (hlet : ∀ e ∈ E, 1 ≤ e.2.1 ∧ e.2.1 ≤ 5) :
    ∀ n i, ∀ w ∈ wordsIdx E n i, ∀ x ∈ w, 1 ≤ x ∧ x ≤ 5 := by
  intro n
  induction n with
  | zero => intro i w hw; simp [wordsIdx] at hw; simp [hw]
  | succ n ih =>
    intro i w hw
    simp only [wordsIdx, List.mem_flatMap, List.mem_map, List.mem_filter] at hw
    obtain ⟨e, ⟨he, -⟩, w', hw', rfl⟩ := hw
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hlet e he
    · exact ih _ _ hw' x hx

/-- At most five edges leave a configuration whose letters are distinct and lie in `1..5`. -/
theorem deg_le_five (E : List (ℕ × ℕ × ℕ)) (hlet : ∀ e ∈ E, 1 ≤ e.2.1 ∧ e.2.1 ≤ 5)
    (hdet : ∀ i, ((E.filter fun e => e.1 == i).map fun e => e.2.1).Nodup) (i : ℕ) :
    (E.filter fun e => e.1 == i).length ≤ 5 := by
  have hlen : ((E.filter fun e => e.1 == i).map fun e => e.2.1).length =
      (E.filter fun e => e.1 == i).length := by simp
  rw [← hlen, ← List.toFinset_card_of_nodup (hdet i)]
  have hsub : ((E.filter fun e => e.1 == i).map fun e => e.2.1).toFinset ⊆ Finset.Icc 1 5 := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rw [Finset.mem_Icc]
    exact hlet e (List.mem_filter.mp he).1
  calc _ ≤ (Finset.Icc 1 5).card := Finset.card_le_card hsub
    _ = 5 := by simp

/-- The words read from `i` along `E`, of length at most `d`, whose weight times `x` is at least
`η`. -/
def heavy (E : List (ℕ × ℕ × ℕ)) (k : ℕ → ℕ) (D : ℕ) (η : ℚ) : ℕ → ℕ → ℚ → List (List ℕ)
  | 0, _, x => if η ≤ x then [[]] else []
  | d + 1, i, x =>
    if η ≤ x then
      [] :: (E.filter fun e => e.1 == i).flatMap fun e =>
        (heavy E k D η d e.2.2 (x * ((k e.2.1 : ℚ) / D))).map (e.2.1 :: ·)
    else []

theorem heavy_mem (E : List (ℕ × ℕ × ℕ)) (k : ℕ → ℕ) (D : ℕ) (η : ℚ) :
    ∀ d i x w, w ∈ heavy E k D η d i x → w ∈ wordsIdx E w.length i ∧ η ≤ x * wword k D w := by
  intro d
  induction d with
  | zero =>
    intro i x w hw
    by_cases h : η ≤ x
    · simp only [heavy, if_pos h, List.mem_singleton] at hw
      subst hw
      simp [wordsIdx, wword, h]
    · simp [heavy, h] at hw
  | succ d ih =>
    intro i x w hw
    by_cases h : η ≤ x
    · simp only [heavy, if_pos h, List.mem_cons, List.mem_flatMap, List.mem_map,
        List.mem_filter, beq_iff_eq] at hw
      rcases hw with rfl | ⟨e, ⟨he, hei⟩, w', hw', rfl⟩
      · simp [wordsIdx, wword, h]
      · obtain ⟨h1, h2⟩ := ih _ _ _ hw'
        refine ⟨?_, ?_⟩
        · rw [List.length_cons, mem_wordsIdx_succ]
          exact ⟨e, ⟨he, hei⟩, w', h1, rfl⟩
        · rw [wword_cons]
          calc η ≤ x * ((k e.2.1 : ℚ) / D) * wword k D w' := h2
            _ = x * ((k e.2.1 : ℚ) / D * wword k D w') := by ring
    · simp [heavy, h] at hw

theorem heavy_nodup (E : List (ℕ × ℕ × ℕ)) (k : ℕ → ℕ) (D : ℕ) (η : ℚ)
    (hdet : ∀ i, ((E.filter fun e => e.1 == i).map fun e => e.2.1).Nodup) :
    ∀ d i x, (heavy E k D η d i x).Nodup := by
  intro d
  induction d with
  | zero => intro i x; by_cases h : η ≤ x <;> simp [heavy, h]
  | succ d ih =>
    intro i x
    by_cases h : η ≤ x
    · simp only [heavy, if_pos h]
      rw [List.nodup_cons]
      constructor
      · simp
      · rw [List.nodup_flatMap]
        refine ⟨fun e _ => (ih _ _).map List.cons_injective, ?_⟩
        have hp := hdet i
        rw [List.Nodup, List.pairwise_map] at hp
        refine hp.imp ?_
        intro e e' hne w h1 h2
        obtain ⟨w1, -, rfl⟩ := List.mem_map.mp h1
        obtain ⟨w2, -, h⟩ := List.mem_map.mp h2
        exact hne (List.cons.inj h).1.symm
    · simp [heavy, h]

theorem sum_map_affine {α : Type} (l : List α) (f : α → ℚ) (A B : ℚ) :
    (l.map fun e => A * f e + B).sum = A * (l.map f).sum + B * l.length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

/-- The cut-set law: the Collatz-Wielandt inequality at the ratio one, stopped where the weight
drops below `η`. -/
theorem heavy_count (E : List (ℕ × ℕ × ℕ)) (k : ℕ → ℕ) (D : ℕ) (hD : 0 < D) (η : ℚ) (hη : 0 < η)
    (v : List ℕ) (V : ℕ) (hV : ∀ i, v.getD i 0 ≤ V)
    (hv : ∀ i, D * v.getD i 0 ≤
      ((E.filter fun e => e.1 == i).map fun e => k e.2.1 * v.getD e.2.2 0).sum)
    (hhalf : ∀ e ∈ E, 2 * k e.2.1 ≤ D)
    (hdeg : ∀ i, (E.filter fun e => e.1 == i).length ≤ 5) :
    ∀ d i (x : ℚ), η ≤ x → x ≤ η * 2 ^ d →
      x * v.getD i 0 ≤ 5 * V * η * (heavy E k D η d i x).length := by
  have hV0 : (0 : ℚ) ≤ V := by positivity
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  intro d
  induction d with
  | zero =>
    intro i x hx1 hx2
    have hl : (heavy E k D η 0 i x).length = 1 := by simp [heavy, hx1]
    rw [hl]
    have hvi : (v.getD i 0 : ℚ) ≤ V := by exact_mod_cast hV i
    have hx3 : x ≤ η := by simpa using hx2
    have hvi0 : (0 : ℚ) ≤ v.getD i 0 := by positivity
    calc x * v.getD i 0 ≤ η * V := mul_le_mul hx3 hvi hvi0 hη.le
      _ ≤ 5 * V * η * ((1 : ℕ) : ℚ) := by push_cast; nlinarith
  | succ d ih =>
    intro i x hx1 hx2
    set F := E.filter fun e => e.1 == i with hF
    have hx0 : 0 ≤ x := le_trans hη.le hx1
    have hlN : (heavy E k D η (d + 1) i x).length =
        (F.map fun e => (heavy E k D η d e.2.2 (x * ((k e.2.1 : ℚ) / D))).length).sum + 1 := by
      simp [heavy, hx1, hF, List.length_flatMap, add_comm]
    have step : ∀ e ∈ F, x * ((k e.2.1 : ℚ) / D) * v.getD e.2.2 0 ≤
        5 * V * η * ((heavy E k D η d e.2.2 (x * ((k e.2.1 : ℚ) / D))).length : ℚ) + η * V := by
      intro e he
      have heE := (List.mem_filter.mp he).1
      have hy0 : 0 ≤ x * ((k e.2.1 : ℚ) / D) := mul_nonneg hx0 (by positivity)
      have hvj : (v.getD e.2.2 0 : ℚ) ≤ V := by exact_mod_cast hV _
      have hvj0 : (0 : ℚ) ≤ v.getD e.2.2 0 := by positivity
      by_cases hc : η ≤ x * ((k e.2.1 : ℚ) / D)
      · have hk2 : (k e.2.1 : ℚ) / D ≤ 1 / 2 := by
          rw [div_le_iff₀ hDq]
          have : ((2 * k e.2.1 : ℕ) : ℚ) ≤ D := by exact_mod_cast hhalf e heE
          push_cast at this
          linarith
        have hy2 : x * ((k e.2.1 : ℚ) / D) ≤ η * 2 ^ d := by
          calc x * ((k e.2.1 : ℚ) / D) ≤ x * (1 / 2) := mul_le_mul_of_nonneg_left hk2 hx0
            _ ≤ η * 2 ^ (d + 1) * (1 / 2) := by linarith
            _ = η * 2 ^ d := by ring
        have h1 := ih e.2.2 _ hc hy2
        have h0 : 0 ≤ η * (V : ℚ) := by positivity
        linarith
      · have hl0 : heavy E k D η d e.2.2 (x * ((k e.2.1 : ℚ) / D)) = [] := by
          cases d <;> simp [heavy, hc]
        rw [hl0]
        simp only [List.length_nil, Nat.cast_zero, mul_zero, zero_add]
        rw [not_le] at hc
        exact mul_le_mul hc.le hvj hvj0 hη.le
    have hsum := List.sum_le_sum step
    rw [sum_map_affine] at hsum
    have hcast : (D : ℚ) * (v.getD i 0 : ℚ) ≤
        (F.map fun e => (k e.2.1 : ℚ) * (v.getD e.2.2 0 : ℚ)).sum := by
      have h' : ((D * v.getD i 0 : ℕ) : ℚ) ≤
          (((F.map fun e => k e.2.1 * v.getD e.2.2 0).sum : ℕ) : ℚ) := by
        exact_mod_cast hv i
      rw [cast_sum_map] at h'
      have e3 : (F.map fun e => ((k e.2.1 * v.getD e.2.2 0 : ℕ) : ℚ)) =
          F.map fun e => (k e.2.1 : ℚ) * (v.getD e.2.2 0 : ℚ) := by
        apply List.map_congr_left
        intro e _
        rw [Nat.cast_mul]
      rw [e3, Nat.cast_mul] at h'
      exact h'
    have hxv : x * v.getD i 0 ≤
        (F.map fun e => x * ((k e.2.1 : ℚ) / D) * v.getD e.2.2 0).sum := by
      have e4 : (F.map fun e => x * ((k e.2.1 : ℚ) / D) * v.getD e.2.2 0) =
          F.map fun e => x / D * ((k e.2.1 : ℚ) * (v.getD e.2.2 0 : ℚ)) := by
        apply List.map_congr_left
        intro e _
        ring
      rw [e4, List.sum_map_mul_left]
      calc x * v.getD i 0 = x / D * (D * v.getD i 0) := by field_simp
        _ ≤ x / D * (F.map fun e => (k e.2.1 : ℚ) * (v.getD e.2.2 0 : ℚ)).sum :=
          mul_le_mul_of_nonneg_left hcast (div_nonneg hx0 hDq.le)
    have hdq : (F.length : ℚ) ≤ 5 := by exact_mod_cast hdeg i
    have hηV : η * V * F.length ≤ η * V * 5 :=
      mul_le_mul_of_nonneg_left hdq (by positivity)
    rw [hlN, Nat.cast_add, cast_sum_map, Nat.cast_one]
    nlinarith

/-- The class words read from `i` along `E` with denominator at most `T`. -/
def classWords (E : List (ℕ × ℕ × ℕ)) (i T : ℕ) : Finset (List ℕ) :=
  ((Finset.range (T + 1)).biUnion fun n => (wordsIdx E n i).toFinset).filter fun w => den w ≤ T

theorem mem_classWords {E : List (ℕ × ℕ × ℕ)} {i T : ℕ} {w : List ℕ} :
    w ∈ classWords E i T ↔ (∃ n, n ≤ T ∧ w ∈ wordsIdx E n i) ∧ den w ≤ T := by
  simp [classWords]

/-- The nonempty class words read from a configuration of the table are paths of the
configuration graph from it. -/
theorem classWords_path (Tb : List Cfg) (E : List (ℕ × ℕ × ℕ)) (hE : ∀ e ∈ E, edgeOk Tb e = true)
    (i : ℕ) (x : Cfg) (hx : Tb[i]? = some x) (B : ℕ) :
    ∀ w ∈ classWords E i B, w ≠ [] → ∃ y : Cfg, CPath x.1 x.2.1 x.2.2 w y.1 y.2.2 := by
  intro w hw hne
  obtain ⟨⟨n, -, hn⟩, -⟩ := mem_classWords.mp hw
  cases n with
  | zero =>
    have h0 : w = [] := by simpa [wordsIdx] using hn
    exact absurd h0 hne
  | succ n => exact wordsIdx_path Tb E hE n i x hx w hn

/-- The count law: under the Collatz-Wielandt certificate at a ratio `r / D ≥ 1` with weights
`k a ^ t (a + 1) ^ u ≤ D ^ t`, at least `m v i / (5 V)` class words have `den ≤ T` whenever
`m ^ t ≤ T ^ u`. -/
theorem class_count_law (E : List (ℕ × ℕ × ℕ)) (k : ℕ → ℕ) (D u t : ℕ) (hD : 0 < D) (hu : 1 ≤ u)
    (v : List ℕ) (V r : ℕ) (hr : D ≤ r)
    (hlet : ∀ e ∈ E, 1 ≤ e.2.1 ∧ e.2.1 ≤ 5)
    (hdet : ∀ i, ((E.filter fun e => e.1 == i).map fun e => e.2.1).Nodup)
    (hk : ∀ a, 1 ≤ a → a ≤ 5 → k a ^ t * (a + 1) ^ u ≤ D ^ t)
    (hhalf : ∀ a, 1 ≤ a → a ≤ 5 → 2 * k a ≤ D)
    (hV : ∀ i, v.getD i 0 ≤ V)
    (hv : ∀ i, r * v.getD i 0 ≤
      ((E.filter fun e => e.1 == i).map fun e => k e.2.1 * v.getD e.2.2 0).sum) :
    ∀ i m T : ℕ, 1 ≤ m → m ^ t ≤ T ^ u → m * v.getD i 0 ≤ 5 * V * (classWords E i T).card := by
  intro i m T hm hmT
  have hv' : ∀ i, D * v.getD i 0 ≤
      ((E.filter fun e => e.1 == i).map fun e => k e.2.1 * v.getD e.2.2 0).sum :=
    fun i => le_trans (Nat.mul_le_mul_right _ hr) (hv i)
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℚ) < m := by linarith
  set η : ℚ := 1 / m with hηdef
  have hη : 0 < η := by positivity
  have h1 : η ≤ 1 := by
    rw [hηdef, div_le_one hm0]
    exact hm'
  have h2 : 1 ≤ η * 2 ^ m := by
    have h3 : (m : ℚ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
    rw [hηdef, one_div_mul_eq_div, le_div_iff₀ hm0]
    linarith
  have hc := heavy_count E k D hD η hη v V hV hv'
    (fun e he => hhalf _ (hlet e he).1 (hlet e he).2) (deg_le_five E hlet hdet) m i 1 h1 h2
  have hsub : (heavy E k D η m i 1).toFinset ⊆ classWords E i T := by
    intro w hw
    rw [List.mem_toFinset] at hw
    obtain ⟨hw1, hw2⟩ := heavy_mem E k D η m i 1 w hw
    rw [one_mul] at hw2
    have hl5 := wordsIdx_letters_five E hlet w.length i w hw1
    have hwd := wword_den k D u t hD hk w hl5
    have hpow : η ^ t ≤ wword k D w ^ t := pow_le_pow_left₀ hη.le hw2 t
    have hη2 : η ^ t * (den w : ℚ) ^ u ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right hpow (by positivity)) hwd
    have hden : (den w : ℚ) ^ u ≤ (m : ℚ) ^ t := by
      have hmt : (0 : ℚ) < (m : ℚ) ^ t := by positivity
      rw [hηdef, one_div_pow, one_div_mul_eq_div, div_le_one hmt] at hη2
      exact hη2
    have hdenN : den w ^ u ≤ T ^ u := le_trans (by exact_mod_cast hden) hmT
    have hdT : den w ≤ T := (Nat.pow_le_pow_iff_left (by omega)).mp hdenN
    have hlen : w.length ≤ den w := length_le_den w fun x hx => (hl5 x hx).1
    rw [mem_classWords]
    exact ⟨⟨w.length, by omega, hw1⟩, hdT⟩
  have hcard : (heavy E k D η m i 1).length ≤ (classWords E i T).card := by
    rw [← List.toFinset_card_of_nodup (heavy_nodup E k D η hdet m i 1)]
    exact Finset.card_le_card hsub
  have hq : (m : ℚ) * v.getD i 0 ≤ 5 * V * (heavy E k D η m i 1).length := by
    rw [one_mul] at hc
    calc (m : ℚ) * v.getD i 0 ≤ m * (5 * V * η * (heavy E k D η m i 1).length) :=
          mul_le_mul_of_nonneg_left hc hm0.le
      _ = 5 * V * (heavy E k D η m i 1).length := by
          rw [hηdef]
          field_simp
  have hN : m * v.getD i 0 ≤ 5 * V * (heavy E k D η m i 1).length := by exact_mod_cast hq
  exact le_trans hN (Nat.mul_le_mul_left _ hcard)

/-- From the count law to the count at the exponent `u / t`. -/
theorem countLowerBound_of_law {α : Type} (S : ℕ → Finset α) (u t c K : ℕ) (ht : 1 ≤ t)
    (hK : 0 < K)
    (h : ∀ m T : ℕ, 1 ≤ m → m ^ t ≤ T ^ u → m * c ≤ K * (S T).card) :
    CountLowerBound S ((c : ℝ) / (2 * K)) ((u : ℝ) / t) 1 := by
  intro T hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have he0 : (0 : ℝ) ≤ (u : ℝ) / t := by positivity
  set y : ℝ := (T : ℝ) ^ ((u : ℝ) / t) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hT1 he0
  set m := ⌊y⌋₊ with hmdef
  have hm1 : 1 ≤ m := Nat.le_floor (by simpa using hy1)
  have hmy : (m : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hym : y < m + 1 := Nat.lt_floor_add_one y
  have hyt : y ^ t = (T : ℝ) ^ u := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), div_mul_cancel₀ _ ht0.ne',
      Real.rpow_natCast]
  have hmt : (m : ℝ) ^ t ≤ (T : ℝ) ^ u := by
    rw [← hyt]
    exact pow_le_pow_left₀ (by positivity) hmy t
  have hmtN : m ^ t ≤ T ^ u := by exact_mod_cast hmt
  have hc := h m T hm1 hmtN
  have hcR : (m : ℝ) * c ≤ K * (S T).card := by exact_mod_cast hc
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have hy2 : y ≤ 2 * m := by linarith
  calc (c : ℝ) / (2 * K) * y ≤ (c : ℝ) / (2 * K) * (2 * m) :=
        mul_le_mul_of_nonneg_left hy2 (by positivity)
    _ = (m * c) / K := by field_simp
    _ ≤ (K * (S T).card) / K := div_le_div_of_nonneg_right hcR hKR.le
    _ = (S T).card := by field_simp

theorem weight_sum_flatMap (k : ℕ → ℕ) (D : ℕ) {α : Type} (l : List α) (F : α → List (List ℕ)) :
    ((l.flatMap F).map (wword k D)).sum = (l.map fun e => ((F e).map (wword k D)).sum).sum := by
  induction l with
  | nil => simp
  | cons e l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem weight_sum_cons (k : ℕ → ℕ) (D a : ℕ) (W : List (List ℕ)) :
    ((W.map (a :: ·)).map (wword k D)).sum = (k a : ℚ) / D * (W.map (wword k D)).sum := by
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1

/-- The Collatz-Wielandt law with the weights `k a / D` at the ratio `r / D`. -/
theorem wordsIdx_weight_sum (E : List (ℕ × ℕ × ℕ)) (k : ℕ → ℕ) (D : ℕ) (hD : 0 < D)
    (v : List ℕ) (V r : ℕ) (hV : ∀ i, v.getD i 0 ≤ V)
    (hv : ∀ i, r * v.getD i 0 ≤
      ((E.filter fun e => e.1 == i).map fun e => k e.2.1 * v.getD e.2.2 0).sum) :
    ∀ n i, ((r : ℚ) / D) ^ n * v.getD i 0 ≤ V * ((wordsIdx E n i).map (wword k D)).sum := by
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hV0 : (0 : ℚ) ≤ V := by positivity
  intro n
  induction n with
  | zero =>
    intro i
    simp only [wordsIdx, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, wword_nil,
      pow_zero, one_mul, add_zero, mul_one]
    exact_mod_cast hV i
  | succ n ih =>
    intro i
    set F := E.filter fun e => e.1 == i with hF
    have e2 : ((wordsIdx E (n + 1) i).map (wword k D)).sum =
        (F.map fun e => (k e.2.1 : ℚ) / D * ((wordsIdx E n e.2.2).map (wword k D)).sum).sum := by
      simp only [wordsIdx, weight_sum_flatMap, weight_sum_cons, hF]
    have hcast : (r : ℚ) * (v.getD i 0 : ℚ) ≤
        (F.map fun e => (k e.2.1 : ℚ) * (v.getD e.2.2 0 : ℚ)).sum := by
      have h' : ((r * v.getD i 0 : ℕ) : ℚ) ≤
          (((F.map fun e => k e.2.1 * v.getD e.2.2 0).sum : ℕ) : ℚ) := by
        exact_mod_cast hv i
      rw [cast_sum_map] at h'
      have e3 : (F.map fun e => ((k e.2.1 * v.getD e.2.2 0 : ℕ) : ℚ)) =
          F.map fun e => (k e.2.1 : ℚ) * (v.getD e.2.2 0 : ℚ) := by
        apply List.map_congr_left
        intro e _
        rw [Nat.cast_mul]
      rw [e3, Nat.cast_mul] at h'
      exact h'
    have step : ∀ e ∈ F, ((r : ℚ) / D) ^ n / D * ((k e.2.1 : ℚ) * (v.getD e.2.2 0 : ℚ)) ≤
        V * ((k e.2.1 : ℚ) / D * ((wordsIdx E n e.2.2).map (wword k D)).sum) := by
      intro e _
      have h1 := ih e.2.2
      have hk0 : (0 : ℚ) ≤ (k e.2.1 : ℚ) / D := by positivity
      calc ((r : ℚ) / D) ^ n / D * ((k e.2.1 : ℚ) * (v.getD e.2.2 0 : ℚ))
          = (k e.2.1 : ℚ) / D * (((r : ℚ) / D) ^ n * v.getD e.2.2 0) := by ring
        _ ≤ (k e.2.1 : ℚ) / D * (V * ((wordsIdx E n e.2.2).map (wword k D)).sum) :=
          mul_le_mul_of_nonneg_left h1 hk0
        _ = V * ((k e.2.1 : ℚ) / D * ((wordsIdx E n e.2.2).map (wword k D)).sum) := by ring
    have hsum := List.sum_le_sum step
    rw [List.sum_map_mul_left, List.sum_map_mul_left] at hsum
    rw [e2]
    have hr0 : (0 : ℚ) ≤ ((r : ℚ) / D) ^ n / D := by positivity
    calc ((r : ℚ) / D) ^ (n + 1) * v.getD i 0 = ((r : ℚ) / D) ^ n / D * (r * v.getD i 0) := by
          rw [pow_succ]
          ring
      _ ≤ ((r : ℚ) / D) ^ n / D * (F.map fun e => (k e.2.1 : ℚ) * (v.getD e.2.2 0 : ℚ)).sum :=
          mul_le_mul_of_nonneg_left hcast hr0
      _ ≤ _ := hsum

/-- The weight is at most `den w ^ (-(u / t))`. -/
theorem wword_le_rpow (k : ℕ → ℕ) (D u t : ℕ) (hD : 0 < D) (ht : 1 ≤ t)
    (hk : ∀ a, 1 ≤ a → a ≤ 5 → k a ^ t * (a + 1) ^ u ≤ D ^ t) (w : List ℕ)
    (hw : ∀ x ∈ w, 1 ≤ x ∧ x ≤ 5) :
    ((wword k D w : ℚ) : ℝ) ≤ (den w : ℝ) ^ (-((u : ℝ) / t)) := by
  have h := wword_den k D u t hD hk w hw
  have hR : ((wword k D w : ℚ) : ℝ) ^ t * (den w : ℝ) ^ u ≤ 1 := by exact_mod_cast h
  have hd1 : (1 : ℝ) ≤ den w := by
    exact_mod_cast (num_le_den_pos w fun x hx => (hw x hx).1).2
  have hd0 : (0 : ℝ) < den w := by linarith
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  set y : ℝ := (den w : ℝ) ^ (-((u : ℝ) / t)) with hy
  have hy0 : 0 ≤ y := by positivity
  have hyt : y ^ t * (den w : ℝ) ^ u = 1 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le, neg_mul, div_mul_cancel₀ _ ht0.ne',
      Real.rpow_neg hd0.le, Real.rpow_natCast]
    field_simp
  have hdu : (0 : ℝ) < (den w : ℝ) ^ u := by positivity
  have hle : ((wword k D w : ℚ) : ℝ) ^ t ≤ y ^ t := by
    have := hR.trans hyt.symm.le
    exact le_of_mul_le_mul_right this hdu
  have hw0 : (0 : ℝ) ≤ ((wword k D w : ℚ) : ℝ) := by exact_mod_cast wword_nonneg k D w
  exact (pow_le_pow_iff_left₀ hw0 hy0 (by omega)).mp hle

/-- The pressure at the exponent `u / t`: `(r / D) ^ n v i ≤ V ∑ den w ^ (-(u / t))`. -/
theorem wordsIdx_rpow_sum (E : List (ℕ × ℕ × ℕ)) (k : ℕ → ℕ) (D u t : ℕ) (hD : 0 < D)
    (ht : 1 ≤ t) (hlet : ∀ e ∈ E, 1 ≤ e.2.1 ∧ e.2.1 ≤ 5)
    (hk : ∀ a, 1 ≤ a → a ≤ 5 → k a ^ t * (a + 1) ^ u ≤ D ^ t)
    (v : List ℕ) (V r : ℕ) (hV : ∀ i, v.getD i 0 ≤ V)
    (hv : ∀ i, r * v.getD i 0 ≤
      ((E.filter fun e => e.1 == i).map fun e => k e.2.1 * v.getD e.2.2 0).sum) (n i : ℕ) :
    ((r : ℝ) / D) ^ n * v.getD i 0 ≤
      V * ((wordsIdx E n i).map fun w => (den w : ℝ) ^ (-((u : ℝ) / t))).sum := by
  have hq := wordsIdx_weight_sum E k D hD v V r hV hv n i
  have hR : ((((r : ℚ) / D) ^ n * v.getD i 0 : ℚ) : ℝ) ≤
      (((V : ℚ) * ((wordsIdx E n i).map (wword k D)).sum : ℚ) : ℝ) := by exact_mod_cast hq
  push_cast at hR
  rw [List.map_map] at hR
  refine le_trans hR (mul_le_mul_of_nonneg_left (List.sum_le_sum ?_) (by positivity))
  intro w hw
  exact wword_le_rpow k D u t hD ht hk w
    (wordsIdx_letters_five E hlet n i w hw)

/-- The vector facts of a certificate checked on `List.range N`. -/
theorem cert_facts (E : List (ℕ × ℕ × ℕ)) (k : ℕ → ℕ) (v : List ℕ) (N V r : ℕ)
    (hlen : v.length = N)
    (hc : (List.range N).all (fun i =>
      decide (r * v.getD i 0 ≤ ((E.filter fun e => e.1 == i).map
        fun e => k e.2.1 * v.getD e.2.2 0).sum) && decide (v.getD i 0 ≤ V)) = true) :
    (∀ i, v.getD i 0 ≤ V) ∧ ∀ i, r * v.getD i 0 ≤
      ((E.filter fun e => e.1 == i).map fun e => k e.2.1 * v.getD e.2.2 0).sum := by
  have hcheck := List.all_eq_true.mp hc
  constructor
  · intro i
    by_cases hi : i < N
    · have := hcheck i (List.mem_range.mpr hi)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.2
    · rw [List.getD_eq_default _ _ (by omega)]
      omega
  · intro i
    by_cases hi : i < N
    · have := hcheck i (List.mem_range.mpr hi)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
    · rw [List.getD_eq_default _ _ (by omega)]
      omega

/-- Distinct letters at every configuration from the check on `List.range N`. -/
theorem det_facts (E : List (ℕ × ℕ × ℕ)) (N : ℕ)
    (hd1 : (List.range N).all (fun i =>
      decide ((E.filter fun e => e.1 == i).map fun e => e.2.1).Nodup) = true)
    (hd2 : E.all (fun e => decide (e.1 < N)) = true) :
    ∀ i, ((E.filter fun e => e.1 == i).map fun e => e.2.1).Nodup := by
  intro i
  by_cases hi : i < N
  · have := List.all_eq_true.mp hd1 i (List.mem_range.mpr hi)
    simpa using this
  · have hnil : (E.filter fun e => e.1 == i) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      have := List.all_eq_true.mp hd2 e he
      simp only [decide_eq_true_eq] at this
      simp only [beq_iff_eq]
      omega
    rw [hnil]
    simp

/-- The lower weights `k a / 10 ^ 6` of `(a + 1) ^ (-21 / 20)`, `a = 1..5`. -/
def kExp (a : ℕ) : ℕ := [0, 482968, 315516, 233258, 184536, 152384].getD a 0

/-- The weights satisfy `k a ^ 20 (a + 1) ^ 21 ≤ (10 ^ 6) ^ 20`, checked by `decide` on these five
numbers. -/
theorem kExp_pow (a : ℕ) (h1 : 1 ≤ a) (h5 : a ≤ 5) :
    kExp a ^ 20 * (a + 1) ^ 21 ≤ 1000000 ^ 20 := by
  interval_cases a <;> decide +kernel

/-- The weights are at most one half, checked by `decide` on these five numbers. -/
theorem kExp_half (a : ℕ) (h1 : 1 ≤ a) (h5 : a ≤ 5) : 2 * kExp a ≤ 1000000 := by
  interval_cases a <;> decide +kernel

/-- The facts of one fixed certificate: letters in `1..5`, distinct letters at every configuration,
the bound and the vector inequality. -/
theorem cert_of_tables (Tb : List Cfg) (E : List (ℕ × ℕ × ℕ)) (N : ℕ) (v : List ℕ) (V r : ℕ)
    (hE : E.all (edgeOk Tb) = true)
    (hd : (List.range N).all (fun i =>
      decide ((E.filter fun e => e.1 == i).map fun e => e.2.1).Nodup) = true ∧
        E.all (fun e => decide (e.1 < N)) = true)
    (hlen : v.length = N)
    (hc : (List.range N).all (fun i =>
      decide (r * v.getD i 0 ≤ ((E.filter fun e => e.1 == i).map
        fun e => kExp e.2.1 * v.getD e.2.2 0).sum) && decide (v.getD i 0 ≤ V)) = true) :
    (∀ e ∈ E, 1 ≤ e.2.1 ∧ e.2.1 ≤ 5) ∧
      (∀ i, ((E.filter fun e => e.1 == i).map fun e => e.2.1).Nodup) ∧
      (∀ i, v.getD i 0 ≤ V) ∧ ∀ i, r * v.getD i 0 ≤
        ((E.filter fun e => e.1 == i).map fun e => kExp e.2.1 * v.getD e.2.2 0).sum := by
  have hE' := List.all_eq_true.mp hE
  obtain ⟨hV, hv⟩ := cert_facts E kExp v N V r hlen hc
  exact ⟨fun e he => edgeOk_letters (hE' e he), det_facts E N hd.1 hd.2, hV, hv⟩

/-- The Collatz-Wielandt vector of the class of `C*(2)` at the weights `kExp`. -/
def vecCountTwo : List ℕ := [
  83925, 600146, 184390, 273156, 953202, 953202, 625379, 953202, 1000001, 1000001,
  1000001, 1000001, 538681, 538681, 538681, 538681, 775299, 775299, 775299, 775299,
  485754, 775299, 958420, 958420, 958420, 958420, 775299, 958420, 958420, 958420,
  958420, 775299, 775299, 775299, 775299, 485754, 636156, 636156, 636156, 636156,
  636156, 636156, 636156, 636156, 636156, 636156, 636156, 636156, 636156, 636156,
  636156, 636156, 636156, 636156, 273156, 83925, 600146, 184390, 953202, 953202,
  953202, 625379, 1000001, 1000001, 1000001, 1000001, 538681, 538681, 538681, 538681]

/-- The vector inequality `∑ kExp a v j ≥ 1061119 v i` and the bound `v i ≤ 1000001`, checked by
`decide` on this one certificate. -/
theorem vec_count_ok_two : vecCountTwo.length = 70 ∧ (List.range 70).all (fun i =>
    decide (1061119 * vecCountTwo.getD i 0 ≤ ((edgesTwo.filter fun e => e.1 == i).map
      fun e => kExp e.2.1 * vecCountTwo.getD e.2.2 0).sum) &&
    decide (vecCountTwo.getD i 0 ≤ 1000001)) = true ∧ vecCountTwo.getD 0 0 = 83925 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The count at the exponent `21 / 20` for the class of `C*(2)`: for every `m ≥ 1` and `T` with
`m ^ 20 ≤ T ^ 21`, at least `83925 m / 5000005` class words read from `C*(2)` have
`den ≤ T`. -/
theorem class_count_two (m T : ℕ) (hm : 1 ≤ m) (h : m ^ 20 ≤ T ^ 21) :
    m * 83925 ≤ 5000005 * (classWords edgesTwo 0 T).card := by
  obtain ⟨hlet, hdet, hV, hv⟩ := cert_of_tables tableTwo edgesTwo 70 vecCountTwo 1000001
    1061119 edges_ok_two det_ok_two vec_count_ok_two.1 vec_count_ok_two.2.1
  have hc := class_count_law edgesTwo kExp 1000000 21 20 (by norm_num) (by norm_num)
    vecCountTwo 1000001 1061119 (by norm_num) hlet hdet kExp_pow kExp_half hV hv 0 m T hm h
  rw [vec_count_ok_two.2.2] at hc
  simpa using hc

/-- The count for the class of `C*(2)` in the form of `CountLowerBound` at `β = 21 / 20`. -/
theorem count_zero_two :
    CountLowerBound (classWords edgesTwo 0) ((83925 : ℝ) / 10000010) ((21 : ℝ) / 20) 1 := by
  have h := countLowerBound_of_law (classWords edgesTwo 0) 21 20 83925 5000005 (by norm_num)
    (by norm_num) (fun m T hm hmT => class_count_two m T hm hmT)
  convert h using 2 <;> norm_num

/-- The nonempty class words of the count are paths of the configuration graph from `C*(2)`. -/
theorem class_words_path_two (T : ℕ) : ∀ w ∈ classWords edgesTwo 0 T, w ≠ [] →
    ∃ y : Cfg, CPath loopState_two false (some (false, 1)) w y.1 y.2.2 :=
  classWords_path tableTwo edgesTwo (List.all_eq_true.mp edges_ok_two) 0 _ table_zero_two T

/-- The pressure of the class of `C*(2)` at the exponent `21 / 20`:
`∑ den w ^ (-21 / 20) ≥ (83925 / 1000001) (1061119 / 10 ^ 6) ^ n` over the words of length `n`. -/
theorem class_pressure_exponent_two (n : ℕ) :
    ((1061119 : ℝ) / 1000000) ^ n * 83925 ≤
      1000001 * ((wordsIdx edgesTwo n 0).map fun w => (den w : ℝ) ^ (-((21 : ℝ) / 20))).sum := by
  obtain ⟨hlet, -, hV, hv⟩ := cert_of_tables tableTwo edgesTwo 70 vecCountTwo 1000001
    1061119 edges_ok_two det_ok_two vec_count_ok_two.1 vec_count_ok_two.2.1
  have hp := wordsIdx_rpow_sum edgesTwo kExp 1000000 21 20 (by norm_num) (by norm_num) hlet
    kExp_pow vecCountTwo 1000001 1061119 hV hv n 0
  rw [vec_count_ok_two.2.2] at hp
  exact_mod_cast hp

/-- The Collatz-Wielandt vector of the class of `C*(3)` at the weights `kExp`. -/
def vecCountThree : List ℕ := [
  592795, 965191, 1000001, 1000001, 1000001, 1000001, 1000001, 1000001, 1000001, 710839,
  710839, 710839, 710839, 710839, 710839, 710839, 910327, 910327, 910327, 910327,
  910327, 910327, 910327, 712384, 712384, 712384, 712384, 642773, 712384, 954690,
  954690, 954690, 524653, 524653, 524653, 524653, 89423, 524653, 645185, 712384,
  954690, 954690, 954690, 712384, 712384, 712384, 712384, 642773, 524653, 645185,
  524653, 524653, 524653, 524653, 89423, 145599, 145599, 145599, 145599, 145599,
  145599, 145599, 145599, 910327, 910327, 910327, 910327, 910327, 910327, 145599,
  145599, 145599, 145599, 145599, 145599, 145599, 145599, 1000001, 1000001, 1000001,
  1000001, 1000001, 1000001, 1000001, 910327, 910327, 910327, 910327, 910327, 910327,
  710839, 710839, 710839, 710839, 710839, 710839, 710839, 910327, 910327, 910327,
  910327, 910327, 910327, 910327, 592795, 965191]

/-- The vector inequality `∑ kExp a v j ≥ 1010169 v i` and the bound `v i ≤ 1000001`, checked by
`decide` on this one certificate. -/
theorem vec_count_ok_three : vecCountThree.length = 106 ∧ (List.range 106).all (fun i =>
    decide (1010169 * vecCountThree.getD i 0 ≤ ((edgesThree.filter fun e => e.1 == i).map
      fun e => kExp e.2.1 * vecCountThree.getD e.2.2 0).sum) &&
    decide (vecCountThree.getD i 0 ≤ 1000001)) = true ∧ vecCountThree.getD 0 0 = 592795 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The count at the exponent `21 / 20` for the class of `C*(3)`: for every `m ≥ 1` and `T` with
`m ^ 20 ≤ T ^ 21`, at least `592795 m / 5000005` class words read from `C*(3)` have
`den ≤ T`. -/
theorem class_count_three (m T : ℕ) (hm : 1 ≤ m) (h : m ^ 20 ≤ T ^ 21) :
    m * 592795 ≤ 5000005 * (classWords edgesThree 0 T).card := by
  obtain ⟨hlet, hdet, hV, hv⟩ := cert_of_tables tableThree edgesThree 106 vecCountThree 1000001
    1010169 edges_ok_three det_ok_three vec_count_ok_three.1 vec_count_ok_three.2.1
  have hc := class_count_law edgesThree kExp 1000000 21 20 (by norm_num) (by norm_num)
    vecCountThree 1000001 1010169 (by norm_num) hlet hdet kExp_pow kExp_half hV hv 0 m T hm h
  rw [vec_count_ok_three.2.2] at hc
  simpa using hc

/-- The count for the class of `C*(3)` in the form of `CountLowerBound` at `β = 21 / 20`. -/
theorem count_zero_three :
    CountLowerBound (classWords edgesThree 0) ((592795 : ℝ) / 10000010) ((21 : ℝ) / 20) 1 := by
  have h := countLowerBound_of_law (classWords edgesThree 0) 21 20 592795 5000005 (by norm_num)
    (by norm_num) (fun m T hm hmT => class_count_three m T hm hmT)
  convert h using 2 <;> norm_num

/-- The nonempty class words of the count are paths of the configuration graph from `C*(3)`. -/
theorem class_words_path_three (T : ℕ) : ∀ w ∈ classWords edgesThree 0 T, w ≠ [] →
    ∃ y : Cfg, CPath loopState_three false (some (false, 2)) w y.1 y.2.2 :=
  classWords_path tableThree edgesThree (List.all_eq_true.mp edges_ok_three) 0 _ table_zero_three T

/-- The pressure of the class of `C*(3)` at the exponent `21 / 20`:
`∑ den w ^ (-21 / 20) ≥ (592795 / 1000001) (1010169 / 10 ^ 6) ^ n` over the words of length `n`. -/
theorem class_pressure_exponent_three (n : ℕ) :
    ((1010169 : ℝ) / 1000000) ^ n * 592795 ≤
      1000001 * ((wordsIdx edgesThree n 0).map fun w => (den w : ℝ) ^ (-((21 : ℝ) / 20))).sum := by
  obtain ⟨hlet, -, hV, hv⟩ := cert_of_tables tableThree edgesThree 106 vecCountThree 1000001
    1010169 edges_ok_three det_ok_three vec_count_ok_three.1 vec_count_ok_three.2.1
  have hp := wordsIdx_rpow_sum edgesThree kExp 1000000 21 20 (by norm_num) (by norm_num) hlet
    kExp_pow vecCountThree 1000001 1010169 hV hv n 0
  rw [vec_count_ok_three.2.2] at hp
  exact_mod_cast hp

/-- The Collatz-Wielandt vector of the class of `C*(4)` at the weights `kExp`. -/
def vecCountFour : List ℕ := [
  443603, 443603, 443603, 908957, 908957, 908957, 908957, 908957, 908957, 908957,
  908957, 457447, 457447, 457447, 457447, 457447, 457447, 922315, 922315, 922315,
  779951, 779951, 779951, 145285, 145285, 145285, 145285, 145285, 145285, 145285,
  145285, 908957, 491801, 234767, 234767, 234767, 234767, 234767, 640887, 329034,
  964612, 908957, 913298, 913298, 913298, 913298, 751547, 751547, 751547, 321162,
  443603, 443603, 443603, 919567, 919567, 919567, 919567, 922315, 922315, 922315,
  779951, 779951, 779951, 922315, 689275, 689275, 689275, 922315, 922315, 922315,
  922315, 145285, 145285, 145285, 145285, 145285, 145285, 145285, 145285, 862300,
  862300, 862300, 862300, 862300, 862300, 862300, 862300, 779951, 779951, 779951,
  779951, 779951, 779951, 779951, 779951, 672784, 672784, 672784, 672784, 672784,
  672784, 672784, 672784, 908957, 908957, 908957, 908957, 908957, 908957, 908957,
  908957, 739223, 739223, 739223, 739223, 739223, 1000001, 1000001, 1000001, 1000001,
  1000001, 576557, 576557, 576557, 576557, 576557, 576557, 1000001, 1000001, 1000001,
  1000001, 1000001, 739223, 739223, 739223, 739223, 739223, 540855, 540855, 540855,
  919567, 919567, 919567, 919567, 576557, 576557, 576557, 576557, 576557, 576557,
  282438, 282438, 282438, 282438, 282438, 282438, 282438, 282438, 282438, 908957,
  908957, 908957, 908957, 908957, 908957, 457447, 457447, 457447, 457447, 457447,
  457447, 282438, 282438, 282438, 282438, 282438, 282438, 282438, 282438, 282438,
  919567, 919567, 919567, 919567, 540855, 540855, 540855, 672784, 672784, 672784,
  672784, 672784, 672784, 672784, 672784, 591664, 591664, 591664, 591664, 591664,
  591664, 591664, 591664, 591664, 862300, 862300, 862300, 862300, 862300, 862300,
  862300, 862300, 922315, 922315, 922315, 922315, 922315, 689275, 689275, 689275,
  672784, 672784, 672784, 672784, 672784, 672784, 672784, 672784, 908957, 908957,
  908957, 908957, 908957, 908957, 964612, 640887, 329034, 751547, 751547, 751547,
  321162, 919567, 919567, 919567, 919567, 234767, 234767, 234767, 234767, 234767,
  491801, 779951, 779951, 779951, 779951, 779951, 779951, 779951, 779951, 591664,
  591664, 591664, 591664, 591664, 591664, 591664, 591664, 591664, 913298, 913298,
  913298, 913298]

/-- The vector inequality `∑ kExp a v j ≥ 1011742 v i` and the bound `v i ≤ 1000001`, checked by
`decide` on this one certificate. -/
theorem vec_count_ok_four : vecCountFour.length = 272 ∧ (List.range 272).all (fun i =>
    decide (1011742 * vecCountFour.getD i 0 ≤ ((edgesFour.filter fun e => e.1 == i).map
      fun e => kExp e.2.1 * vecCountFour.getD e.2.2 0).sum) &&
    decide (vecCountFour.getD i 0 ≤ 1000001)) = true ∧ vecCountFour.getD 0 0 = 443603 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The count at the exponent `21 / 20` for the class of `C*(4)`: for every `m ≥ 1` and `T` with
`m ^ 20 ≤ T ^ 21`, at least `443603 m / 5000005` class words read from `C*(4)` have
`den ≤ T`. -/
theorem class_count_four (m T : ℕ) (hm : 1 ≤ m) (h : m ^ 20 ≤ T ^ 21) :
    m * 443603 ≤ 5000005 * (classWords edgesFour 0 T).card := by
  obtain ⟨hlet, hdet, hV, hv⟩ := cert_of_tables tableFour edgesFour 272 vecCountFour 1000001
    1011742 edges_ok_four det_ok_four vec_count_ok_four.1 vec_count_ok_four.2.1
  have hc := class_count_law edgesFour kExp 1000000 21 20 (by norm_num) (by norm_num)
    vecCountFour 1000001 1011742 (by norm_num) hlet hdet kExp_pow kExp_half hV hv 0 m T hm h
  rw [vec_count_ok_four.2.2] at hc
  simpa using hc

/-- The count for the class of `C*(4)` in the form of `CountLowerBound` at `β = 21 / 20`. -/
theorem count_zero_four :
    CountLowerBound (classWords edgesFour 0) ((443603 : ℝ) / 10000010) ((21 : ℝ) / 20) 1 := by
  have h := countLowerBound_of_law (classWords edgesFour 0) 21 20 443603 5000005 (by norm_num)
    (by norm_num) (fun m T hm hmT => class_count_four m T hm hmT)
  convert h using 2 <;> norm_num

/-- The nonempty class words of the count are paths of the configuration graph from `C*(4)`. -/
theorem class_words_path_four (T : ℕ) : ∀ w ∈ classWords edgesFour 0 T, w ≠ [] →
    ∃ y : Cfg, CPath loopState_four true (some (false, 1)) w y.1 y.2.2 :=
  classWords_path tableFour edgesFour (List.all_eq_true.mp edges_ok_four) 0 _ table_zero_four T

/-- The pressure of the class of `C*(4)` at the exponent `21 / 20`:
`∑ den w ^ (-21 / 20) ≥ (443603 / 1000001) (1011742 / 10 ^ 6) ^ n` over the words of length `n`. -/
theorem class_pressure_exponent_four (n : ℕ) :
    ((1011742 : ℝ) / 1000000) ^ n * 443603 ≤
      1000001 * ((wordsIdx edgesFour n 0).map fun w => (den w : ℝ) ^ (-((21 : ℝ) / 20))).sum := by
  obtain ⟨hlet, -, hV, hv⟩ := cert_of_tables tableFour edgesFour 272 vecCountFour 1000001
    1011742 edges_ok_four det_ok_four vec_count_ok_four.1 vec_count_ok_four.2.1
  have hp := wordsIdx_rpow_sum edgesFour kExp 1000000 21 20 (by norm_num) (by norm_num) hlet
    kExp_pow vecCountFour 1000001 1011742 hV hv n 0
  rw [vec_count_ok_four.2.2] at hp
  exact_mod_cast hp

end ZarembaSeven
