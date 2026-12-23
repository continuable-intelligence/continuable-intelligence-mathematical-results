import ExactGapFamilyTwo.Relative
import ExactGapFamilyTwo.Nested

/-!
# The tagged level calculus

The nested kernels of `Nested.lean` with level functions that also read a tag `τ x : Θ` of each
input (for `GS(d)`: the configuration of the two signs `x_p, x_q` outside `C`). A chain of tagged
queries whose parts are Gram kernels and whose last kernel vanishes between accepting and rejecting
values decides `f` (`solv_tagChain`). Level functions are compared only on admissible values of the
sums (`Adm`), so a certificate given on the grids of sums is enough. `baseGSAll_of_tagCert` turns a
tagged certificate of `GS(d)` (numbers only: the weight `a` and the steps) into `BaseGSAll d`
through the relative model (`Solv.of_rel`) and a congruence by `x_r` (`Solv.congr`).

Main results: `onestepT`, `KerT_zero`, `KerT_congr`, `solv_tagChain`, `baseGSAll_of_tagCert`,
`tagChain_witness`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

variable {X ι Θ : Type}

/-- A tagged level function: `P (τ x) (τ y) s s'`. -/
abbrev TFun (Θ : Type) := Θ → Θ → ℝ → ℝ → ℝ

/-- The zero level function. -/
def tzero : TFun Θ := fun _ _ _ _ => 0

/-- The tagged nested kernel. -/
noncomputable def KerT [DecidableEq ι] (χ : X → ι → ℝ) (τ : X → Θ) :
    List (TFun Θ) → Finset ι → X → X → ℝ
  | [], _, _, _ => 0
  | P :: Ps, A, x, y => P (τ x) (τ y) (sA χ A x) (sA χ A y) + 1 / 2 * ∑ i ∈ A, ∑ j ∈ A,
      (χ x i - χ x j) * (χ y i - χ y j) * KerT χ τ Ps ((A.erase i).erase j) x y

/-- A tagged level: terms `(c, u, v)` with the amplitude `u(θ, s) + x_l v(θ, s)`. -/
abbrev TLevel (Θ : Type) := List (ℝ × (Θ → ℝ → ℝ) × (Θ → ℝ → ℝ))

/-- The kernel of the part of the state that queries the variable `l`. -/
noncomputable def MkT [DecidableEq ι] (χ : X → ι → ℝ) (τ : X → Θ) :
    List (TLevel Θ) → Finset ι → ι → X → X → ℝ
  | [], _, _, _, _ => 0
  | W :: Ws, A, l, x, y => (if l ∈ A then (W.map fun a =>
      a.1 * (a.2.1 (τ x) (sA χ A x) + χ x l * a.2.2 (τ x) (sA χ A x)) *
        (a.2.1 (τ y) (sA χ A y) + χ y l * a.2.2 (τ y) (sA χ A y))).sum else 0) +
      1 / 2 * ∑ i ∈ A, ∑ j ∈ A,
        (χ x i - χ x j) * (χ y i - χ y j) * MkT χ τ Ws ((A.erase i).erase j) l x y

/-- The tagged nested kernel before the query, with a carry from the previous level. -/
noncomputable def preT : ℕ → TFun Θ → List (TLevel Θ) → List (TFun Θ)
  | _, κ, [] => [κ]
  | m, κ, W :: Ws => (fun θ θ' s s' => κ θ θ' s s' + 1 / (m : ℝ) * (W.map fun a =>
      a.1 * (m * a.2.1 θ s + s * a.2.2 θ s) * (m * a.2.1 θ' s' + s' * a.2.2 θ' s')).sum) ::
      preT (m - 2) (fun θ θ' s s' =>
        1 / (m : ℝ) * (W.map fun a => a.1 * a.2.2 θ s * a.2.2 θ' s').sum) Ws

/-- The exchange of `u` and `v`: the effect of the query. -/
def swapT (W : TLevel Θ) : TLevel Θ := W.map fun a => (a.1, a.2.2, a.2.1)

/-- The identity of one tagged level. -/
theorem level_identityT (A : Finset ι) (a b : ι → ℝ) (θ θ' : Θ) (s s' : ℝ)
    (hs : s = ∑ i ∈ A, a i) (hs' : s' = ∑ i ∈ A, b i) (W : TLevel Θ) :
    ∑ l ∈ A, (W.map fun w =>
      w.1 * (w.2.1 θ s + a l * w.2.2 θ s) * (w.2.1 θ' s' + b l * w.2.2 θ' s')).sum =
      1 / (A.card : ℝ) * (W.map fun w =>
        w.1 * (A.card * w.2.1 θ s + s * w.2.2 θ s) *
          (A.card * w.2.1 θ' s' + s' * w.2.2 θ' s')).sum +
      1 / 2 * (∑ i ∈ A, ∑ j ∈ A, (a i - a j) * (b i - b j)) *
        (1 / (A.card : ℝ) * (W.map fun w => w.1 * w.2.2 θ s * w.2.2 θ' s').sum) := by
  rw [pair_sum, ← hs, ← hs']
  by_cases hA : A.card = 0
  · rw [Finset.card_eq_zero] at hA
    subst hA
    simp
  have hm : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hA
  induction W with
  | nil => simp
  | cons w W ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [ih]
    have h1 : ∑ l ∈ A, w.1 * (w.2.1 θ s + a l * w.2.2 θ s) * (w.2.1 θ' s' + b l * w.2.2 θ' s') =
        w.1 * (A.card * w.2.1 θ s * w.2.1 θ' s' + w.2.1 θ s * w.2.2 θ' s' * s' +
          w.2.2 θ s * w.2.1 θ' s' * s + w.2.2 θ s * w.2.2 θ' s' * ∑ i ∈ A, a i * b i) := by
      have : ∀ l ∈ A, w.1 * (w.2.1 θ s + a l * w.2.2 θ s) * (w.2.1 θ' s' + b l * w.2.2 θ' s') =
          w.1 * (w.2.1 θ s * w.2.1 θ' s') + w.1 * w.2.1 θ s * w.2.2 θ' s' * b l +
            w.1 * w.2.2 θ s * w.2.1 θ' s' * a l + w.1 * w.2.2 θ s * w.2.2 θ' s' * (a l * b l) :=
        fun l _ => by ring
      rw [Finset.sum_congr rfl this]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      rw [← hs, ← hs']
      ring
    rw [h1]
    field_simp
    ring

/-- **One tagged query.** The parts of the state sum up to the tagged kernel before the query. -/
theorem onestepT [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) (τ : X → Θ)
    (Ws : List (TLevel Θ)) :
    ∀ (A : Finset ι) (κ : TFun Θ) (x y : X),
      ∑ l, MkT χ τ Ws A l x y + κ (τ x) (τ y) (sA χ A x) (sA χ A y) =
        KerT χ τ (preT A.card κ Ws) A x y := by
  induction Ws with
  | nil => intro A κ x y; simp [MkT, preT, KerT]
  | cons W Ws ih =>
    intro A κ x y
    simp only [MkT, preT, KerT]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∀ i ∈ A, ∑ l, ∑ j ∈ A, (χ x i - χ x j) * (χ y i - χ y j) *
        MkT χ τ Ws ((A.erase i).erase j) l x y =
        ∑ j ∈ A, (χ x i - χ x j) * (χ y i - χ y j) *
          (KerT χ τ (preT (A.card - 2) (fun θ θ' s s' => 1 / (A.card : ℝ) *
            (W.map fun a => a.1 * a.2.2 θ s * a.2.2 θ' s').sum) Ws) ((A.erase i).erase j) x y -
            1 / (A.card : ℝ) *
              (W.map fun a => a.1 * a.2.2 (τ x) (sA χ A x) * a.2.2 (τ y) (sA χ A y)).sum) := by
      intro i hi
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← Finset.mul_sum]
      by_cases hx : χ x i - χ x j = 0
      · rw [hx]; ring
      by_cases hy : χ y i - χ y j = 0
      · rw [hy]; ring
      have hij : i ≠ j := by
        rintro rfl
        exact hx (sub_self _)
      rw [← card_erase_erase hi hj hij, ← ih, sA_erase hχ hi hj hx, sA_erase hχ hi hj hy,
        add_sub_cancel_right]
    rw [Finset.sum_congr rfl h1]
    have h2 : ∑ l, (if l ∈ A then (W.map fun a =>
        a.1 * (a.2.1 (τ x) (sA χ A x) + χ x l * a.2.2 (τ x) (sA χ A x)) *
          (a.2.1 (τ y) (sA χ A y) + χ y l * a.2.2 (τ y) (sA χ A y))).sum else 0) =
        ∑ l ∈ A, (W.map fun a =>
          a.1 * (a.2.1 (τ x) (sA χ A x) + χ x l * a.2.2 (τ x) (sA χ A x)) *
            (a.2.1 (τ y) (sA χ A y) + χ y l * a.2.2 (τ y) (sA χ A y))).sum := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h2, level_identityT A (χ x) (χ y) (τ x) (τ y) (sA χ A x) (sA χ A y) rfl rfl W]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring

theorem isGram_MkT [DecidableEq ι] (χ : X → ι → ℝ) (τ : X → Θ) (Ws : List (TLevel Θ))
    (hW : ∀ W ∈ Ws, ∀ a ∈ W, 0 ≤ a.1) :
    ∀ (A : Finset ι) (l : ι), IsGram (MkT χ τ Ws A l) := by
  induction Ws with
  | nil => intro A l; exact isGram_zero
  | cons W Ws ih =>
    intro A l
    refine IsGram.add (K := fun x y => if l ∈ A then (W.map fun a =>
      a.1 * (a.2.1 (τ x) (sA χ A x) + χ x l * a.2.2 (τ x) (sA χ A x)) *
        (a.2.1 (τ y) (sA χ A y) + χ y l * a.2.2 (τ y) (sA χ A y))).sum else 0) ?_ ?_
    · by_cases hl : l ∈ A
      · simp only [if_pos hl]
        have := isGram_list (W.map fun a => fun x y =>
          a.1 * (a.2.1 (τ x) (sA χ A x) + χ x l * a.2.2 (τ x) (sA χ A x)) *
            (a.2.1 (τ y) (sA χ A y) + χ y l * a.2.2 (τ y) (sA χ A y))) (by
          intro K hK
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hK
          have h1 := (isGram_rank_one fun x =>
            a.2.1 (τ x) (sA χ A x) + χ x l * a.2.2 (τ x) (sA χ A x)).smul
              (hW W List.mem_cons_self a ha)
          simpa only [mul_assoc] using h1)
        simpa only [List.map_map, Function.comp_def] using this
      · simp only [if_neg hl]
        exact isGram_zero
    · refine (isGram_sum A _ fun i _ => isGram_sum A _ fun j _ => ?_).smul (by norm_num)
      exact (ih (fun V hV => hW V (List.mem_cons_of_mem _ hV)) _ l).congr fun x => χ x i - χ x j

theorem MkT_swap [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) (τ : X → Θ)
    (Ws : List (TLevel Θ)) :
    ∀ (A : Finset ι) (l : ι) (x y : X),
      χ x l * χ y l * MkT χ τ Ws A l x y = MkT χ τ (Ws.map swapT) A l x y := by
  induction Ws with
  | nil => intro A l x y; simp [MkT]
  | cons W Ws ih =>
    intro A l x y
    simp only [MkT, List.map_cons, swapT, List.map_map, Function.comp_def]
    rw [mul_add]
    congr 1
    · by_cases hl : l ∈ A
      · simp only [if_pos hl]
        rw [← List.sum_map_mul_left]
        congr 1
        refine List.map_congr_left fun a _ => ?_
        have hx := hχ.sq x l
        have hy := hχ.sq y l
        have e : χ x l * χ y l * (a.1 * (a.2.1 (τ x) (sA χ A x) + χ x l * a.2.2 (τ x) (sA χ A x)) *
            (a.2.1 (τ y) (sA χ A y) + χ y l * a.2.2 (τ y) (sA χ A y))) =
            a.1 * (χ x l * a.2.1 (τ x) (sA χ A x) + (χ x l * χ x l) * a.2.2 (τ x) (sA χ A x)) *
              (χ y l * a.2.1 (τ y) (sA χ A y) + (χ y l * χ y l) * a.2.2 (τ y) (sA χ A y)) := by
          ring
        rw [e, hx, hy]
        ring
      · simp [if_neg hl]
    · rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← ih]
      ring

/-! ### Sums of level lists and multiplication by a tag sign -/

/-- The levelwise sum of two level lists (the shorter one padded by zero). -/
def addL : List (TFun Θ) → List (TFun Θ) → List (TFun Θ)
  | [], Qs => Qs
  | P :: Ps, [] => P :: Ps
  | P :: Ps, Q :: Qs => (fun θ θ' s s' => P θ θ' s s' + Q θ θ' s s') :: addL Ps Qs

/-- A level function multiplied by a function of the tags on both sides. -/
def mulT (c : Θ → ℝ) (P : TFun Θ) : TFun Θ := fun θ θ' s s' => c θ * c θ' * P θ θ' s s'

theorem KerT_addL [DecidableEq ι] (χ : X → ι → ℝ) (τ : X → Θ) :
    ∀ (Ps Qs : List (TFun Θ)) (A : Finset ι) (x y : X),
      KerT χ τ (addL Ps Qs) A x y = KerT χ τ Ps A x y + KerT χ τ Qs A x y
  | [], Qs, A, x, y => by simp [addL, KerT]
  | P :: Ps, [], A, x, y => by simp [addL, KerT]
  | P :: Ps, Q :: Qs, A, x, y => by
    simp only [addL, KerT, KerT_addL χ τ Ps Qs, mul_add, Finset.sum_add_distrib]
    ring

theorem KerT_mulT [DecidableEq ι] (χ : X → ι → ℝ) (τ : X → Θ) (c : Θ → ℝ) :
    ∀ (Ps : List (TFun Θ)) (A : Finset ι) (x y : X),
      KerT χ τ (Ps.map (mulT c)) A x y = c (τ x) * c (τ y) * KerT χ τ Ps A x y
  | [], A, x, y => by simp [KerT]
  | P :: Ps, A, x, y => by
    simp only [List.map_cons, KerT, mulT, KerT_mulT χ τ c Ps, mul_add]
    congr 1
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### Admissible values: congruence and the end lemma -/

/-- `s` is a sum of `m` signs. -/
def Adm (m : ℕ) (s : ℝ) : Prop := ∃ k : ℕ, k ≤ m ∧ s = 2 * k - m

theorem adm_sA {χ : X → ι → ℝ} (hχ : IsSign χ) (A : Finset ι) (x : X) :
    Adm A.card (sA χ A x) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp [sA]⟩
  | insert a A ha ih =>
    obtain ⟨k, hk, hs⟩ := ih
    have e : sA χ (insert a A) x = χ x a + sA χ A x := Finset.sum_insert ha
    rw [e, Finset.card_insert_of_notMem ha, hs]
    rcases hχ x a with h | h
    · exact ⟨k + 1, by omega, by rw [h]; push_cast; ring⟩
    · exact ⟨k, by omega, by rw [h]; push_cast; ring⟩

/-- **The end lemma.** A tagged kernel vanishes at `x, y` when every level vanishes at the
admissible values of a relation `Q` that holds at the sums of `x, y`. -/
theorem KerT_zero [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) (τ : X → Θ) (x y : X)
    (Q : ℝ → ℝ → Prop) :
    ∀ (Ps : List (TFun Θ)) (A : Finset ι), Q (sA χ A x) (sA χ A y) →
      (∀ (j : ℕ) (s s' : ℝ), Adm (A.card - 2 * j) s → Adm (A.card - 2 * j) s' → Q s s' →
        Ps.getD j tzero (τ x) (τ y) s s' = 0) →
      KerT χ τ Ps A x y = 0
  | [], _, _, _ => rfl
  | P :: Ps, A, hQ, h => by
    have h0 := h 0 _ _ (adm_sA hχ A x) (adm_sA hχ A y) hQ
    simp only [List.getD_cons_zero] at h0
    simp only [KerT, h0, zero_add]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_)
    by_cases hx : χ x i - χ x j = 0
    · rw [hx]; ring
    by_cases hy : χ y i - χ y j = 0
    · rw [hy]; ring
    have hij : i ≠ j := by
      rintro rfl
      exact hx (sub_self _)
    refine mul_eq_zero_of_right _ (KerT_zero hχ τ x y Q Ps _ ?_ fun k s s' hs hs' hq => ?_)
    · rw [sA_erase hχ hi hj hx, sA_erase hχ hi hj hy]
      exact hQ
    · rw [card_erase_erase hi hj hij] at hs hs'
      have e : A.card - 2 - 2 * k = A.card - 2 * (k + 1) := by omega
      rw [e] at hs hs'
      simpa only [List.getD_cons_succ] using h (k + 1) s s' hs hs' hq

/-- **Congruence on admissible values.** -/
theorem KerT_congr [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) (τ : X → Θ) (x y : X) :
    ∀ (Ps Qs : List (TFun Θ)) (A : Finset ι),
      (∀ (j : ℕ) (s s' : ℝ), Adm (A.card - 2 * j) s → Adm (A.card - 2 * j) s' →
        Ps.getD j tzero (τ x) (τ y) s s' = Qs.getD j tzero (τ x) (τ y) s s') →
      KerT χ τ Ps A x y = KerT χ τ Qs A x y
  | [], Qs, A, h => (KerT_zero hχ τ x y (fun _ _ => True) Qs A trivial
      fun j s s' hs hs' _ => by rw [← h j s s' hs hs']; rfl).symm
  | P :: Ps, [], A, h => KerT_zero hχ τ x y (fun _ _ => True) (P :: Ps) A trivial
      fun j s s' hs hs' _ => by rw [h j s s' hs hs']; rfl
  | P :: Ps, Q :: Qs, A, h => by
    have h0 := h 0 _ _ (adm_sA hχ A x) (adm_sA hχ A y)
    simp only [List.getD_cons_zero] at h0
    simp only [KerT, h0]
    congr 2
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    by_cases hx : χ x i - χ x j = 0
    · rw [hx]; ring
    by_cases hy : χ y i - χ y j = 0
    · rw [hy]; ring
    have hij : i ≠ j := by
      rintro rfl
      exact hx (sub_self _)
    congr 1
    refine KerT_congr hχ τ x y Ps Qs _ fun k s s' hs hs' => ?_
    rw [card_erase_erase hi hj hij] at hs hs'
    have e : A.card - 2 - 2 * k = A.card - 2 * (k + 1) := by omega
    rw [e] at hs hs'
    simpa only [List.getD_cons_succ] using h (k + 1) s s' hs hs'

/-- A level function that is a Gram kernel on `Θ × ℝ`. -/
def LevelGram (P : TFun Θ) : Prop := IsGram fun z w : Θ × ℝ => P z.1 w.1 z.2 w.2

theorem isGram_KerT [DecidableEq ι] (χ : X → ι → ℝ) (τ : X → Θ) :
    ∀ (Ps : List (TFun Θ)), (∀ P ∈ Ps, LevelGram P) → ∀ A : Finset ι, IsGram (KerT χ τ Ps A)
  | [], _, _ => isGram_zero
  | P :: Ps, h, A => by
    refine IsGram.add (K := fun x y => P (τ x) (τ y) (sA χ A x) (sA χ A y)) ?_ ?_
    · obtain ⟨V, _, v, hv⟩ := h P List.mem_cons_self
      exact ⟨V, inferInstance, fun x => v (τ x, sA χ A x),
        fun x y => hv (τ x, sA χ A x) (τ y, sA χ A y)⟩
    · refine (isGram_sum A _ fun i _ => isGram_sum A _ fun j _ => ?_).smul (by norm_num)
      exact (isGram_KerT χ τ Ps (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)) _).congr
        fun x => χ x i - χ x j

/-! ### Chains of tagged queries -/

/-- One tagged query: the idle part `N`, the parts `Pp`, `Pq` of the two signs read through the
tag, and the levels `W` of the queries of the variables of `C`. -/
structure TStep (Θ : Type) where
  /-- the idle part -/
  N : List (TFun Θ)
  /-- the part of the query of `p` -/
  Pp : List (TFun Θ)
  /-- the part of the query of `q` -/
  Pq : List (TFun Θ)
  /-- the levels of the queries of `C` -/
  W : List (TLevel Θ)

/-- Gram parts and nonnegative weights. -/
def TStep.Valid (st : TStep Θ) : Prop :=
  (∀ P ∈ st.N, LevelGram P) ∧ (∀ P ∈ st.Pp, LevelGram P) ∧ (∀ P ∈ st.Pq, LevelGram P) ∧
    ∀ W ∈ st.W, ∀ a ∈ W, 0 ≤ a.1

/-- The kernel before the query, as levels. -/
noncomputable def preS (n : ℕ) (st : TStep Θ) : List (TFun Θ) :=
  addL st.N (addL st.Pp (addL st.Pq (preT n tzero st.W)))

/-- The kernel after the query, as levels. -/
noncomputable def postS (n : ℕ) (cp cq : Θ → ℝ) (st : TStep Θ) : List (TFun Θ) :=
  addL st.N (addL (st.Pp.map (mulT cp))
    (addL (st.Pq.map (mulT cq)) (preT n tzero (st.W.map swapT))))

/-- Two level lists agree on the admissible values of a set of `n` variables. -/
def AgreeOn (n : ℕ) (Ps Qs : List (TFun Θ)) : Prop :=
  ∀ (j : ℕ) (θ θ' : Θ) (s s' : ℝ), Adm (n - 2 * j) s → Adm (n - 2 * j) s' →
    Ps.getD j tzero θ θ' s s' = Qs.getD j tzero θ θ' s s'

/-- Every query of the chain splits the current kernel. -/
def ChainOK (n : ℕ) (cp cq : Θ → ℝ) : List (TFun Θ) → List (TStep Θ) → Prop
  | _, [] => True
  | Ps, st :: sts => AgreeOn n Ps (preS n st) ∧ ChainOK n cp cq (postS n cp cq st) sts

/-- The last kernel of the chain. -/
noncomputable def finalS (n : ℕ) (cp cq : Θ → ℝ) : List (TFun Θ) → List (TStep Θ) → List (TFun Θ)
  | Ps, [] => Ps
  | _, st :: sts => finalS n cp cq (postS n cp cq st) sts

/-- Every level vanishes between an accepting and a rejecting admissible value. -/
def EndOK (n : ℕ) (acc : Θ → ℝ → Prop) (Ps : List (TFun Θ)) : Prop :=
  ∀ (j : ℕ) (θ θ' : Θ) (s s' : ℝ), Adm (n - 2 * j) s → Adm (n - 2 * j) s' →
    ¬(acc θ s ↔ acc θ' s') → Ps.getD j tzero θ θ' s s' = 0

theorem isGram_postS [Finite ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) (τ : X → Θ)
    (cp cq : Θ → ℝ) (C : Finset ι) (st : TStep Θ) (hV : st.Valid) :
    IsGram (KerT χ τ (postS C.card cp cq st) C) := by
  have := Fintype.ofFinite ι
  obtain ⟨hN, hPp, hPq, hW⟩ := hV
  have e : KerT χ τ (postS C.card cp cq st) C = fun x y =>
      KerT χ τ st.N C x y + (cp (τ x) * cp (τ y) * KerT χ τ st.Pp C x y +
        (cq (τ x) * cq (τ y) * KerT χ τ st.Pq C x y +
          ∑ l, MkT χ τ (st.W.map swapT) C l x y)) := by
    funext x y
    rw [postS, KerT_addL, KerT_addL, KerT_addL, KerT_mulT, KerT_mulT,
      ← onestepT hχ τ (st.W.map swapT) C tzero x y]
    simp [tzero]
  rw [e]
  refine (isGram_KerT χ τ _ hN C).add (((isGram_KerT χ τ _ hPp C).congr _).add
    (((isGram_KerT χ τ _ hPq C).congr _).add (isGram_sum Finset.univ _ fun l _ => ?_)))
  refine isGram_MkT χ τ _ (fun V hV a ha => ?_) C l
  obtain ⟨V', hV', rfl⟩ := List.mem_map.1 hV
  obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
  exact hW V' hV' a' ha'

/-- **Soundness of the tagged level calculus.** -/
theorem solv_tagChain [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ) {f : X → Bool}
    (τ : X → Θ) (cp cq : Θ → ℝ) (acc : Θ → ℝ → Prop) (C : Finset ι) (p q : ι) (g : X → ℝ)
    (hτ : ∀ x, g x ≠ 0 → χ x p = cp (τ x) ∧ χ x q = cq (τ x))
    (hf : ∀ x, g x ≠ 0 → (f x = true ↔ acc (τ x) (sA χ C x))) :
    ∀ (sts : List (TStep Θ)) (Ps : List (TFun Θ)), (∀ st ∈ sts, st.Valid) →
      IsGram (fun x y => g x * g y * KerT χ τ Ps C x y) → ChainOK C.card cp cq Ps sts →
      EndOK C.card acc (finalS C.card cp cq Ps sts) →
      Solv χ f sts.length (fun x y => g x * g y * KerT χ τ Ps C x y)
  | [], Ps, _, hG, _, hE => by
    refine ⟨hG, fun x y hxy => ?_⟩
    by_cases hx : g x = 0
    · simp [hx]
    by_cases hy : g y = 0
    · simp [hy]
    refine mul_eq_zero_of_right _ (KerT_zero hχ τ x y
      (fun s s' => ¬(acc (τ x) s ↔ acc (τ y) s')) Ps C ?_ fun j s s' hs hs' hq =>
        hE j _ _ s s' hs hs' hq)
    intro hiff
    exact hxy (Bool.eq_iff_iff.2 ((hf x hx).trans (hiff.trans (hf y hy).symm)))
  | st :: sts, Ps, hV, hG, hC, hE => by
    obtain ⟨hA, hC'⟩ := hC
    have hst := hV st List.mem_cons_self
    obtain ⟨hN, hPp, hPq, hW⟩ := hst
    rw [List.length_cons]
    refine ⟨fun i x y => match i with
      | none => g x * g y * KerT χ τ st.N C x y
      | some l => g x * g y * ((if l = p then KerT χ τ st.Pp C x y else 0) +
          (if l = q then KerT χ τ st.Pq C x y else 0) + MkT χ τ st.W C l x y),
      fun i => ?_, fun x y => ?_, ?_⟩
    · cases i with
      | none => exact (isGram_KerT χ τ _ hN C).congr g
      | some l =>
        refine (IsGram.add (IsGram.add ?_ ?_) (isGram_MkT χ τ _ hW C l)).congr g
        · by_cases h : l = p
          · simpa only [if_pos h] using isGram_KerT χ τ _ hPp C
          · simpa only [if_neg h] using (isGram_zero : IsGram fun _ _ : X => (0 : ℝ))
        · by_cases h : l = q
          · simpa only [if_pos h] using isGram_KerT χ τ _ hPq C
          · simpa only [if_neg h] using (isGram_zero : IsGram fun _ _ : X => (0 : ℝ))
    · have e1 := KerT_congr hχ τ x y Ps (preS C.card st) C
        fun j s s' hs hs' => hA j _ _ s s' hs hs'
      have e2 := onestepT hχ τ st.W C tzero x y
      rw [preS, KerT_addL, KerT_addL, KerT_addL, ← e2] at e1
      rw [Fintype.sum_option]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [e1]
      simp only [tzero]
      ring
    · have hG' : IsGram fun x y => g x * g y * KerT χ τ (postS C.card cp cq st) C x y :=
        (isGram_postS hχ τ cp cq C st ⟨hN, hPp, hPq, hW⟩).congr g
      refine (solv_tagChain hχ τ cp cq acc C p q g hτ hf sts _
        (fun st' h' => hV st' (List.mem_cons_of_mem _ h')) hG' hC' hE).of_eq fun x y => ?_
      have e3 := onestepT hχ τ (st.W.map swapT) C tzero x y
      rw [Fintype.sum_option]
      simp only [sgn, one_mul]
      have e4 : ∀ l, χ x l * χ y l * (g x * g y * ((if l = p then KerT χ τ st.Pp C x y else 0) +
          (if l = q then KerT χ τ st.Pq C x y else 0) + MkT χ τ st.W C l x y)) =
          g x * g y * ((if l = p then χ x p * χ y p * KerT χ τ st.Pp C x y else 0) +
            (if l = q then χ x q * χ y q * KerT χ τ st.Pq C x y else 0) +
              MkT χ τ (st.W.map swapT) C l x y) := fun l => by
        rw [← MkT_swap hχ τ st.W C l x y]
        split_ifs with h1 h2 h2 <;> subst_vars <;> ring
      rw [Finset.sum_congr rfl fun l _ => e4 l]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [postS, KerT_addL, KerT_addL, KerT_addL, KerT_mulT, KerT_mulT, ← e3]
      by_cases hx : g x = 0
      · simp [hx]
      by_cases hy : g y = 0
      · simp [hy]
      rw [(hτ x hx).1, (hτ x hx).2, (hτ y hy).1, (hτ y hy).2]
      simp only [tzero]
      ring

/-! ### Satisfiability witness -/

/-- The sign of a Boolean: `true ↦ 1`, `false ↦ -1`. -/
def bsgn (b : Bool) : ℝ := if b then 1 else -1

/-- The one-variable model of the witness. -/
def wχ : Bool → Fin 1 → ℝ := fun x _ => bsgn x

/-- **Satisfiability witness of `solv_tagChain`** (a regression guard, not evidence): every
hypothesis holds at one fixed instance with one query (tag = the sign of `p`, state `1`, split
`1/2` idle and `1/2` on `p`, last kernel `1/2 + 1/2 x_p y_p`, zero across `x_p`). No `decide`. -/
theorem tagChain_witness :
    Solv wχ (fun x => x) 1 (fun x y => (1 : ℝ) * 1 *
      KerT wχ id [fun _ _ _ _ => (1 : ℝ)] (∅ : Finset (Fin 1)) x y) := by
  have hχ : IsSign wχ := fun x _ => by cases x <;> simp [wχ, bsgn]
  have hg : LevelGram (Θ := Bool) (fun _ _ _ _ => (1 / 2 : ℝ)) :=
    ⟨Unit, inferInstance, fun _ _ => Real.sqrt (1 / 2), fun _ _ => by
      rw [Fintype.sum_unique, Real.mul_self_sqrt (by norm_num)]⟩
  refine solv_tagChain hχ id bsgn bsgn (fun θ _ => θ = true) ∅ 0 0 (fun _ => 1)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => Iff.rfl)
    [⟨[fun _ _ _ _ => 1 / 2], [fun _ _ _ _ => 1 / 2], [], []⟩] _ ?_ ?_ ?_ ?_
  · intro st hst
    rw [List.mem_singleton] at hst
    subst hst
    refine ⟨fun P hP => ?_, fun P hP => ?_, fun P hP => by simp at hP, fun W hW => by simp at hW⟩
    · rw [List.mem_singleton.1 hP]; exact hg
    · rw [List.mem_singleton.1 hP]; exact hg
  · have e : (fun x y : Bool => (1 : ℝ) * 1 *
        KerT wχ id [fun _ _ _ _ => (1 : ℝ)] (∅ : Finset (Fin 1)) x y) =
        fun x y => (fun _ : Bool => (1 : ℝ)) x * (fun _ : Bool => (1 : ℝ)) y := by
      funext x y
      simp [KerT]
    rw [e]
    exact isGram_rank_one _
  · refine ⟨fun j θ θ' s s' _ _ => ?_, trivial⟩
    cases j with
    | zero => simp [preS, addL, preT, tzero]; norm_num
    | succ j => simp [preS, addL, preT]
  · intro j θ θ' s s' _ _ h
    cases j with
    | zero =>
      cases θ <;> cases θ' <;>
        simp_all [finalS, postS, addL, mulT, preT, tzero, bsgn]
    | succ j => simp [finalS, postS, addL, preT, tzero]

end ExactGapFamilyTwo
