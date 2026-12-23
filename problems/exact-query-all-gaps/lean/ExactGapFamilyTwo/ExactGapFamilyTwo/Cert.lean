import ExactGapFamilyTwo.Relative

/-!
# Certificates of fixed bases on sign patterns

A fixed base (`H(3)`, `H(4)`, `G(5)` of `Virtual.lean`) is decided by an algorithm whose kernels are
functions of the sign pattern of the input. A certificate lists, for every step and every queried
index, weighted rank-one tables over the patterns (`Block`); the checks `chainOK` and `nonnegOK`
are rational computations on these fixed data. `solv_of_cert` turns a checked certificate into
`Solv` for every model of signs whose inputs are read through a pattern map `π`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo.Cert

/-! ### Rational data and checks -/

/-- Weighted rank-one tables over the patterns. -/
abbrev Block := List (ℚ × List ℤ)

/-- The kernel of a block at the patterns `a`, `b`. -/
def kq (W : Block) (a b : ℕ) : ℚ :=
  (W.map fun w => w.1 * ((w.2.getD a 0 : ℤ) : ℚ) * ((w.2.getD b 0 : ℤ) : ℚ)).sum

/-- The sum over the indices `j < n`. -/
def sumR (n : ℕ) (F : ℕ → ℚ) : ℚ := ((List.range n).map F).sum

/-- The state before the queries of a step. -/
def stateQ (S : List Block) (a b : ℕ) : ℚ := sumR S.length fun j => kq (S.getD j []) a b

/-- The state after the queries of a step. -/
def afterQ (sig : ℕ → ℕ → ℚ) (S : List Block) (a b : ℕ) : ℚ :=
  sumR S.length fun j => sig a j * sig b j * kq (S.getD j []) a b

/-- A property of all pairs of patterns below `P`. -/
def allPairs (P : ℕ) (p : ℕ → ℕ → Bool) : Bool :=
  (List.range P).all fun a => (List.range P).all fun b => p a b

/-- The checks of a chain of steps. -/
def chainOK (sig : ℕ → ℕ → ℚ) (n P : ℕ) (acc : ℕ → Bool) : List (List Block) → Bool
  | [] => false
  | [S] => S.length == n &&
      allPairs P fun a b => acc a == acc b || afterQ sig S a b == 0
  | S :: S' :: rest => S.length == n &&
      allPairs P (fun a b => stateQ S' a b == afterQ sig S a b) && chainOK sig n P acc (S' :: rest)

/-- The start: the state of the first step is the constant kernel `1`. -/
def startOK (P : ℕ) (S : List Block) : Bool := allPairs P fun a b => stateQ S a b == 1

/-- All weights are nonnegative. -/
def nonnegOK (Ss : List (List Block)) : Bool :=
  Ss.all fun S => S.all fun W => W.all fun w => decide (0 ≤ w.1)

theorem allPairs_spec {P : ℕ} {p : ℕ → ℕ → Bool} (h : allPairs P p = true) {a b : ℕ}
    (ha : a < P) (hb : b < P) : p a b = true := by
  unfold allPairs at h
  rw [List.all_eq_true] at h
  have h1 := h a (List.mem_range.2 ha)
  rw [List.all_eq_true] at h1
  exact h1 b (List.mem_range.2 hb)

theorem sumR_eq (n : ℕ) (F : ℕ → ℚ) : sumR n F = ∑ j ∈ Finset.range n, F j := by
  induction n with
  | zero => simp [sumR]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [sumR, List.range_succ]

/-! ### The real kernels -/

variable {X ι : Type}

theorem isGram_of_eq {K L : X → X → ℝ} (hK : IsGram K) (h : ∀ x y, L x y = K x y) : IsGram L := by
  rwa [show L = K from funext fun x => funext fun y => h x y]

/-- The real kernel of a block, read through the pattern map `π` and the factor `h`. -/
noncomputable def Kr (h : X → ℝ) (π : X → ℕ) (W : Block) (x y : X) : ℝ :=
  h x * h y * ((kq W (π x) (π y) : ℚ) : ℝ)

theorem isGram_Kr (h : X → ℝ) (π : X → ℕ) :
    ∀ W : Block, (∀ w ∈ W, 0 ≤ w.1) → IsGram (Kr h π W)
  | [], _ => isGram_of_eq isGram_zero fun x y => by simp [Kr, kq]
  | w :: W, hW => by
    have h1 : IsGram fun x y => (w.1 : ℝ) * ((h x * ((w.2.getD (π x) 0 : ℤ) : ℝ)) *
        (h y * ((w.2.getD (π y) 0 : ℤ) : ℝ))) :=
      (isGram_rank_one fun x => h x * ((w.2.getD (π x) 0 : ℤ) : ℝ)).smul
        (by exact_mod_cast hW w List.mem_cons_self)
    have h2 := isGram_Kr h π W fun v hv => hW v (List.mem_cons_of_mem w hv)
    refine isGram_of_eq (h1.add h2) fun x y => ?_
    simp only [Kr, kq, List.map_cons, List.sum_cons]
    push_cast
    ring

end ExactGapFamilyTwo.Cert

namespace ExactGapFamilyTwo.Cert

/-! ### The sign patterns of `E_k(m)` -/

/-- All sign lists of length `n` (`1` before `-1`, the first entry most significant). -/
def allSigns : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (allSigns n).map (List.cons 1) ++ (allSigns n).map (List.cons (-1))

/-- The patterns `(y_p, y_q, y_C)` of the promise `(y_p, y_q) ≠ (-1, -1)`. -/
def pats (m : ℕ) : List (List ℤ) :=
  [[1, 1], [1, -1], [-1, 1]].flatMap fun c => (allSigns m).map (c ++ ·)

/-- The sign of the index `j` (`0` the reference, `1` = `p`, `2` = `q`, `3 + l` = `c_l`). -/
def sigE (m : ℕ) (a j : ℕ) : ℚ := if j = 0 then 1 else (((pats m).getD a []).getD (j - 1) 0 : ℤ)

/-- The accepting patterns of `E_k(m)`. -/
def accE (m k : ℕ) (a : ℕ) : Bool := ((pats m).getD a []).sum == (m : ℤ) + 2 - 2 * k

end ExactGapFamilyTwo.Cert

namespace ExactGapFamilyTwo.Cert

variable {X ι : Type}

/-! ### One step over finitely many indices -/

/-- **One query whose parts `N j` (`j < n`) query the indices `e j`.** -/
theorem solv_step_range [Fintype ι] {χ : X → ι → ℝ} {f : X → Bool} (e : ℕ → Option ι) (n : ℕ)
    (N : ℕ → X → X → ℝ) (hN : ∀ j < n, IsGram (N j)) {T : ℕ}
    (h : Solv χ f T fun x y => ∑ j ∈ Finset.range n, sgn χ x (e j) * sgn χ y (e j) * N j x y) :
    Solv χ f (T + 1) fun x y => ∑ j ∈ Finset.range n, N j x y := by
  classical
  refine ⟨fun i x y => ∑ j ∈ Finset.range n, if e j = i then N j x y else 0, fun i => ?_,
    fun x y => ?_, h.of_eq fun x y => ?_⟩
  · refine isGram_sum _ _ fun j hj => ?_
    by_cases hji : e j = i
    · simpa [hji] using hN j (Finset.mem_range.1 hj)
    · simpa [hji] using (isGram_zero : IsGram fun _ _ : X => (0 : ℝ))
  · rw [Finset.sum_comm]
    simp
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp

/-! ### The chain of a certificate -/

section Chain

variable [Fintype ι] {χ : X → ι → ℝ} {f : X → Bool} (h : X → ℝ) (π : X → ℕ)
  (sig : ℕ → ℕ → ℚ) (e : ℕ → Option ι) (n P : ℕ) (acc : ℕ → Bool)

/-- The real state before the queries of a step. -/
noncomputable def Kst (S : List Block) (x y : X) : ℝ :=
  ∑ j ∈ Finset.range S.length, Kr h π (S.getD j []) x y

/-- The real state after the queries of a step. -/
noncomputable def Kaf (χ : X → ι → ℝ) (S : List Block) (x y : X) : ℝ :=
  ∑ j ∈ Finset.range S.length, sgn χ x (e j) * sgn χ y (e j) * Kr h π (S.getD j []) x y

theorem nonneg_getD {S : List Block} (hS : ∀ W ∈ S, ∀ w ∈ W, 0 ≤ w.1) (j : ℕ) :
    ∀ w ∈ S.getD j [], 0 ≤ w.1 := by
  by_cases hj : j < S.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact hS _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (not_lt.1 hj)]
    simp

theorem Kst_eq (S : List Block) (x y : X) :
    Kst h π S x y = h x * h y * (stateQ S (π x) (π y) : ℝ) := by
  simp only [Kst, Kr, stateQ, sumR_eq, Rat.cast_sum, Finset.mul_sum]

omit [Fintype ι] in
theorem Kaf_eq (hs : ∀ x, h x ≠ 0 → ∀ j < n, sgn χ x (e j) = (sig (π x) j : ℝ))
    (S : List Block) (hS : S.length = n) (x y : X) :
    Kaf h π e χ S x y = h x * h y * (afterQ sig S (π x) (π y) : ℝ) := by
  by_cases hx : h x = 0
  · simp [Kaf, Kr, hx]
  by_cases hy : h y = 0
  · simp [Kaf, Kr, hy]
  simp only [Kaf, Kr, afterQ, sumR_eq, Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < n := hS ▸ Finset.mem_range.1 hj
  rw [hs x hx j hj', hs y hy j hj']
  push_cast
  ring

theorem nonnegOK_spec {Ss : List (List Block)} (h : nonnegOK Ss = true) :
    ∀ S ∈ Ss, ∀ W ∈ S, ∀ w ∈ W, 0 ≤ w.1 := by
  intro S hS W hW w hw
  unfold nonnegOK at h
  rw [List.all_eq_true] at h
  have h1 := h S hS
  rw [List.all_eq_true] at h1
  have h2 := h1 W hW
  rw [List.all_eq_true] at h2
  exact of_decide_eq_true (h2 w hw)

/-- **The chain**: a checked certificate gives `Solv` from the state of its first step. -/
theorem solv_chain (hπ : ∀ x, h x ≠ 0 → π x < P)
    (hs : ∀ x, h x ≠ 0 → ∀ j < n, sgn χ x (e j) = (sig (π x) j : ℝ))
    (hf : ∀ x, h x ≠ 0 → f x = acc (π x)) :
    ∀ (rest : List (List Block)) (S : List Block), chainOK sig n P acc (S :: rest) = true →
      (∀ S' ∈ S :: rest, ∀ W ∈ S', ∀ w ∈ W, 0 ≤ w.1) →
      Solv χ f (rest.length + 1) (Kst h π S) := by
  intro rest
  induction rest with
  | nil =>
    intro S hc hnn
    simp only [chainOK, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hn, hp⟩ := hc
    have hN : ∀ j < S.length, IsGram (Kr h π (S.getD j [])) := fun j _ =>
      isGram_Kr h π _ (nonneg_getD (hnn S List.mem_cons_self) j)
    refine solv_step_range e S.length (fun j => Kr h π (S.getD j [])) hN ?_
    refine ⟨isGram_sum _ _ fun j hj => (hN j (Finset.mem_range.1 hj)).congr _, fun x y hxy => ?_⟩
    have e1 := Kaf_eq h π sig e n hs S hn x y
    simp only [Kaf] at e1
    beta_reduce
    rw [e1]
    by_cases hx : h x = 0
    · simp [hx]
    by_cases hy : h y = 0
    · simp [hy]
    have h1 := allPairs_spec hp (hπ x hx) (hπ y hy)
    have hne : acc (π x) ≠ acc (π y) := by rw [← hf x hx, ← hf y hy]; exact hxy
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 hne
    · rw [h1]; simp
  | cons S' rest ih =>
    intro S hc hnn
    simp only [chainOK, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hn, hp⟩, hc'⟩ := hc
    have hN : ∀ j < S.length, IsGram (Kr h π (S.getD j [])) := fun j _ =>
      isGram_Kr h π _ (nonneg_getD (hnn S List.mem_cons_self) j)
    have hS' := ih S' hc' fun S'' hS'' => hnn S'' (List.mem_cons_of_mem S hS'')
    refine solv_step_range e S.length (fun j => Kr h π (S.getD j [])) hN (hS'.of_eq fun x y => ?_)
    have e1 := Kaf_eq h π sig e n hs S hn x y
    simp only [Kaf] at e1
    rw [e1, Kst_eq]
    by_cases hx : h x = 0
    · simp [hx]
    by_cases hy : h y = 0
    · simp [hy]
    have h1 := allPairs_spec hp (hπ x hx) (hπ y hy)
    simp only [beq_iff_eq] at h1
    rw [h1]

/-- **A checked certificate decides `f` from the kernel `h x h y`.** -/
theorem solv_of_cert (hπ : ∀ x, h x ≠ 0 → π x < P)
    (hs : ∀ x, h x ≠ 0 → ∀ j < n, sgn χ x (e j) = (sig (π x) j : ℝ))
    (hf : ∀ x, h x ≠ 0 → f x = acc (π x)) (S : List Block) (rest : List (List Block))
    (hc : chainOK sig n P acc (S :: rest) = true) (h0 : startOK P S = true)
    (hnn : nonnegOK (S :: rest) = true) :
    Solv χ f (rest.length + 1) fun x y => h x * h y := by
  refine (solv_chain h π sig e n P acc hπ hs hf rest S hc (nonnegOK_spec hnn)).of_eq fun x y => ?_
  rw [Kst_eq]
  by_cases hx : h x = 0
  · simp [hx]
  by_cases hy : h y = 0
  · simp [hy]
  have h1 := allPairs_spec h0 (hπ x hx) (hπ y hy)
  simp only [beq_iff_eq] at h1
  rw [h1]
  simp

end Chain

end ExactGapFamilyTwo.Cert

namespace ExactGapFamilyTwo.Cert

variable {X ι : Type}

/-! ### The patterns of an input of `E_k(m)` -/

theorem mem_allSigns : ∀ l : List ℤ, (∀ z ∈ l, z = 1 ∨ z = -1) → l ∈ allSigns l.length
  | [], _ => by simp [allSigns]
  | z :: l, hl => by
    have ih := mem_allSigns l fun w hw => hl w (List.mem_cons_of_mem z hw)
    simp only [List.length_cons, allSigns, List.mem_append, List.mem_map]
    rcases hl z List.mem_cons_self with rfl | rfl
    · exact Or.inl ⟨l, ih, rfl⟩
    · exact Or.inr ⟨l, ih, rfl⟩

/-- The integer sign of a variable. -/
noncomputable def sz (χ : X → ι → ℝ) (x : X) (i : ι) : ℤ := if χ x i = 1 then 1 else -1

theorem sz_sign (χ : X → ι → ℝ) (x : X) (i : ι) : sz χ x i = 1 ∨ sz χ x i = -1 := by
  unfold sz
  split_ifs <;> simp

theorem sz_cast {χ : X → ι → ℝ} (hχ : IsSign χ) (x : X) (i : ι) :
    ((sz χ x i : ℤ) : ℝ) = χ x i := by
  unfold sz
  rcases hχ x i with h | h <;> norm_num [h]

/-- The pattern `(y_p, y_q, y_C)` of an input. -/
noncomputable def sv (χ : X → ι → ℝ) (p q : ι) (cl : List ι) (x : X) : List ℤ :=
  [sz χ x p, sz χ x q] ++ cl.map (sz χ x)

/-- The index of the pattern of an input. -/
noncomputable def pidx (m : ℕ) (χ : X → ι → ℝ) (p q : ι) (cl : List ι) (x : X) : ℕ :=
  (pats m).idxOf (sv χ p q cl x)

theorem sv_mem {χ : X → ι → ℝ} (hχ : IsSign χ) {p q : ι} {cl : List ι} {m : ℕ}
    (hm : cl.length = m) {x : X} (hpq : χ x p = 1 ∨ χ x q = 1) : sv χ p q cl x ∈ pats m := by
  have hrest : cl.map (sz χ x) ∈ allSigns m := by
    have h1 := mem_allSigns (cl.map (sz χ x)) fun z hz => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hz
      exact sz_sign χ x i
    rwa [List.length_map, hm] at h1
  unfold pats sv
  rw [List.mem_flatMap]
  refine ⟨[sz χ x p, sz χ x q], ?_, List.mem_map.2 ⟨_, hrest, rfl⟩⟩
  unfold sz
  rcases hpq with h | h
  · rcases hχ x q with h' | h' <;> norm_num [h, h']
  · rcases hχ x p with h' | h' <;> norm_num [h, h']

theorem getD_pidx {χ : X → ι → ℝ} (hχ : IsSign χ) {p q : ι} {cl : List ι} {m : ℕ}
    (hm : cl.length = m) {x : X} (hpq : χ x p = 1 ∨ χ x q = 1) :
    (pats m).getD (pidx m χ p q cl x) [] = sv χ p q cl x := by
  have hmem := sv_mem hχ hm hpq
  unfold pidx
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hmem), List.getElem_idxOf]

/-- The index map of `E_k(m)`: `0` the reference, `1` = `p`, `2` = `q`, `3 + l` = `c_l`. -/
def eidx (p q : ι) (cl : List ι) : ℕ → Option ι
  | 0 => none
  | 1 => some p
  | 2 => some q
  | j + 3 => cl[j]?

theorem sgn_eidx {χ : X → ι → ℝ} (hχ : IsSign χ) {p q : ι} {cl : List ι} {m : ℕ}
    (hm : cl.length = m) {x : X} (hpq : χ x p = 1 ∨ χ x q = 1) :
    ∀ j < m + 3, sgn χ x (eidx p q cl j) = (sigE m (pidx m χ p q cl x) j : ℝ) := by
  have hget := getD_pidx hχ hm hpq
  intro j hj
  match j, hj with
  | 0, _ => simp [eidx, sgn, sigE]
  | 1, _ =>
    unfold sigE
    rw [if_neg (by omega), hget]
    simp [eidx, sgn, sv, sz_cast hχ]
  | 2, _ =>
    unfold sigE
    rw [if_neg (by omega), hget]
    simp [eidx, sgn, sv, sz_cast hχ]
  | l + 3, hl =>
    have hl' : l < cl.length := by omega
    unfold sigE
    rw [if_neg (by omega), hget]
    simp [eidx, sgn, sv, List.getElem?_eq_getElem hl', sz_cast hχ]

theorem acc_pidx {χ : X → ι → ℝ} (hχ : IsSign χ) {p q : ι} {C : Finset ι} {m k : ℕ}
    (hm : C.toList.length = m) {x : X} (hpq : χ x p = 1 ∨ χ x q = 1) {f : X → Bool}
    (hfx : f x = true ↔ χ x p + χ x q + sA χ C x = (m : ℝ) + 2 - 2 * (k : ℝ)) :
    f x = accE m k (pidx m χ p q C.toList x) := by
  have hsum : (((sv χ p q C.toList x).sum : ℤ) : ℝ) = χ x p + χ x q + sA χ C x := by
    simp only [sv, List.sum_append, List.sum_cons, List.sum_nil, add_zero, Int.cast_add,
      Int.cast_list_sum, List.map_map, Function.comp_def, sz_cast hχ, sA]
    rw [Finset.sum_map_toList]
  rw [Bool.eq_iff_iff, hfx, accE, getD_pidx hχ hm hpq, beq_iff_eq, ← hsum]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    rw [h]
    push_cast
    ring

/-- **A checked certificate of `E_k(m)` gives `E_k(m)` in every model of signs.** -/
theorem baseEAll_of_cert {k m : ℕ} (Ss : List (List Block)) (hT : Ss.length = m + 1 - k)
    (hc : chainOK (sigE m) (m + 3) (pats m).length (accE m k) Ss = true)
    (h0 : startOK (pats m).length (Ss.headD []) = true) (hnn : nonnegOK Ss = true) :
    BaseEAll k m := by
  cases Ss with
  | nil => simp [chainOK] at hc
  | cons S rest =>
  intro X ι _ χ f hχ C p q r g hC _ _ _ _ _ _ hprom hacc
  classical
  have hχr : IsSign (relSign χ r) := hχ.rel r
  have hm : C.toList.length = m := by rw [Finset.length_toList, hC]
  let h : X → ℝ := fun x => g x * χ x r ^ (rest.length + 1)
  have hg : ∀ x, h x ≠ 0 → g x ≠ 0 := fun x hx => left_ne_zero_of_mul hx
  have hprom' : ∀ x, h x ≠ 0 → relSign χ r x p = 1 ∨ relSign χ r x q = 1 := by
    intro x hx
    rcases hprom x (hg x hx) with h1 | h1
    · exact Or.inl (by simp only [relSign, h1]; exact hχ.sq x r)
    · exact Or.inr (by simp only [relSign, h1]; exact hχ.sq x r)
  have key := solv_of_cert (χ := relSign χ r) (f := f) h (pidx m (relSign χ r) p q C.toList)
    (sigE m) (eidx p q C.toList) (m + 3) (pats m).length (accE m k)
    (fun x hx => List.idxOf_lt_length_of_mem (sv_mem hχr hm (hprom' x hx)))
    (fun x hx => sgn_eidx hχr hm (hprom' x hx))
    (fun x hx => acc_pidx hχr hm (hprom' x hx) (by
      rw [hacc x (hg x hx)]
      have e : relSign χ r x p + relSign χ r x q + sA (relSign χ r) C x =
          χ x r * (χ x p + χ x q + sA χ C x) := by
        simp only [relSign, sA, ← Finset.sum_mul]
        ring
      rw [e]))
    S rest hc h0 hnn
  have h1 := Solv.of_rel hχ r key
  rw [← hT]
  refine h1.of_eq fun x y => ?_
  have e1 := hχ.sq x r
  have e2 := hχ.sq y r
  calc g x * g y = g x * g y * ((χ x r * χ x r) ^ (rest.length + 1) *
        (χ y r * χ y r) ^ (rest.length + 1)) := by rw [e1, e2]; simp
    _ = (χ x r * χ y r) ^ (List.length (S :: rest)) * (h x * h y) := by
        simp only [h, List.length_cons]
        ring

end ExactGapFamilyTwo.Cert
