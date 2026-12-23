import ExactGapFamilyTwo.Cert

/-!
# A faster check of a certificate: integer weights, one row of the state per pattern

`chainOK` of `Cert.lean` evaluates the state at every pair of patterns from scratch. Here a step
carries a common denominator `L` and integer numerators; for each pattern `a` the row
`b ↦ state(a, b)` is built once as a list of integers, and the rows are compared entrywise.
`chainOK_of_fast` turns the fast check into `chainOK` of the rational blocks, so the bases are
still concluded by `baseEAll_of_cert`. The packed data form (`unpack`) is decoded in the kernel by
`Nat` division and remainder.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo.Cert

/-! ### Packed data -/

/-- The integer of a zigzag code: `2 z` for `z ≥ 0`, `-2 z - 1` for `z < 0`. -/
def unzz (n : ℕ) : ℤ := if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -(((n / 2 : ℕ) : ℤ) + 1)

/-- The first `P` entries of width `W` bits of a packed code, least significant first. -/
def unpack (W : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | P + 1, c => unzz (c % Nat.pow 2 W) :: unpack W P (Nat.shiftRight c W)

/-- Integer rows: weight numerator and table over the patterns. -/
abbrev ZBlock := List (ℤ × List ℤ)

/-- A packed step `(L, rows (num, W, code))` with `P` patterns. -/
def decStep (P : ℕ) (s : ℕ × List (List (ℕ × ℕ × ℕ))) : ℕ × List ZBlock :=
  (s.1, s.2.map fun W => W.map fun r => ((r.1 : ℤ), unpack r.2.1 P r.2.2))

/-- The rational blocks of integer steps: weight `num / L`. -/
def toBlock (L : ℕ) (W : ZBlock) : Block := W.map fun w => ((w.1 : ℚ) / (L : ℚ), w.2)

/-- The certificate of a list of integer steps. -/
def toCert (Zs : List (ℕ × List ZBlock)) : List (List Block) :=
  Zs.map fun s => s.2.map (toBlock s.1)

/-! ### Integer vectors -/

/-- Entrywise sum, the shorter list padded by zeros. -/
def addV : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: addV xs ys

/-- A multiple of a list. -/
def smulV (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (c * x) :: smulV c xs

/-- Entrywise product, cut to the shorter list. -/
def mulV : List ℤ → List ℤ → List ℤ
  | x :: xs, y :: ys => (x * y) :: mulV xs ys
  | _, _ => []

/-- Entrywise equality, the shorter list padded by zeros. -/
def eqV : List ℤ → List ℤ → Bool
  | [], ys => ys.all (· == 0)
  | x :: xs, [] => x == 0 && eqV xs []
  | x :: xs, y :: ys => x == y && eqV xs ys

/-- The sum of `F j`, `j < n`. -/
def sumV (F : ℕ → List ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => addV (sumV F n) (F n)

theorem getD_addV : ∀ (xs ys : List ℤ) (b : ℕ),
    (addV xs ys).getD b 0 = xs.getD b 0 + ys.getD b 0
  | [], ys, b => by simp [addV]
  | x :: xs, [], b => by simp [addV]
  | x :: xs, y :: ys, 0 => by simp [addV]
  | x :: xs, y :: ys, b + 1 => by
    simp only [addV, List.getD_cons_succ]
    exact getD_addV xs ys b

theorem getD_smulV (c : ℤ) : ∀ (xs : List ℤ) (b : ℕ), (smulV c xs).getD b 0 = c * xs.getD b 0
  | [], b => by simp [smulV]
  | x :: xs, 0 => by simp [smulV]
  | x :: xs, b + 1 => by
    simp only [smulV, List.getD_cons_succ]
    exact getD_smulV c xs b

theorem getD_mulV : ∀ (xs ys : List ℤ) (b : ℕ),
    (mulV xs ys).getD b 0 = xs.getD b 0 * ys.getD b 0
  | [], ys, b => by simp [mulV]
  | x :: xs, [], b => by simp [mulV]
  | x :: xs, y :: ys, 0 => by simp [mulV]
  | x :: xs, y :: ys, b + 1 => by
    simp only [mulV, List.getD_cons_succ]
    exact getD_mulV xs ys b

theorem allZero_spec : ∀ (ys : List ℤ), ys.all (· == 0) = true → ∀ b, ys.getD b 0 = 0
  | [], _, b => by simp
  | y :: ys, h, b => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    cases b with
    | zero => simp [h.1]
    | succ b => simpa using allZero_spec ys h.2 b

theorem eqV_spec : ∀ (xs ys : List ℤ), eqV xs ys = true → ∀ b, xs.getD b 0 = ys.getD b 0
  | [], ys, h, b => by rw [allZero_spec ys h b]; simp
  | x :: xs, [], h, b => by
    simp only [eqV, Bool.and_eq_true, beq_iff_eq] at h
    cases b with
    | zero => simp [h.1]
    | succ b => simpa using eqV_spec xs [] h.2 b
  | x :: xs, y :: ys, h, b => by
    simp only [eqV, Bool.and_eq_true, beq_iff_eq] at h
    cases b with
    | zero => simp [h.1]
    | succ b => simpa using eqV_spec xs ys h.2 b

theorem getD_sumV (F : ℕ → List ℤ) (b : ℕ) :
    ∀ n, (sumV F n).getD b 0 = ∑ j ∈ Finset.range n, (F j).getD b 0
  | 0 => by simp [sumV]
  | n + 1 => by rw [sumV, getD_addV, getD_sumV F b n, Finset.sum_range_succ]

/-! ### Kernels of integer blocks -/

/-- The integer kernel of a block. -/
def kz (W : ZBlock) (a b : ℕ) : ℤ := (W.map fun w => w.1 * w.2.getD a 0 * w.2.getD b 0).sum

/-- The row `b ↦ kz W a b`. -/
def colV (W : ZBlock) (a : ℕ) : List ℤ :=
  W.foldr (fun w acc => addV (smulV (w.1 * w.2.getD a 0) w.2) acc) []

theorem getD_colV (W : ZBlock) (a b : ℕ) : (colV W a).getD b 0 = kz W a b := by
  induction W with
  | nil => simp [colV, kz]
  | cons w W ih =>
    have e : kz (w :: W) a b = w.1 * w.2.getD a 0 * w.2.getD b 0 + kz W a b := by simp [kz]
    rw [e, ← ih]
    simp only [colV, List.foldr_cons]
    rw [getD_addV, getD_smulV]

theorem kq_toBlock (L : ℕ) (W : ZBlock) (a b : ℕ) :
    kq (toBlock L W) a b = (kz W a b : ℚ) / L := by
  induction W with
  | nil => simp [kq, kz, toBlock]
  | cons w W ih =>
    have e1 : kq (toBlock L (w :: W)) a b =
        (w.1 : ℚ) / L * ((w.2.getD a 0 : ℤ) : ℚ) * ((w.2.getD b 0 : ℤ) : ℚ) +
          kq (toBlock L W) a b := by
      simp [kq, toBlock]
    have e2 : kz (w :: W) a b = w.1 * w.2.getD a 0 * w.2.getD b 0 + kz W a b := by simp [kz]
    rw [e1, e2, ih]
    push_cast
    ring

theorem getD_map_toBlock (L : ℕ) : ∀ (S : List ZBlock) (j : ℕ),
    (S.map (toBlock L)).getD j [] = toBlock L (S.getD j [])
  | [], j => by simp [toBlock]
  | W :: S, 0 => by simp
  | W :: S, j + 1 => by
    simp only [List.map_cons, List.getD_cons_succ]
    exact getD_map_toBlock L S j

theorem getD_range_map (P : ℕ) (g : ℕ → ℤ) {b : ℕ} (hb : b < P) :
    ((List.range P).map g).getD b 0 = g b := by
  rw [List.getD_eq_getElem _ _ (by simpa using hb)]
  simp

/-! ### The fast checks -/

section Fast

variable (sig : ℕ → ℕ → ℚ) (sgz : ℕ → ℕ → ℤ) (n P : ℕ) (acc : ℕ → Bool)

/-- The integer signs of the index `j` as a list over the patterns. -/
def sgV (j : ℕ) : List ℤ := (List.range P).map fun b => sgz b j

/-- The row of the state before the queries of a step (times `L`). -/
def stV (S : List ZBlock) (a : ℕ) : List ℤ := sumV (fun j => colV (S.getD j []) a) S.length

/-- The row of the state after the queries of a step. -/
def afV (S : List ZBlock) (a : ℕ) : List ℤ :=
  sumV (fun j => smulV (sgz a j) (mulV (sgV sgz P j) (colV (S.getD j []) a))) S.length

/-- The fast checks of a chain of integer steps. -/
def fastChain : List (ℕ × List ZBlock) → Bool
  | [] => false
  | [s] => s.2.length == n && decide (0 < s.1) &&
      (List.range P).all fun a => (List.range P).all fun b =>
        acc a == acc b || (afV sgz P s.2 a).getD b 0 == 0
  | s :: s' :: rest => s.2.length == n && decide (0 < s.1) && decide (0 < s'.1) &&
      ((List.range P).all fun a =>
        eqV (smulV (s.1 : ℤ) (stV s'.2 a)) (smulV (s'.1 : ℤ) (afV sgz P s.2 a))) &&
      fastChain (s' :: rest)

variable {sig sgz n P acc}

theorem allPairs_of {p : ℕ → ℕ → Bool} (h : ∀ a < P, ∀ b < P, p a b = true) :
    allPairs P p = true := by
  unfold allPairs
  rw [List.all_eq_true]
  intro a ha
  rw [List.all_eq_true]
  intro b hb
  exact h a (List.mem_range.1 ha) b (List.mem_range.1 hb)

theorem stateQ_toBlock (L : ℕ) (S : List ZBlock) (a b : ℕ) :
    stateQ (S.map (toBlock L)) a b = ((stV S a).getD b 0 : ℚ) / L := by
  rw [stateQ, sumR_eq, stV, getD_sumV, List.length_map]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [getD_map_toBlock, kq_toBlock, getD_colV]

theorem afterQ_toBlock (hsig : ∀ a j, sig a j = (sgz a j : ℚ)) (L : ℕ) (S : List ZBlock)
    (a : ℕ) {b : ℕ} (hb : b < P) :
    afterQ sig (S.map (toBlock L)) a b = ((afV sgz P S a).getD b 0 : ℚ) / L := by
  rw [afterQ, sumR_eq, afV, getD_sumV, List.length_map]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [getD_map_toBlock, kq_toBlock, getD_smulV, getD_mulV, getD_colV, sgV,
    getD_range_map P _ hb, hsig, hsig]
  push_cast
  ring

/-- **The fast checks give `chainOK` of the rational blocks.** -/
theorem chainOK_of_fast (hsig : ∀ a j, sig a j = (sgz a j : ℚ)) :
    ∀ Zs : List (ℕ × List ZBlock), fastChain sgz n P acc Zs = true →
      chainOK sig n P acc (toCert Zs) = true
  | [], h => by simp [fastChain] at h
  | [s], h => by
    simp only [fastChain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true] at h
    obtain ⟨⟨hn, hL⟩, hp⟩ := h
    simp only [toCert, List.map_cons, List.map_nil, chainOK, Bool.and_eq_true, beq_iff_eq,
      List.length_map]
    refine ⟨hn, allPairs_of fun a ha b hb => ?_⟩
    rcases hp a ha b hb with h1 | h1
    · simp [h1]
    · rw [afterQ_toBlock hsig _ _ _ hb, h1]
      simp
  | s :: s' :: rest, h => by
    simp only [fastChain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at h
    obtain ⟨⟨⟨⟨hn, hL⟩, hL'⟩, hp⟩, hc⟩ := h
    have ih := chainOK_of_fast hsig (s' :: rest) hc
    simp only [toCert, List.map_cons] at ih ⊢
    simp only [chainOK, Bool.and_eq_true, beq_iff_eq, List.length_map]
    refine ⟨⟨hn, allPairs_of fun a ha b hb => ?_⟩, ih⟩
    have e := eqV_spec _ _ (hp a ha) b
    rw [getD_smulV, getD_smulV] at e
    rw [beq_iff_eq, stateQ_toBlock, afterQ_toBlock hsig _ _ _ hb]
    have hL0 : (s.1 : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
    have hL0' : (s'.1 : ℚ) ≠ 0 := by exact_mod_cast hL'.ne'
    rw [div_eq_div_iff hL0' hL0]
    have e' : ((s.1 : ℤ) * (stV s'.2 a).getD b 0 : ℚ) =
        ((s'.1 : ℤ) * (afV sgz P s.2 a).getD b 0 : ℚ) := by
      exact_mod_cast e
    push_cast at e'
    linarith

end Fast

/-- The integer signs of `E_k(m)`. -/
def sgzE (m : ℕ) (a j : ℕ) : ℤ := if j = 0 then 1 else ((pats m).getD a []).getD (j - 1) 0

theorem sigE_eq (m a j : ℕ) : sigE m a j = (sgzE m a j : ℚ) := by
  unfold sigE sgzE
  split_ifs <;> simp

end ExactGapFamilyTwo.Cert
