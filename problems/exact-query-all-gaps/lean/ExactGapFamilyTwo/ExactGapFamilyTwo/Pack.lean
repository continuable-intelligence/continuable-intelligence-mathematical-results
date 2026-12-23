import ExactGapFamilyTwo.CoefAsm

/-!
# Packed data of the coefficient check (K4p)

A data step of `CoefAsm.lean` carries integer vectors of very different heights: signs of a
monomial table, sparse action columns, matrices scaled by the denominator of the step, and rows
whose weights reach tens of thousands of bits. Written as list literals the data of a large base
does not elaborate. Here every integer vector is one natural number: zigzag entries of a fixed
width, least significant first, decoded in the kernel by `unpack` of `Fast.lean` (`Nat`
remainder and shift). `decD` turns a packed step into a `DStep`; the checks of `chkB` run on the
decoded data, so soundness needs no property of the decoder. `unpack_pack` states that `decV`
inverts the packing of the generator.

The check of a chain is split into one Boolean fact per step (`chkB_cons_of`, `chkB_one_of`)
and the forming check of a step into one fact per block (`blkB_of_blocks`), so that each kernel
evaluation of a large base works on one fixed block.

Decide sites (each on one fixed certificate): `unpack_pack_witness` (`decide` on the one fixed
vector `[3, -2, 0]` of width 3; a regression guard).
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo.Coef

open ExactGapFamilyTwo.Cert

/-! ### Packed vectors and their decoding -/

/-- A packed integer vector `(W, len, code)`: `len` zigzag entries of width `W` bits. -/
abbrev PVec := ℕ × ℕ × ℕ

/-- The integer vector of a packed vector. -/
def decV (p : PVec) : List ℤ := unpack p.1 p.2.1 p.2.2

/-- The pairs `(u, c)` of a flat list `[u₀, c₀, u₁, c₁, …]`. -/
def pairsOf : List ℤ → List (ℕ × ℤ)
  | u :: c :: r => (u.toNat, c) :: pairsOf r
  | _ => []

/-- A packed block: common denominator, rows (weight, packed row), packed rows of the matrix. -/
abbrev PBlk := ℕ × List (ℕ × PVec) × List PVec

/-- The data block of a packed block. -/
def decB (b : PBlk) : CBlk := (b.1, b.2.1.map fun r => ((r.1 : ℤ), decV r.2), b.2.2.map decV)

/-- A packed step: degree, packed table rows, denominator, packed blocks, packed action columns
(one flat list of pairs per column). -/
abbrev PStep := ℕ × List PVec × ℕ × List PBlk × List (List PVec)

/-- The data step of a packed step. -/
def decD (s : PStep) : DStep :=
  (s.1, s.2.1.map decV, s.2.2.1, s.2.2.2.1.map decB,
    s.2.2.2.2.map fun a => a.map fun p => pairsOf (decV p))

/-! ### Correctness of the decoding -/

/-- The zigzag code of an integer: `2 z` for `z ≥ 0`, `-2 z - 1` for `z < 0`. -/
def zz (z : ℤ) : ℕ := if 0 ≤ z then 2 * z.toNat else 2 * (-z - 1).toNat + 1

/-- The packing of a list of integers with entries of width `W` bits, least significant first. -/
def pack (W : ℕ) : List ℤ → ℕ
  | [] => 0
  | z :: zs => zz z + 2 ^ W * pack W zs

theorem unzz_zz (z : ℤ) : unzz (zz z) = z := by
  unfold unzz zz
  split_ifs <;> omega

theorem length_unpack (W : ℕ) : ∀ (P c : ℕ), (unpack W P c).length = P
  | 0, _ => rfl
  | P + 1, c => by rw [unpack, List.length_cons, length_unpack W P]

/-- **The decoding inverts the packing**: entries of width at most `W` bits are recovered. -/
theorem unpack_pack (W : ℕ) :
    ∀ zs : List ℤ, (∀ z ∈ zs, zz z < 2 ^ W) → unpack W zs.length (pack W zs) = zs
  | [], _ => rfl
  | z :: zs, h => by
    have hz : zz z < 2 ^ W := h z (List.mem_cons_self ..)
    have hp : 0 < 2 ^ W := Nat.two_pow_pos W
    rw [List.length_cons, unpack, pack]
    have e1 : (zz z + 2 ^ W * pack W zs) % Nat.pow 2 W = zz z := by
      change (zz z + 2 ^ W * pack W zs) % 2 ^ W = zz z
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
    have e2 : Nat.shiftRight (zz z + 2 ^ W * pack W zs) W = pack W zs := by
      change (zz z + 2 ^ W * pack W zs) >>> W = pack W zs
      rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hz, zero_add]
    rw [e1, e2, unzz_zz, unpack_pack W zs fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- **Regression guard** (one fixed vector): the hypothesis of `unpack_pack` is satisfiable and
the decoding of the packed vector `[3, -2, 0]` of width 3 gives it back. -/
theorem unpack_pack_witness : (∀ z ∈ ([3, -2, 0] : List ℤ), zz z < 2 ^ 3) ∧
    decV (3, 3, pack 3 [3, -2, 0]) = [3, -2, 0] := by
  decide

/-! ### The check split into one fact per step and one per block -/

section Split

variable {sgz : ℕ → ℕ → ℤ} {n P : ℕ} {acc : ℕ → Bool} {dT : ℕ} {tabT : List (List ℤ)}

/-- A step followed by another: shape, forming, actions, identity, then the rest. -/
theorem chkB_cons_of {s s' : DStep} {rest : List DStep} (hl : s.2.2.2.1.length = n)
    (hb : blkB s = true) (ha : actAllB sgz P s s'.1 s'.2.1 = true)
    (hi : eqM (smulM s.2.2.1 (sumQ s'.2.2.2.1)) (smulM s'.2.2.1 (pushAll s)) = true)
    (hr : chkB sgz n P acc dT tabT (s' :: rest) = true) :
    chkB sgz n P acc dT tabT (s :: s' :: rest) = true := by
  simp only [chkB, hl, hb, ha, hi, hr, beq_self_eq_true, Bool.and_self]

/-- The last step: shape, forming, actions into the last table, and the end check. -/
theorem chkB_one_of {s : DStep} (hl : s.2.2.2.1.length = n) (hb : blkB s = true)
    (ha : actAllB sgz P s dT tabT = true) (he : endB P acc dT tabT (pushAll s) = true) :
    chkB sgz n P acc dT tabT [s] = true := by
  simp only [chkB, hl, ha, hb, he, beq_self_eq_true, Bool.and_self]

end Split

/-- The forming check of a step from one check per block. -/
theorem blkB_of_blocks {s : DStep} {qd : ℕ} {bs : List CBlk} (hq : s.2.2.1 = qd)
    (hs : s.2.2.2.1 = bs) (h0 : 0 < qd) (h : bs.all (formB qd) = true) : blkB s = true := by
  subst hq hs
  simp only [blkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨h0, fun j hj => ?_⟩
  rw [List.getD_eq_getElem _ _ hj]
  exact List.all_eq_true.1 h _ (List.getElem_mem hj)

end ExactGapFamilyTwo.Coef
