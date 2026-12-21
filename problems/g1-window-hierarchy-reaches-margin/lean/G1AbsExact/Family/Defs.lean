import G1AbsExact.Family.Psd0
import G1AbsExact.Family.Algebra
import G1AbsExact.Family.Data

set_option autoImplicit false

/-!
# The family certificate: tables, coefficient matrices and the computed checks

Coordinates as in `CertK0/Defs.lean`: `e5` (window), `e10` (product state), `e11` (state, then
`w`); the Lukács matrices `A₀`, `A₁` are indexed by `Fin 22 = Fin 11 ⊕ Fin 11` read as `(v, s v)`
(`Fin.castAdd 11 i` the first copy, `Fin.natAdd 11 i` the second).

* `coefF d` (`d = 0..3`): the coefficient `L_d` of the cubic `lmi7_family` in the coordinates
  `e11`, computed as products `Aᵀ X B` (`tm`).
* `lukOK`: the four coefficient identities of the Lukács form
  `-(L₀ + s L₁ + s² L₂ + s³ L₃) - c s I = s Bᵀ A₁ B + (1 - s) Bᵀ A₀ B`, `B = [I; s I]`,
  entry by entry.
* `a0OK`, `a1OK`, `x0OK`, `xeOK`: `psdCheck0` of `A₀`, `A₁`, `X₀`, `X₀ + X₁`.
* `fconeOK (l, nn₀, nnₑ)`: `psdCheck0` of `K_σᵀ Π₀ K_σ - Nn₀` and of `K_σᵀ (Π₀ + Π₁) K_σ - Nnₑ`
  (the cone condition (9) at `s = 0` and at `s = 1`).
-/

namespace G1AbsExact.Family

open Matrix G1AbsStability G1AbsStability.ExactPsd G1AbsExact.CertK0

/-- The signed numerator `a` encoded as the natural number `2 |a| + [a < 0]`. -/
def decZ (e : ℕ) : ℤ := if e % 2 = 0 then ((e / 2 : ℕ) : ℤ) else -((e / 2 : ℕ) : ℤ)

/-- The `k`-th rational of a flat list `[e₀, d₀, e₁, d₁, …]` (encoded numerator, denominator). -/
def ofE (l : List ℕ) (k : ℕ) : ℚ := mkRat (decZ (l.getD (2 * k) 0)) (l.getD (2 * k + 1) 1)

/-- The `(i, j)` entry of a row-major table of width `w`. -/
def tab (l : List ℕ) (w : ℕ) (i j : ℕ) : ℚ := ofE l (w * i + j)

def piF0 : Fin 10 → Fin 10 → ℚ := memo2 fun i j => tab pi0L 10 i j
def piF1 : Fin 10 → Fin 10 → ℚ := memo2 fun i j => tab pi1L 10 i j
def xF0 : Fin 10 → Fin 10 → ℚ := memo2 fun i j => tab x0L 10 i j
def xF1 : Fin 10 → Fin 10 → ℚ := memo2 fun i j => tab x1L 10 i j
def a0F : Fin 22 → Fin 22 → ℚ := memo2 fun i j => tab a0L 22 i j
def a1F : Fin 22 → Fin 22 → ℚ := memo2 fun i j => tab a1L 22 i j

/-- `c`. -/
def cQ : ℚ := mkRat cP.1 cP.2

/-- `Π₀, Π₁, X₀, X₁` as matrices on the window and the product state. -/
def pi0Q : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℚ := fun x y => piF0 (e5.symm x) (e5.symm y)
def pi1Q : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℚ := fun x y => piF1 (e5.symm x) (e5.symm y)
def x0Q : Matrix (SIdx 4) (SIdx 4) ℚ := fun x y => xF0 (e10.symm x) (e10.symm y)
def x1Q : Matrix (SIdx 4) (SIdx 4) ℚ := fun x y => xF1 (e10.symm x) (e10.symm y)

/-- `Φ*, I₀, Ω*, E_Φ, E_Ω` in the coordinates `e10`/`e5` and `e11`. -/
def phiSF : Fin 10 → Fin 11 → ℚ := memo2 fun a i => phiS (e10 a) (e11 i)
def i0SF : Fin 10 → Fin 11 → ℚ := memo2 fun a i => i0S (e10 a) (e11 i)
def omSF : Fin 10 → Fin 11 → ℚ := memo2 fun a i => omegaS (e5 a) (e11 i)
def ePhiF : Fin 10 → Fin 11 → ℚ := memo2 fun a i => ePhiQ (e10 a) (e11 i)
def eOmF : Fin 10 → Fin 11 → ℚ := memo2 fun a i => eOmQ (e5 a) (e11 i)

/-- `Aᵀ X B`. -/
def tm {p q : ℕ} (A : Fin p → Fin q → ℚ) (X : Fin p → Fin p → ℚ) (B : Fin p → Fin q → ℚ) :
    Fin q → Fin q → ℚ :=
  mulF (fun a b => A b a) (mulF X B)

/-- The coefficients `L_d` of the cubic in the coordinates `e11`. -/
def coefF : Fin 4 → Fin 11 → Fin 11 → ℚ
  | 0 => memo2 fun i j => tm phiSF xF0 phiSF i j - tm i0SF xF0 i0SF i j + tm omSF piF0 omSF i j
  | 1 => memo2 fun i j => tm ePhiF xF0 phiSF i j + tm phiSF xF0 ePhiF i j +
      tm phiSF xF1 phiSF i j - tm i0SF xF1 i0SF i j +
      (tm eOmF piF0 omSF i j + tm omSF piF0 eOmF i j + tm omSF piF1 omSF i j)
  | 2 => memo2 fun i j => tm ePhiF xF0 ePhiF i j + tm ePhiF xF1 phiSF i j +
      tm phiSF xF1 ePhiF i j +
      (tm eOmF piF0 eOmF i j + tm eOmF piF1 omSF i j + tm omSF piF1 eOmF i j)
  | 3 => memo2 fun i j => tm ePhiF xF1 ePhiF i j + tm eOmF piF1 eOmF i j

/-- The four coefficient identities at the entry `(i, j)`. -/
def lukEntry (i j : Fin 11) : Bool :=
  let a0 := a0F (Fin.castAdd 11 i) (Fin.castAdd 11 j)
  let a0x := a0F (Fin.castAdd 11 i) (Fin.natAdd 11 j) + a0F (Fin.natAdd 11 i) (Fin.castAdd 11 j)
  let a0b := a0F (Fin.natAdd 11 i) (Fin.natAdd 11 j)
  let a1 := a1F (Fin.castAdd 11 i) (Fin.castAdd 11 j)
  let a1x := a1F (Fin.castAdd 11 i) (Fin.natAdd 11 j) + a1F (Fin.natAdd 11 i) (Fin.castAdd 11 j)
  let a1b := a1F (Fin.natAdd 11 i) (Fin.natAdd 11 j)
  decide (-coefF 0 i j = a0) && decide (-coefF 1 i j - (if i = j then cQ else 0) = a1 + a0x - a0) &&
    decide (-coefF 2 i j = a1x + a0b - a0x) && decide (-coefF 3 i j = a1b - a0b)

/-- The Lukács identity, all entries. -/
def lukOK : Bool := (List.finRange 11).all fun i => (List.finRange 11).all fun j => lukEntry i j

def a0OK : Bool := psdCheck0 22 (symF a0F)
def a1OK : Bool := psdCheck0 22 (symF a1F)
def x0OK : Bool := psdCheck0 10 (symF xF0)
def xeOK : Bool := psdCheck0 10 (symF fun i j => xF0 i j + xF1 i j)

/-- `c > 0`. -/
def cOK : Bool := decide (0 < cQ)

/-- The `k`-th nonnegative rational of a flat list `[n₀, d₀, n₁, d₁, …]`. -/
def ofN (l : List ℕ) (k : ℕ) : ℚ := mkRat (l.getD (2 * k) 0) (l.getD (2 * k + 1) 1)

/-- `Nn_σ` from its upper triangle (flat nonnegative pairs), in the coordinates `e5`. -/
def nnP (nn : List ℕ) (i j : Fin 10) : ℚ :=
  if i.val < j.val then ofN nn (pairIdx i j)
  else if j.val < i.val then ofN nn (pairIdx j i) else 0

/-- `K_σ` in the coordinates `e5`. -/
def kF (l : List ℕ) : Fin 10 → Fin 10 → ℚ := memo2 fun a b => kQ l (e5 a) (e5 b)

/-- `K_σᵀ Π K_σ - Nn` in the coordinates `e5`. -/
def pcP (l : List ℕ) (P : Fin 10 → Fin 10 → ℚ) (nn : List ℕ) (i j : Fin 10) : ℚ :=
  tm (kF l) P (kF l) i j - nnP nn i j

/-- `Π₀ + Π₁`. -/
def piFe : Fin 10 → Fin 10 → ℚ := memo2 fun i j => piF0 i j + piF1 i j

/-- The check of one cone at both ends. -/
def fconeOK (c : List ℕ × List ℕ × List ℕ) : Bool :=
  psdCheck0 10 (memo2 (symF (pcP c.1 piF0 c.2.1))) &&
    psdCheck0 10 (memo2 (symF (pcP c.1 piFe c.2.2)))

/-- The check of a list of cones. -/
def fconeCheck (cs : List (List ℕ × List ℕ × List ℕ)) : Bool := cs.all fconeOK

end G1AbsExact.Family
