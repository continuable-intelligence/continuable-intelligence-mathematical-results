import G1AbsStability.ExactPsd
import G1AbsStability.LmiMatrix
import G1AbsExact.CertK0.Data

set_option autoImplicit false

/-!
# The certificate N = 5, κ = 2147/1000: index maps, matrices and the computed checks

Window length `N = 5` (`M = 4`). The three index maps are explicit (`e5`, `e10`, `e11`, each with
its inverse), so the kernel evaluates them by comparisons of numerals:
* `e5 : Fin 10 ≃ Fin 5 ⊕ Fin 5`, the window and gap coordinates `(x₀..x₄, y₀..y₄)`;
* `e10 : Fin 10 ≃ SIdx 4`, the product state `(s₀, s₁, ξx₀..ξx₃, ξy₀..ξy₃)`;
* `e11 : Fin 11 ≃ VIdx 4`, the state followed by the input `w`.

`piQ`, `xQ` are the certificate's `Π` and `X` (`piN`, `xN` are `10^12` times their entries;
found by a floating-point solver, rounded, and checked here).
For a cone entry `(l, nn)`: `lmatQ l` is `L_σ` of (3) computed from the list `l = (σ(0), …, σ(5))`
by positions (`List.idxOf` in place of `σ⁻¹`), `kQ l = diag(L_σ, L_σ)`, `nnQ nn` the symmetric
matrix with zero diagonal and upper triangle `nn / 10^12`.

The computed checks (`decide +kernel` evaluates them):
* `coneOK (l, nn)`: `psdCheck` of the symmetric part of `K_σᵀ Π K_σ - Nn_σ`;
* `lmiOK`: `psdCheck` of the symmetric part of `-L - ε I`, `L` the matrix of (7), `ε = 10^-8`;
* `xOK`: `psdCheck` of the symmetric part of `X`.
Their meaning for the real matrices is proved in `CertK0/Lower.lean`.
-/

namespace G1AbsExact.CertK0

open Matrix G1AbsStability G1AbsStability.ExactPsd

/-- `10^12`. -/
def scale : ℕ := 1000000000000

/-! ### Index maps -/

/-- `(x₀..x₄, y₀..y₄)`. -/
def e5f (a : Fin 10) : Fin 5 ⊕ Fin 5 :=
  if h : a.val < 5 then Sum.inl ⟨a.val, h⟩ else Sum.inr ⟨a.val - 5, by omega⟩

def e5g : Fin 5 ⊕ Fin 5 → Fin 10
  | Sum.inl i => ⟨i.val, by omega⟩
  | Sum.inr i => ⟨i.val + 5, by omega⟩

def e5 : Fin 10 ≃ Fin 5 ⊕ Fin 5 where
  toFun := e5f
  invFun := e5g
  left_inv a := by fin_cases a <;> rfl
  right_inv x := by
    rcases x with i | i <;> fin_cases i <;> rfl

/-- `(s₀, s₁, ξx₀..ξx₃, ξy₀..ξy₃)`. -/
def e10f (a : Fin 10) : SIdx 4 :=
  if h : a.val < 2 then Sum.inl ⟨a.val, h⟩
  else if h' : a.val < 6 then Sum.inr (Sum.inl ⟨a.val - 2, by omega⟩)
  else Sum.inr (Sum.inr ⟨a.val - 6, by omega⟩)

def e10g : SIdx 4 → Fin 10
  | Sum.inl i => ⟨i.val, by omega⟩
  | Sum.inr (Sum.inl i) => ⟨i.val + 2, by omega⟩
  | Sum.inr (Sum.inr i) => ⟨i.val + 6, by omega⟩

def e10 : Fin 10 ≃ SIdx 4 where
  toFun := e10f
  invFun := e10g
  left_inv a := by fin_cases a <;> rfl
  right_inv x := by
    rcases x with i | i | i <;> fin_cases i <;> rfl

/-- The state, then `w`. -/
def e11f (a : Fin 11) : VIdx 4 :=
  if h : a.val < 10 then Sum.inl (e10f ⟨a.val, h⟩) else Sum.inr ()

def e11g : VIdx 4 → Fin 11
  | Sum.inl x => ⟨(e10g x).val, by omega⟩
  | Sum.inr _ => 10

def e11 : Fin 11 ≃ VIdx 4 where
  toFun := e11f
  invFun := e11g
  left_inv a := by fin_cases a <;> rfl
  right_inv x := by
    rcases x with (i | i | i) | u
    all_goals first | (fin_cases i <;> rfl) | rfl

/-! ### The certificate's matrices -/

/-- `Π` on the reindexed window coordinates. -/
def piF (i j : Fin 10) : ℚ := mkRat (piN.getD (10 * i.val + j.val) 0) scale

/-- `X` on the reindexed state coordinates. -/
def xF (i j : Fin 10) : ℚ := mkRat (xN.getD (10 * i.val + j.val) 0) scale

/-- `Π` as a matrix on the window. -/
def piQ : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℚ := fun x y => piF (e5.symm x) (e5.symm y)

/-- `X` as a matrix on the product state. -/
def xQ : Matrix (SIdx 4) (SIdx 4) ℚ := fun x y => xF (e10.symm x) (e10.symm y)

/-- Position of the pair `(a, b)`, `a < b < 10`, in the upper triangle read row by row. -/
def pairIdx (a b : ℕ) : ℕ := 10 * a - a * (a + 1) / 2 + (b - a - 1)

/-- `Nn_σ` on the reindexed gap coordinates: symmetric, zero diagonal, entries `nn / 10^12`. -/
def nnF (nn : List ℕ) (i j : Fin 10) : ℚ :=
  if i.val < j.val then mkRat (nn.getD (pairIdx i j) 0) scale
  else if j.val < i.val then mkRat (nn.getD (pairIdx j i) 0) scale else 0

/-- `Nn_σ` as a matrix on the gaps. -/
def nnQ (nn : List ℕ) : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℚ :=
  fun x y => nnF nn (e5.symm x) (e5.symm y)

/-- `L_σ` of (3) from the list `l = (σ(0), …, σ(5))`: the position of a label is its index in
`l`. -/
def lmatQ (l : List ℕ) : Matrix (Fin 5) (Fin 5) ℚ := fun i k =>
  if l.idxOf 5 ≤ k.val ∧ k.val < l.idxOf i.val then 1
  else if l.idxOf i.val ≤ k.val ∧ k.val < l.idxOf 5 then -1 else 0

/-- `K_σ = diag(L_σ, L_σ)`. -/
def kQ (l : List ℕ) : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℚ :=
  Matrix.fromBlocks (lmatQ l) 0 0 (lmatQ l)

/-! ### The computed forms -/

/-- `K_σᵀ Π K_σ - Nn_σ` in the reindexed coordinates, computed as `Kᵀ (Π K)`. -/
def pcF (l : List ℕ) (nn : List ℕ) (i j : Fin 10) : ℚ :=
  mulF (fun a b => kQ l (e5 b) (e5 a)) (mulF piF (fun a b => kQ l (e5 a) (e5 b))) i j - nnF nn i j

/-- The check of one cone. -/
def coneOK (c : List ℕ × List ℕ) : Bool := psdCheck 10 (symF (pcF c.1 c.2))

/-- The check of a list of cones. -/
def coneCheck (cs : List (List ℕ × List ℕ)) : Bool := cs.all coneOK

/-- `κ = 2147/1000`. -/
def kappaQ : ℚ := 2147 / 1000

/-- `ε = 10^-8`. -/
def epsQ : ℚ := 1 / 100000000

/-- `Φ`, `I₀`, `Ω` in the reindexed coordinates. -/
def phiF (a : Fin 10) (i : Fin 11) : ℚ := phiM 4 kappaQ (e10 a) (e11 i)
def i0F (a : Fin 10) (i : Fin 11) : ℚ := i0M 4 (e10 a) (e11 i)
def omegaF (a : Fin 10) (i : Fin 11) : ℚ := omegaM 4 kappaQ (e5 a) (e11 i)

/-- `-L - ε I` in the reindexed coordinates, `L = Φᵀ X Φ - I₀ᵀ X I₀ + Ωᵀ Π Ω`. -/
def lmiF (i j : Fin 11) : ℚ :=
  -(mulF (fun a b => phiF b a) (mulF xF phiF) i j - mulF (fun a b => i0F b a) (mulF xF i0F) i j +
      mulF (fun a b => omegaF b a) (mulF piF omegaF) i j) - (if i = j then epsQ else 0)

/-- The check of the strict LMI (7). -/
def lmiOK : Bool := psdCheck 11 (symF lmiF)

/-- The check of `X ⪰ 0`. -/
def xOK : Bool := psdCheck 10 (symF xF)

end G1AbsExact.CertK0
