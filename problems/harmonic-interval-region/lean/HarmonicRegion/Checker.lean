import HarmonicRegion.Series

set_option autoImplicit false

namespace HarmonicRegion

/-- Evaluate a natural number before passing it on. -/
def force {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn (motive := fun _ => α) n (f 0) fun k => f (k + 1)

theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by
  cases n <;> rfl

/-- A bounded integer square root by counting; its correctness is not used. -/
def isq (v : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun h => h) fun _ ih h => bif Nat.ble ((h + 1) * (h + 1)) v then ih (h + 1) else h

/-- The inequalities which exclude every multiple of the convergent. -/
def winAt (L m q r h : ℕ) : Bool :=
  Nat.ble (h * h * (q * r * m)) (L * (2 * m - 4)) &&
    Nat.ble ((L + 1) * (2 * m + 2) + (h + 1) * (h + 1) * (q * q * m))
      ((h + 1) * (h + 1) * (q * r * m))

/-- The size test at a convergent with denominator `q` and residual `r`. -/
def win (L q r : ℕ) : Bool :=
  force (Nat.max 102 q) fun m =>
    force (isq (L * (2 * m - 4) / (q * r * m)) 100 0) fun h => winAt L m q r h

/-- The checker: it follows the Euclidean algorithm, certifies every partial quotient and applies
the size test to every convergent above the number. -/
def chk (L Q : ℕ) : ℕ → Bool → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ _ _ _ => false) fun _ ih up q r q' r' =>
    bif Nat.ble Q q' then true else
      force (r / r') fun a => force (a * q' + q) fun q'' => force (r % r') fun r'' =>
        Nat.ble 1 a && (bif up then
          win L q' r' && Nat.ble (r + q + (a + 1) * q') ((a + 1) * r')
        else Nat.ble (a * (r' + q') + q) r) && ih (!up) q' r' q'' r''

/-- The certificate for the number `sinh 1 / 6`. -/
def cert (T Q fuel : ℕ) : Bool :=
  force (serL T) fun L => force (6 * serD T) fun D => force Q fun Q =>
    chk L Q fuel false 0 D 1 L

end HarmonicRegion
