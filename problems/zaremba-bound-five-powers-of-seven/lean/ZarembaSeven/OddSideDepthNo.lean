import ZarembaSeven.OddSideDepthSystem

set_option autoImplicit false

namespace ZarembaSeven

/-! Obstruction of the depth-one system.

* `depthOne_gap_three`: one fixed solution of `DepthOne`, class `C_C` at `r = 3` with
  `(a, b, c) = (v₃ p, v₃ f₁, v₃ L₁) = (1, 1, 1)`:
  `(p, q, f₁, L₁, f₂, L₂) = (3, 1, 3, 3, 1, 3)`; even halves `(1, 1)`, `(3, 3)`, `(1, 3)`,
  `(1, 1)` at `A'`, `A`, `B'`, `B`; odd halves `(3, 3)` at `A`, `B`; every field closed
  by `norm_num` on numerals.
* `not_dsFree`: `¬ DSFree`. The approach "`SideK` through the arithmetic system `DepthOne`
  alone" is refuted in the kernel; `SideK` itself is not refuted (`DepthOne` is a necessary system of a side
  name, not a realization of one).

Decide sites: none (no `decide`, no `interval_cases`, no `native_decide`; one fixed
instance, not evidence about any family). -/

/-- An odd left half makes the two-adic law vacuous. -/
theorem twoAdic_of_odd {s u v : ℤ} (hu : Odd u) : TwoAdic s u v := by
  intro j a b _ _ hX _
  exfalso
  rw [hX, pow_succ] at hu
  exact Int.not_even_iff_odd.mpr hu ⟨2 ^ j * a, by ring⟩

theorem gcdClosed_three : GcdClosed 3 3 3 := fun _ => ⟨fun h _ => h, fun h _ => h, fun h _ => h⟩

theorem gcdClosed_three_one : GcdClosed 3 1 1 :=
  fun _ => ⟨fun _ h => h, fun _ h => h, fun h _ => h.trans (by norm_num)⟩

theorem gcdClosed_one_one_three : GcdClosed 1 1 3 :=
  fun _ => ⟨fun h _ => h.trans (by norm_num), fun h _ => h, fun h _ => h⟩

/-- (Obstruction of `DepthOne`) The depth-one system has a solution with a gap at `r = 3`:
`(p, q, f₁, L₁, f₂, L₂) = (3, 1, 3, 3, 1, 3)` (class `C_C`, `(a, b, c) = (1, 1, 1)`), even halves
`(1, 1)`, `(3, 3)`, `(1, 3)`, `(1, 1)` at `A'`, `A`, `B'`, `B`, odd halves `(3, 3)` at `A`, `B`. -/
theorem depthOne_gap_three : DepthOne 3 1 3 3 1 3 1 1 3 3 1 3 1 1 3 3 3 3 where
  odd :=
    { pos := by norm_num
      kappa := by norm_num
      link_den := by norm_num
      link_left := by norm_num
      link_right := by norm_num
      height_left := by norm_num
      height_right := by norm_num
      upper_left := by norm_num
      upper_right := by norm_num
      gcd_left := gcdClosed_three
      gcd_right := gcdClosed_one_one_three }
  side := isCoprime_one_right
  period := ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  pos := by norm_num
  kappaP := by norm_num
  defP := by norm_num
  linkP := by norm_num
  heightP := by norm_num
  gcdP := ⟨gcdClosed_three_one, gcdClosed_three⟩
  kappaQ := by norm_num
  defQ := by norm_num
  linkQ := by norm_num
  heightQ := by norm_num
  gcdQ := ⟨gcdClosed_one_one_three, gcdClosed_three_one⟩
  cl0 := by norm_num
  cl1 := by norm_num
  kx0 := by norm_num
  kx1 := by norm_num
  heightAB := by norm_num
  gcdAB := ⟨gcdClosed_three, gcdClosed_three⟩
  two := ⟨twoAdic_of_odd ⟨1, by norm_num⟩, twoAdic_of_odd ⟨0, by norm_num⟩,
    twoAdic_of_odd ⟨0, by norm_num⟩, twoAdic_of_odd ⟨1, by norm_num⟩,
    twoAdic_of_odd ⟨0, by norm_num⟩, twoAdic_of_odd ⟨0, by norm_num⟩,
    twoAdic_of_odd ⟨1, by norm_num⟩, twoAdic_of_odd ⟨1, by norm_num⟩⟩

/-- `DSFree` fails: the system `DepthOne` alone does not exclude a gap at `r = 3`. -/
theorem not_dsFree : ¬ DSFree := fun h =>
  (h 3 1 3 3 1 3 1 1 3 3 1 3 1 1 3 3 3 3 depthOne_gap_three 3 (Or.inr rfl)).1
    ⟨by norm_num, by norm_num⟩

end ZarembaSeven
