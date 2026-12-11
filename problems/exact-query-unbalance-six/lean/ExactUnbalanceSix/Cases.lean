import ExactUnbalanceSix.Main

/-! # Instances of the main theorem

Fixed instances read off `main`; they are regression guards for the statement, not evidence. The
values agree with the known ones listed in the statement notes: `k = 0` gives `n - 1`, the pair
`(k, l) = (1, n - 1)` gives `n - 2`.
-/

set_option autoImplicit false

namespace ExactUnbalanceSix

/-- The smallest case: equality of six bits needs five queries. -/
theorem equality_six : IsLeast {T | ComputesExactly (exactFn 6 0 6) T} 5 := main 6 0 (by norm_num)

/-- The pair `(k, l) = (1, n - 1)` at `n = 8`: six queries, that is `n - 2`. -/
theorem case_eight : IsLeast {T | ComputesExactly (exactFn 8 1 7) T} 6 := main 8 1 (by norm_num)

/-- The triple `(n, k, l) = (9, 1, 7)`: seven queries. -/
theorem case_nine : IsLeast {T | ComputesExactly (exactFn 9 1 7) T} 7 := main 9 1 (by norm_num)

end ExactUnbalanceSix
