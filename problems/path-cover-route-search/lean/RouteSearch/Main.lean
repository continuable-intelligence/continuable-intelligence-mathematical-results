import RouteSearch.Statement

/-!
# The theorem
-/

set_option autoImplicit false

namespace RouteSearch

/-- A route of at most `18 * n ^ 3` slides is found with at most `14100 * (n + 1) ^ 9` ticks. -/
theorem main : Statement := fun n G hG adj hadj k hk X Y hX hY =>
  find_poly n G hG adj hadj k hk X Y hX hY

end RouteSearch
