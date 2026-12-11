import DriftMinTime.Witness

set_option autoImplicit false

/-!
# The main theorem

Part 1 is `rayMinimumTime` (Ray.lean); part 2 is `movingTargetFails` (Witness.lean).
-/

namespace DriftMinTime

/-- Both parts of the statement. -/
theorem main : Statement := ⟨rayMinimumTime, movingTargetFails⟩

end DriftMinTime
