import RidgeDepthSeparation.BallSeparation
import RidgeDepthSeparation.NetworkSeparation

set_option autoImplicit false

/-!
# The two main theorems
-/

namespace RidgeDepthSeparation

/-- Weight-free exponential separation of depth two and depth three under the uniform law on a
ball of polynomial radius. -/
theorem main : Statement := statement_of_unit_ball unit_ball_ridge_bound

/-- The lower bound for the approximation of a radial function by sums of ridge functions. -/
theorem ridge_main : RidgeStatement := ridge_uniform

end RidgeDepthSeparation
