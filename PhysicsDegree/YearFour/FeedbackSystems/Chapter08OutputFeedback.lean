import Std

/-! # Output Feedback -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter08

/-- Subtracting the observer update cancels the shared input. -/
theorem observerError (a c gain x estimate u : Rat) :
    (a*x + u) - (a*estimate + u + gain*(c*x - c*estimate)) =
    (a - gain*c)*(x - estimate) := by grind

/-- Chapter PDF p. 2, Fig. 8.1. Measurement noise enters the scalar
observation error with the negative of the correction gain. -/
theorem noisyObserver (a c gain x estimate u noise : Rat) :
    (a*x + u) - (a*estimate + u + gain*(c*x + noise - c*estimate)) =
    (a - gain*c)*(x - estimate) - gain*noise := by grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter08
