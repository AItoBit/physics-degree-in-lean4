import Std

/-! # Output Feedback -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter08

/-- Subtracting the observer update cancels the shared input. -/
theorem observerError (a c gain x estimate u : Rat) :
    (a*x + u) - (a*estimate + u + gain*(c*x - c*estimate)) =
    (a - gain*c)*(x - estimate) := by grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter08
