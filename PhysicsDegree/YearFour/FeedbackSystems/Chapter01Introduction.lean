import Std

/-! # Introduction -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter01

/-- A common offset of reference and measurement leaves the error unchanged. -/
theorem commonOffset (r y d : Rat) : (r + d) - (y + d) = r - y := by grind

/-- Unity feedback makes the sum of tracking error and measurement
independent of an additive disturbance inside the measurement path. -/
theorem measurementDisturbance (r y noise : Rat) :
    (r - (y + noise)) + y = r - noise := by grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter01
