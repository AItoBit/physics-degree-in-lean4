import Std

/-! # Introduction -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter01

/-- A common offset of reference and measurement leaves the error unchanged. -/
theorem commonOffset (r y d : Rat) : (r + d) - (y + d) = r - y := by grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter01
