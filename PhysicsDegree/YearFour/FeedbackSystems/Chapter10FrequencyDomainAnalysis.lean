import Std

/-! # Frequency Domain Analysis -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter10

/-- Squared distance of a loop response to the critical point in the complex plane. -/
theorem criticalDistance (re im : Rat) :
    (re + 1)^2 + im^2 = (re^2 + im^2) + 2*re + 1 := by grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter10
