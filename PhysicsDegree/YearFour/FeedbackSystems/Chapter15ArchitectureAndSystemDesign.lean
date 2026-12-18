import Std

/-! # Architecture and System Design -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter15

/-- In a two-degree-of-freedom loop feedforward changes the reference numerator. -/
theorem feedforward (p f k r y : Rat) (h : y = p*(f*r + k*(r-y))) :
    (1 + p*k)*y = p*(f+k)*r := by grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter15
