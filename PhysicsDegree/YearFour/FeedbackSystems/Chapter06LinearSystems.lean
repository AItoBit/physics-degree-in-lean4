import Std

/-! # Linear Systems -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter06

/-- Superposition for a scalar linear state update with input. -/
theorem superposition (a b x y u v : Rat) :
    a * (x + y) + b * (u + v) = (a*x + b*u) + (a*y + b*v) := by grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter06
