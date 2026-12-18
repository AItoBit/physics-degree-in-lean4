import Std

/-! # Linear Systems -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter06

/-- Superposition for a scalar linear state update with input. -/
theorem superposition (a b x y u v : Rat) :
    a * (x + y) + b * (u + v) = (a*x + b*u) + (a*y + b*v) := by grind

/-- Two steps of a linear scalar system separate the initial-state
response from the two input samples. -/
theorem twoStepResponse (a b x u v : Rat) :
    a*(a*x+b*u)+b*v = a^2*x + b*(a*u+v) := by grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter06
