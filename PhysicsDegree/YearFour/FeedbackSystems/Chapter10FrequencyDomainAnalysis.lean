import Std

/-! # Frequency Domain Analysis -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter10

/-- Squared distance of a loop response to the critical point in the complex plane. -/
theorem criticalDistance (re im : Rat) :
    (re + 1)^2 + im^2 = (re^2 + im^2) + 2*re + 1 := by grind

/-- The squared modulus of the frequency response of a cascade is
the product of the individual squared moduli. -/
theorem cascadeMagnitude (a b c d : Rat) :
    (a*c-b*d)^2 + (a*d+b*c)^2 = (a^2+b^2)*(c^2+d^2) := by grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter10
