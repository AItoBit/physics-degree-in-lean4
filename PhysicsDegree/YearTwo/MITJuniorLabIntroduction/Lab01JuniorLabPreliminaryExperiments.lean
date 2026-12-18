import Std

/-! # Junior Lab Preliminary Experiments -/

namespace PhysicsDegree.YearTwo.MITJuniorLabIntroduction.Lab01

/-- Subtracting photoelectric energy balances eliminates the common work function. -/
theorem photoelectricDifference (h f g w : Rat) :
    ((h*f-w)-(h*g-w))=h*(f-g) := by grind

/-- Eliminating the common slope and intercept from three photoelectric measurements tests linearity. (Topic reference, chapter PDF p. 1.) -/
theorem slopeConsistency (h f g k w : Rat) :
    ((h*f-w)-(h*g-w))*(g-k)=((h*g-w)-(h*k-w))*(f-g) := by grind

end PhysicsDegree.YearTwo.MITJuniorLabIntroduction.Lab01
