import Std

/-! # Junior Lab Preliminary Experiments -/

namespace PhysicsDegree.YearTwo.MITJuniorLabIntroduction.Lab01

/-- Subtracting photoelectric energy balances eliminates the common work function. -/
theorem photoelectricDifference (h f g w : Rat) :
    ((h*f-w)-(h*g-w))=h*(f-g) := by grind

end PhysicsDegree.YearTwo.MITJuniorLabIntroduction.Lab01
