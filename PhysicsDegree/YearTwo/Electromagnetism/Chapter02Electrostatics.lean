import Std

/-! # Electrostatics -/

namespace PhysicsDegree.YearTwo.Electromagnetism.Chapter02

/-- Adding a common potential offset leaves the voltage unchanged. -/
theorem gaugeShift (a b c : Rat) :
    (a+c)-(b+c)=a-b := by grind

/-- Electrostatic work around a closed triangle vanishes. (Topic reference, chapter PDF p. 9.) -/
theorem closedPath (q a b c : Rat) :
    q*(a-b)+q*(b-c)+q*(c-a)=0 := by grind

end PhysicsDegree.YearTwo.Electromagnetism.Chapter02
