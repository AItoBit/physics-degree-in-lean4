import Std

/-! # Electrostatics -/

namespace PhysicsDegree.YearTwo.Electromagnetism.Chapter02

/-- Adding a common potential offset leaves the voltage unchanged. -/
theorem gaugeShift (a b c : Rat) :
    (a+c)-(b+c)=a-b := by grind

end PhysicsDegree.YearTwo.Electromagnetism.Chapter02
