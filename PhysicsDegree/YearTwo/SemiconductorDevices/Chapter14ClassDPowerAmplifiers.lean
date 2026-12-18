import Std

/-! # Class D Power Amplifiers -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter14

/-- Average output of a bipolar switching stage at duty fraction d. -/
theorem pwmAverage (d v : Rat) :
    d*v+(1-d)*(-v)=(2*d-1)*v := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter14
