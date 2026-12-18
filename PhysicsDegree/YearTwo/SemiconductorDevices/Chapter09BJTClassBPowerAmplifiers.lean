import Std

/-! # BJT Class B Power Amplifiers -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter09

/-- Balanced push-pull outputs cancel common offsets. -/
theorem pushPull (offsetValue x : Rat) :
    (offsetValue+x)-(offsetValue-x)=2*x := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter09
