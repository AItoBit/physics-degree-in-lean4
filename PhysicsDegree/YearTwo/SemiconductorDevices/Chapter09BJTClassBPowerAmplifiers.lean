import Std

/-! # BJT Class B Power Amplifiers -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter09

/-- Balanced push-pull outputs cancel common offsets. -/
theorem pushPull (offsetValue x : Rat) :
    (offsetValue+x)-(offsetValue-x)=2*x := by grind

/-- Opposite push-pull outputs double the differential voltage and quadruple its square. (Topic reference, chapter PDF p. 4.) -/
theorem differentialLoad (v r i : Rat) :
    v=r*i → (v-(-v))^2=4*r^2*i^2 := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter09
