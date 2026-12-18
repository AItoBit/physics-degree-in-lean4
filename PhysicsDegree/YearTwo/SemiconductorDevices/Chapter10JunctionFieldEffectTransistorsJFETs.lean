import Std

/-! # Junction Field Effect Transistors JFETs -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter10

/-- Shockley current at normalized pinch-off voltage. -/
theorem pinchOff (idss : Rat) :
    idss*(1-1)^2=0 := by grind

/-- Exact small-signal expansion of the normalized square-law transfer curve. (Topic reference, chapter PDF p. 4.) -/
theorem shockleyExpansion (i x h : Rat) :
    i*(1-(x+h))^2-i*(1-x)^2= -2*i*(1-x)*h+i*h^2 := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter10
