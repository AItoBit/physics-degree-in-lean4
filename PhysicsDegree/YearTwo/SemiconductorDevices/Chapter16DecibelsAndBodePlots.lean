import Std

/-! # Decibels and Bode Plots -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter16

/-- A flat response followed by two identical roll-off slopes has double the slope. -/
theorem combinedSlope (g h s x : Rat) :
    (g+s*x)+(h+s*x)=g+h+2*s*x := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter16
