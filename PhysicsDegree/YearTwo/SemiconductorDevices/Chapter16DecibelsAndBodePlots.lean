import Std

/-! # Decibels and Bode Plots -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter16

/-- A flat response followed by two identical roll-off slopes has double the slope. -/
theorem combinedSlope (g h s x : Rat) :
    (g+s*x)+(h+s*x)=g+h+2*s*x := by grind

/-- Squared voltage ratios multiply under cascade after clearing denominators. (Topic reference, chapter PDF p. 1.) -/
theorem gainProduct (a b c d : Rat) :
    (a*b)^2*(c*d)^2=(a*c)^2*(b*d)^2 := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter16
