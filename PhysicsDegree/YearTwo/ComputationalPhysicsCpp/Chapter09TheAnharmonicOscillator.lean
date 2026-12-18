import Std

/-! # The Anharmonic Oscillator -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter09

/-- The quartic oscillator potential is even. -/
theorem quarticParity (x a b : Rat) :
    a*(-x)^2+b*(-x)^4=a*x^2+b*x^4 := by grind

/-- Completing the square identifies the two wells at plus and minus a. (Topic reference, chapter PDF p. 18.) -/
theorem doubleWellGap (x a : Rat) :
    x^4-2*a^2*x^2+a^4=(x^2-a^2)^2 := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter09
