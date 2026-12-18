import Std

/-! # The Anharmonic Oscillator -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter09

/-- The quartic oscillator potential is even. -/
theorem quarticParity (x a b : Rat) :
    a*(-x)^2+b*(-x)^4=a*x^2+b*x^4 := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter09
