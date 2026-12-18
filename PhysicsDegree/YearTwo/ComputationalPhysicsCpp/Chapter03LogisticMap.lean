import Std

/-! # Logistic Map -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter03

/-- Reflection symmetry of one logistic iteration. -/
theorem logisticReflection (r x : Rat) :
    r*(1-x)*(1-(1-x)) = r*x*(1-x) := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter03
