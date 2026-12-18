import Std

/-! # Logistic Map -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter03

/-- Reflection symmetry of one logistic iteration. -/
theorem logisticReflection (r x : Rat) :
    r*(1-x)*(1-(1-x)) = r*x*(1-x) := by grind

/-- The gap to the central value factors as a square up to scale. (Topic reference, chapter PDF p. 1.) -/
theorem logisticPeakGap (r x : Rat) :
    r-4*(r*x*(1-x))=r*(2*x-1)^2 := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter03
