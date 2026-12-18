import Std

/-! # The Random Walker -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter11

/-- The two possible squared displacements average to the previous square plus one. -/
theorem walkSpread (x : Rat) :
    (x+1)^2+(x-1)^2=2*(x^2+1) := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter11
