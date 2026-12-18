import Std

/-! # The Random Walker -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter11

/-- The two possible squared displacements average to the previous square plus one. -/
theorem walkSpread (x : Rat) :
    (x+1)^2+(x-1)^2=2*(x^2+1) := by grind

/-- Average square after two fair steps, scaled by the number of paths. (Topic reference, chapter PDF p. 1.) -/
theorem twoStepMoment (x : Rat) :
    (x+2)^2+2*x^2+(x-2)^2=4*(x^2+2) := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter11
