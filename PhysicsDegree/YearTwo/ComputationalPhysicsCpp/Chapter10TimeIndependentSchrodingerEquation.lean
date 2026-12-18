import Std

/-! # Time Independent Schrodinger Equation -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter10

/-- Rearrange the centered stationary wave equation into a shooting step. -/
theorem shootingStep (l u r k : Rat) :
    (r-2*u+l=k*u) → r=(2+k)*u-l := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter10
