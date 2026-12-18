import Std

/-! # Motion in Space -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter06

/-- A three-dimensional magnetic velocity increment is perpendicular to velocity. -/
theorem magneticIncrement (x y z a b c : Rat) :
    x*(y*c-z*b)+y*(z*a-x*c)+z*(x*b-y*a)=0 := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter06
