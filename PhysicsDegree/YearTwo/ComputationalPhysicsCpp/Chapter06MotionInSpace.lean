import Std

/-! # Motion in Space -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter06

/-- A three-dimensional magnetic velocity increment is perpendicular to velocity. -/
theorem magneticIncrement (x y z a b c : Rat) :
    x*(y*c-z*b)+y*(z*a-x*c)+z*(x*b-y*a)=0 := by grind

/-- Forward Euler in a transverse magnetic field introduces a quadratic speed-squared error. (Topic reference, chapter PDF p. 17.) -/
theorem eulerSpeedError (x y k : Rat) :
    (x+k*y)^2+(y-k*x)^2-(x^2+y^2)=k^2*(x^2+y^2) := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter06
