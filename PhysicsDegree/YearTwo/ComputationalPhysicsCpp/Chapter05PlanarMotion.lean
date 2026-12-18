import Std

/-! # Planar Motion -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter05

/-- Horizontal position advances linearly over two projectile steps. -/
theorem horizontalMotion (x vx h k : Rat) :
    (x+vx*h)+vx*k=x+vx*(h+k) := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter05
