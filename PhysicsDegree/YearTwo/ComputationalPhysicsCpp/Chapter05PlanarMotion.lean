import Std

/-! # Planar Motion -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter05

/-- Horizontal position advances linearly over two projectile steps. -/
theorem horizontalMotion (x vx h k : Rat) :
    (x+vx*h)+vx*k=x+vx*(h+k) := by grind

/-- Vertical energy per unit mass, doubled, is constant for ballistic flight. (Topic reference, chapter PDF p. 6.) -/
theorem projectileInvariant (y v g t : Rat) :
    (v-g*t)^2+g*(2*y+2*v*t-g*t^2)=v^2+2*g*y := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter05
