import Std

/-! # Newtonian Mechanics -/

namespace PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter01

/-- A Galilean boost preserves relative velocity. -/
theorem relativeVelocity (u v w : Rat) :
    (u-w)-(v-w)=u-v := by grind

/-- Momentum change times the sum of velocities equals twice the kinetic energy change. (Topic reference, chapter PDF p. 3.) -/
theorem impulseEnergy (m v u : Rat) :
    (m*v-m*u)*(v+u)=m*v^2-m*u^2 := by grind

end PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter01
