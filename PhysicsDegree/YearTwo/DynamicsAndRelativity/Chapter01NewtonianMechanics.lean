import Std

/-! # Newtonian Mechanics -/

namespace PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter01

/-- A Galilean boost preserves relative velocity. -/
theorem relativeVelocity (u v w : Rat) :
    (u-w)-(v-w)=u-v := by grind

end PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter01
