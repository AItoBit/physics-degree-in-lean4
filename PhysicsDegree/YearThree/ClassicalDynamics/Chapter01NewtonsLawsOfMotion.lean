import Std

/-! # Newtons Laws of Motion -/

namespace PhysicsDegree.YearThree.ClassicalDynamics.Chapter01

/-- Equal and opposite internal forces leave the total momentum unchanged. -/
theorem internalImpulse (p q force dt : Rat) :
    (p + force*dt) + (q - force*dt) = p + q := by grind

end PhysicsDegree.YearThree.ClassicalDynamics.Chapter01
