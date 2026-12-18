import Std

/-! # Newtons Laws of Motion -/

namespace PhysicsDegree.YearThree.ClassicalDynamics.Chapter01

/-- Equal and opposite internal forces leave the total momentum unchanged. -/
theorem internalImpulse (p q force dt : Rat) :
    (p + force*dt) + (q - force*dt) = p + q := by grind

/-- Central impulses leave the planar angular momentum unchanged
(momentum notation, chapter PDF p. 2). -/
theorem centralImpulse (x y px py k : Rat) :
    x*(py+k*y)-y*(px+k*x) = x*py-y*px := by grind

end PhysicsDegree.YearThree.ClassicalDynamics.Chapter01
