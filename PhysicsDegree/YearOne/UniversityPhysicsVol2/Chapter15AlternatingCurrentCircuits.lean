import Std

/-! # Alternating Current Circuits -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter15

/-- At equal reactances the squared impedance reduces to squared resistance. -/
theorem resonantImpedance (r x y : Rat) (h : x=y) : r^2+(x-y)^2=r^2 := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter15
