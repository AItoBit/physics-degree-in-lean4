import Std

/-! # Fluid Mechanics -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter14

/-- The pressure difference in a uniform fluid is independent of surface pressure. -/
theorem hydrostaticDifference (p d g x y : Rat) :
    (p+d*g*y)-(p+d*g*x)=d*g*(y-x) := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter14
