import Std

/-! # Fluid Mechanics -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter14

/-- The pressure difference in a uniform fluid is independent of surface pressure. -/
theorem hydrostaticDifference (p d g x y : Rat) :
    (p+d*g*y)-(p+d*g*x)=d*g*(y-x) := by grind

/-- For a steady incompressible flow, transported volumes agree over equal time intervals. -/
theorem continuity (a b u v t : Rat)
    (h : a*u=b*v) : a*(u*t)=b*(v*t) := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter14
