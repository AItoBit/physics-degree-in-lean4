import Std

/-! # Relativity -/

namespace PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter05

/-- A lightlike trajectory is lightlike after a collinear boost in natural units. -/
theorem lightRay (g x t v : Rat) :
    (x=t) → g*(x-v*t)=g*(t-v*x) := by grind

end PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter05
