import Std

/-! # Relativity -/

namespace PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter05

/-- A lightlike trajectory is lightlike after a collinear boost in natural units. -/
theorem lightRay (g x t v : Rat) :
    (x=t) → g*(x-v*t)=g*(t-v*x) := by grind

/-- Applying the inverse boost recovers the time coordinate in natural units. (Topic reference, chapter PDF p. 1.) -/
theorem inverseBoost (t x v g : Rat) :
    g^2*(1-v^2)=1 → g*(g*(t-v*x)+v*(g*(x-v*t)))=t := by grind

end PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter05
