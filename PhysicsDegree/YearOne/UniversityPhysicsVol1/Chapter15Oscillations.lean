import Std

/-! # Oscillations -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter15

/-- Opposite displacements give equal elastic energy. -/
theorem springSymmetry (k x : Rat) :
    k*(-x)^2=k*x^2 := by grind

/-- The work of a linear spring is the negative change in elastic potential energy. -/
theorem restoringForce (k x y : Rat)
    : (-k*x-k*y)*(y-x)=k*x^2-k*y^2 := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter15
