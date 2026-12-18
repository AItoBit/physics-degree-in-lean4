import Std

/-! # Oscillations -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter15

/-- Opposite displacements give equal elastic energy. -/
theorem springSymmetry (k x : Rat) :
    k*(-x)^2=k*x^2 := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter15
