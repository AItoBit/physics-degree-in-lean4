import Std

/-! # Gauss Law -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter06

/-- Opposite faces of a box in a uniform field contribute zero net flux. -/
theorem closedBoxFlux (e a : Rat) :
    e*a+(-e)*a=0 := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter06
