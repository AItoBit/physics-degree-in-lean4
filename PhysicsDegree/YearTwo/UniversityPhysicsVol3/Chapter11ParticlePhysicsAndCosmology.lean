import Std

/-! # Particle Physics and Cosmology -/

namespace PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter11

/-- The linear Hubble relation is invariant under a change of comoving origin. -/
theorem hubbleDifference (h x y : Rat) :
    h*x-h*y=h*(x-y) := by grind

end PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter11
