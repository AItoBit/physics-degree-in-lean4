import Std

/-! # Particle Physics and Cosmology -/

namespace PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter11

/-- The linear Hubble relation is invariant under a change of comoving origin. -/
theorem hubbleDifference (h x y : Rat) :
    h*x-h*y=h*(x-y) := by grind

/-- One constant-rate Euler expansion step multiplies every separation by the same factor. (Topic reference, chapter PDF p. 29.) -/
theorem hubbleFlow (h x y t : Rat) :
    (x+t*h*x)-(y+t*h*y)=(1+t*h)*(x-y) := by grind

end PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter11
