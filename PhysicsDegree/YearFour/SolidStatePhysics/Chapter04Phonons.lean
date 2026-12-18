import Std

/-! # Phonons -/

namespace PhysicsDegree.YearFour.SolidStatePhysics.Chapter04

/-- Uniform translation leaves the nearest-neighbor spring force invariant. -/
theorem acousticTranslation (k l x r d : Rat) :
    k*((l+d) - 2*(x+d) + (r+d)) = k*(l - 2*x + r) := by grind

end PhysicsDegree.YearFour.SolidStatePhysics.Chapter04
