import Std

/-! # Interference -/

namespace PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter03

/-- Interference cross term for two in-phase real amplitudes. -/
theorem interference (a b : Rat) :
    (a+b)^2-a^2-b^2=2*a*b := by grind

end PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter03
