import Std

/-! # Inductance -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter14

/-- Doubling current quadruples the stored magnetic energy. -/
theorem inductorEnergy (l i : Rat) :
    l*(2*i)^2=4*(l*i^2) := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter14
