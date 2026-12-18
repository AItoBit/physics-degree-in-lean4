import Std

/-! # Electromagnetic Waves -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter16

/-- The plane wave amplitude relation implies equality of the scaled squared fields. -/
theorem waveEnergy (e b c : Rat) (h : e=c*b) : e^2=c^2*b^2 := by grind

/-- At normal incidence ideal reflection transfers twice the momentum of absorption. -/
theorem radiationPressure (p n : Rat)
    : n*(p-(-p))=2*(n*p) := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter16
