import Std

/-! # Electromagnetic Induction -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter13

/-- Exchanging initial and final flux reverses the induced voltage impulse. -/
theorem fluxReversal (n a b : Rat) :
    -n*(b-a)= -(-n*(a-b)) := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter13
