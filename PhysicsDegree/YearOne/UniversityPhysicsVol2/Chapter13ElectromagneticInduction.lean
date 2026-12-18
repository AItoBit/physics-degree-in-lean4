import Std

/-! # Electromagnetic Induction -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter13

/-- Exchanging initial and final flux reverses the induced voltage impulse. -/
theorem fluxReversal (n a b : Rat) :
    -n*(b-a)= -(-n*(a-b)) := by grind

/-- Flux changes over successive intervals give the same total voltage impulse as one interval. -/
theorem inductionTelescopes (n x y z : Rat)
    : -n*(y-x)+ -n*(z-y)= -n*(z-x) := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter13
