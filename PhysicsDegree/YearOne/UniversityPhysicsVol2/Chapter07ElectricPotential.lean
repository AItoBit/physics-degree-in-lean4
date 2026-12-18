import Std

/-! # Electric Potential -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter07

/-- Electrostatic work through an intermediate potential is path independent. -/
theorem potentialWork (q a b c : Rat) :
    q*(a-b)+q*(b-c)=q*(a-c) := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter07
