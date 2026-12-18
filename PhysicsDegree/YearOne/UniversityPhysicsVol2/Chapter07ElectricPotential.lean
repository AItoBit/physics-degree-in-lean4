import Std

/-! # Electric Potential -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter07

/-- Electrostatic work through an intermediate potential is path independent. -/
theorem potentialWork (q a b c : Rat) :
    q*(a-b)+q*(b-c)=q*(a-c) := by grind

/-- Motion between two points at equal potential changes no electric potential energy. -/
theorem equipotential (q x y : Rat)
    (h : x=y) : q*y-q*x=0 := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter07
