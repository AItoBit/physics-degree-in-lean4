import Std

/-! # Units and Measurement -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter01

/-- Converting kilometers via meters gives the direct centimeter conversion. -/
theorem kilometersToCentimeters (d : Rat) :
    100*(1000*d)=100000*d := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter01
