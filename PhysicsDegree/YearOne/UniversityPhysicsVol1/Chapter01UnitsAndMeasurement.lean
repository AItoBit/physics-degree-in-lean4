import Std

/-! # Units and Measurement -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter01

/-- Converting kilometers via meters gives the direct centimeter conversion. -/
theorem kilometersToCentimeters (d : Rat) :
    100*(1000*d)=100000*d := by grind

/-- Squaring the conversion factor gives the corresponding area scale. -/
theorem areaConversion (x y : Rat)
    : (100*x)*(100*y)=10000*(x*y) := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter01
