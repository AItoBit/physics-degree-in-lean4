import Std

/-! # Magnetic Forces and Fields -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter11

/-- The planar magnetic force in a normal field does no work. -/
theorem magneticPower (q b x y : Rat) :
    x*(q*y*b)+y*(-q*x*b)=0 := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter11
