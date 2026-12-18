import Std

/-! # Waves -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter16

/-- A right-moving wave profile is unchanged along its characteristic. -/
theorem travelingProfile (x t v h : Rat) :
    x+v*h-v*(t+h)=x-v*t := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter16
