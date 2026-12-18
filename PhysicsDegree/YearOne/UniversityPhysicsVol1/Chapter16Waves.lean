import Std

/-! # Waves -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter16

/-- A right-moving wave profile is unchanged along its characteristic. -/
theorem travelingProfile (x t v h : Rat) :
    x+v*h-v*(t+h)=x-v*t := by grind

/-- Counterpropagating linear profiles have a time-independent sum. -/
theorem waveSuperposition (x v t : Rat)
    : (x-v*t)+(x+v*t)=2*x := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter16
