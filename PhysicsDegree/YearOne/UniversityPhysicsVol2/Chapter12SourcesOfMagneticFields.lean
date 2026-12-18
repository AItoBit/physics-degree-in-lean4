import Std

/-! # Sources of Magnetic Fields -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter12

/-- Reversing current reverses the scaled magnetic field around a wire. -/
theorem wireField (k i : Rat) :
    k*(-i)=-(k*i) := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter12
