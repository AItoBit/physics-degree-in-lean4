import Std

/-! # Sources of Magnetic Fields -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter12

/-- Reversing current reverses the scaled magnetic field around a wire. -/
theorem wireField (k i : Rat) :
    k*(-i)=-(k*i) := by grind

/-- Subtracting two circulation laws gives the contribution of the added enclosed current. -/
theorem ampereDifference (m i j c d : Rat)
    (h : c=m*i) (k : d=m*(i+j)) : d-c=m*j := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter12
