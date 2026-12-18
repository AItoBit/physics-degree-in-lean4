import Std

/-! # Vector Calculus -/

namespace PhysicsDegree.YearOne.CalculusVol3.Chapter06

/-- Potential differences around a closed triangle telescope. -/
theorem potentialTelescopes (u v w : Rat) :
    (v-u)+(w-v)+(u-w)=0 := by grind

/-- Forward differences of a scalar potential commute around one grid cell. -/
theorem discreteCurl (a b c d : Rat)
    : (d-c)-(b-a)=(d-b)-(c-a) := by grind

end PhysicsDegree.YearOne.CalculusVol3.Chapter06
