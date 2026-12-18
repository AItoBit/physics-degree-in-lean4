import Std

/-! # Temperature and Heat -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter01

/-- Heat balance gives the weighted temperature equation for two bodies. -/
theorem thermalMixing (a b x y t : Rat) (h : a*(t-x)+b*(t-y)=0) : (a+b)*t=a*x+b*y := by grind

/-- Subtracting the affine conversions eliminates the temperature offset. -/
theorem fahrenheitDifference (x y a b : Rat)
    (h : 5*a=9*x+160) (k : 5*b=9*y+160) : 5*(a-b)=9*(x-y) := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter01
