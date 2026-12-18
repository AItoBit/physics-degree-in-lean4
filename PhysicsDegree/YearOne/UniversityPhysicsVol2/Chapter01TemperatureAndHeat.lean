import Std

/-! # Temperature and Heat -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter01

/-- Heat balance gives the weighted temperature equation for two bodies. -/
theorem thermalMixing (a b x y t : Rat) (h : a*(t-x)+b*(t-y)=0) : (a+b)*t=a*x+b*y := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol2.Chapter01
