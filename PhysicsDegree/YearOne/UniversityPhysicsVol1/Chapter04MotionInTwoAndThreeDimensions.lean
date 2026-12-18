import Std

/-! # Motion in Two and Three Dimensions -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter04

/-- Equal times before and after the apex give equal doubled heights. -/
theorem projectileSymmetry (u g t h : Rat) (ha : g*t=u) : 2*u*(t-h)-g*(t-h)^2=2*u*(t+h)-g*(t+h)^2 := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter04
