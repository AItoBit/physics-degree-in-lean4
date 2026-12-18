import Std

/-! # Motion in Two and Three Dimensions -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter04

/-- Equal times before and after the apex give equal doubled heights. -/
theorem projectileSymmetry (u g t h : Rat) (ha : g*t=u) : 2*u*(t-h)-g*(t-h)^2=2*u*(t+h)-g*(t+h)^2 := by grind

/-- Eliminate time from horizontal and vertical projectile coordinates without dividing by horizontal velocity. -/
theorem trajectoryElimination (u v t g : Rat)
    : u^2*(2*v*t-g*t^2)=2*u*v*(u*t)-g*(u*t)^2 := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter04
