import Std

/-! # Motion Along a Straight Line -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter03

/-- Eliminating elapsed time gives the squared-speed law for constant acceleration. -/
theorem constantAcceleration (u v a t s : Rat) (hv : v=u+a*t) (hs : 2*s=2*u*t+a*t^2) : v^2=u^2+2*a*s := by grind

/-- Displacement equals time times the average of initial and final speed components. -/
theorem meanVelocity (u a t : Rat)
    : 2*u*t+a*t^2=(u+(u+a*t))*t := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter03
