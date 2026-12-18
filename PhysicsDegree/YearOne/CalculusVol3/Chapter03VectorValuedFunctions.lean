import Std

/-! # Vector Valued Functions -/

namespace PhysicsDegree.YearOne.CalculusVol3.Chapter03

/-- The first component of an affine trajectory has constant velocity. -/
theorem lineIncrement (x v t h : Rat) :
    (x+v*(t+h))-(x+v*t)=v*h := by grind

/-- For constant acceleration a centered secant gives the instantaneous velocity after clearing the time step. -/
theorem velocityMidpoint (u a t h : Rat)
    : (2*u*(t+h)+a*(t+h)^2)-(2*u*(t-h)+a*(t-h)^2) = 4*h*(u+a*t) := by grind

end PhysicsDegree.YearOne.CalculusVol3.Chapter03
