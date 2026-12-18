import Std

/-! # Angular Momentum -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter11

/-- A tangential impulse changes angular momentum by radius times impulse. -/
theorem angularImpulse (r p j : Rat) :
    r*(p+j)-r*p=r*j := by grind

/-- A force proportional to the position vector has zero moment. -/
theorem radialForceTorque (x y k : Rat)
    : x*(k*y)-y*(k*x)=0 := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter11
