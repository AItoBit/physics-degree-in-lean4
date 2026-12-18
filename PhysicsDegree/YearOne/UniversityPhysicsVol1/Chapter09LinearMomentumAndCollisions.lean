import Std

/-! # Linear Momentum and Collisions -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter09

/-- Equal and opposite impulses conserve total momentum. -/
theorem collisionImpulse (p q j : Rat) :
    (p+j)+(q-j)=p+q := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter09
