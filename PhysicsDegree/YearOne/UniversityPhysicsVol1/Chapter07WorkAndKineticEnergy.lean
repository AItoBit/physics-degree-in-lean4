import PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter03MotionAlongAStraightLine

/-! # Work and Kinetic Energy -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter07

/-- Newton's force law and the speed relation imply the doubled work-energy identity. -/
theorem workEnergy (f m a s u v : Rat) (hf : f=m*a) (hv : v^2-u^2=2*a*s) : 2*f*s=m*v^2-m*u^2 := by grind

/-- Constant acceleration implies work-energy for any elapsed time.
    No division by mass, speed, acceleration or time is required. -/
theorem workFromMotion (m u v a t s : Rat)
    (velocity : v = u + a*t) (displacement : 2*s = 2*u*t + a*t^2) :
    2*(m*a)*s = m*v^2 - m*u^2 := by
  have motion := PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter03.constantAcceleration
    u v a t s velocity displacement
  apply workEnergy (m*a) m a s u v rfl
  grind

/-- The kinetic-energy changes on two successive segments telescope. -/
theorem workAdditivity (m u v w : Rat)
    : m*(v^2-u^2)+m*(w^2-v^2)=m*(w^2-u^2) := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter07
