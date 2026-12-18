import Std

/-! # Fixed Axis Rotation -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter10

/-- For a point mass, substituting tangential speed yields the rotational energy expression. -/
theorem rotationalEnergy (m r w : Rat) :
    m*(r*w)^2=(m*r^2)*w^2 := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter10
