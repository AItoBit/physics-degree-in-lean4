import Std

/-! # Fixed Axis Rotation -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter10

/-- For a point mass, substituting tangential speed yields the rotational energy expression. -/
theorem rotationalEnergy (m r w : Rat) :
    m*(r*w)^2=(m*r^2)*w^2 := by grind

/-- Two point masses with zero first moment satisfy the parallel-axis theorem. -/
theorem parallelAxis (a b x y d : Rat)
    (h : a*x+b*y=0) : a*(x-d)^2+b*(y-d)^2=a*x^2+b*y^2+(a+b)*d^2 := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter10
