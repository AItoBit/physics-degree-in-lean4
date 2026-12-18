import Std

/-! # Newtons Laws of Motion -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter05

/-- An action and reaction pair cancels in the total force. -/
theorem internalForces (f g a b : Rat) (h : a+b=0) : (f+a)+(g+b)=f+g := by grind

/-- With opposite forces the combined momentum increment vanishes. -/
theorem thirdLawMomentum (m n a b f : Rat)
    (h : m*a=f) (k : n*b= -f) : m*a+n*b=0 := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter05
