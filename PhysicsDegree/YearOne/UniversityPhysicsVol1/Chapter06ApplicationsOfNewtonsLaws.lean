import Std

/-! # Applications of Newtons Laws -/

namespace PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter06

/-- Eliminating the common tension gives the Atwood machine balance. -/
theorem atwoodBalance (m n a g t : Rat) (h : m*g-t=m*a) (k : t-n*g=n*a) : (m-n)*g=(m+n)*a := by grind

/-- The two force balances determine the tension after clearing total mass. -/
theorem atwoodTension (m n g t a : Rat)
    (h : m*g-t=m*a) (k : t-n*g=n*a) : (m+n)*t=2*m*n*g := by grind

end PhysicsDegree.YearOne.UniversityPhysicsVol1.Chapter06
