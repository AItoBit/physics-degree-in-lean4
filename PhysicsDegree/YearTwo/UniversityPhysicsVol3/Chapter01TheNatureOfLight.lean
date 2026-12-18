import Std

/-! # The Nature of Light -/

namespace PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter01

/-- Snell relations across parallel interfaces eliminate the middle medium. -/
theorem parallelInterfaces (a b c x y z : Rat) :
    (a*x=b*y) → (b*y=c*z) → a*x=c*z := by grind

end PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter01
