import Std

/-! # The Nature of Light -/

namespace PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter01

/-- Snell relations across parallel interfaces eliminate the middle medium. -/
theorem parallelInterfaces (a b c x y z : Rat) :
    (a*x=b*y) → (b*y=c*z) → a*x=c*z := by grind

/-- The squared Snell relation gives a constraint on the transmitted cosine squared. (Topic reference, chapter PDF p. 11.) -/
theorem snellSquared (n m x y : Rat) :
    n*x=m*y → m^2*(1-y^2)=m^2-n^2*x^2 := by grind

end PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter01
