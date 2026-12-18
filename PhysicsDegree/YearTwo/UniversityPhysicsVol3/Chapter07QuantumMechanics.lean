import Std

/-! # Quantum Mechanics -/

namespace PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter07

/-- Born weight of a complex amplitude is invariant under a quarter turn. -/
theorem phaseRotation (x y : Rat) :
    (-y)^2+x^2=x^2+y^2 := by grind

/-- Multiplication by a unit complex phase preserves probability density. (Topic reference, chapter PDF p. 1.) -/
theorem bornProduct (x y a b : Rat) :
    a^2+b^2=1 → (a*x-b*y)^2+(a*y+b*x)^2=x^2+y^2 := by grind

end PhysicsDegree.YearTwo.UniversityPhysicsVol3.Chapter07
