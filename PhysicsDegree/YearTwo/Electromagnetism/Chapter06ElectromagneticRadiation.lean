import Std

/-! # Electromagnetic Radiation -/

namespace PhysicsDegree.YearTwo.Electromagnetism.Chapter06

/-- Doubling both wave fields quadruples their energy flux. -/
theorem radiationFlux (e b k : Rat) :
    k*(2*e)*(2*b)=4*(k*e*b) := by grind

/-- The radiation energy flux is orthogonal to the magnetic field. (Topic reference, chapter PDF p. 13.) -/
theorem poyntingOrthogonality (x y z a b c : Rat) :
    a*(y*c-z*b)+b*(z*a-x*c)+c*(x*b-y*a)=0 := by grind

end PhysicsDegree.YearTwo.Electromagnetism.Chapter06
