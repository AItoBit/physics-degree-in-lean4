import Std

/-! # Electromagnetic Radiation -/

namespace PhysicsDegree.YearTwo.Electromagnetism.Chapter06

/-- Doubling both wave fields quadruples their energy flux. -/
theorem radiationFlux (e b k : Rat) :
    k*(2*e)*(2*b)=4*(k*e*b) := by grind

end PhysicsDegree.YearTwo.Electromagnetism.Chapter06
