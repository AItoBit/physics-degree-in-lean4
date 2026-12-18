import Std

/-! # Equation of State of Stellar Interiors -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter03

/-- Radiation pressure quadruple power scaling under a temperature doubling. -/
theorem radiationScaling (factor t : Rat) : factor*(2*t)^4 = 16*(factor*t^4) := by grind

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter03
