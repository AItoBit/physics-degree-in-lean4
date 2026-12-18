import Std

/-! # Equation of State of Stellar Interiors -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter03

/-- Radiation pressure quadruple power scaling under a temperature doubling. -/
theorem radiationScaling (factor t : Rat) : factor*(2*t)^4 = 16*(factor*t^4) := by grind

/-- At fixed density doubling the temperature doubles the gas term,
with an additional fourteen radiation terms beyond uniform doubling. -/
theorem mixedPressure (a b t : Rat) :
    a*(2*t)+b*(2*t)^4 = 2*(a*t+b*t^4)+14*b*t^4 := by grind

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter03
