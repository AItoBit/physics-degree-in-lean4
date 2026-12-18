import Std

/-! # Introduction -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter01

/-- At fixed effective temperature, doubling stellar radius quadruples luminosity. -/
theorem luminosityScaling (surfaceFactor r t : Rat) :
    surfaceFactor*(2*r)^2*t^4 = 4*(surfaceFactor*r^2*t^4) := by grind

/-- Doubling effective temperature at a quarter of the radius
leaves the Stefan-Boltzmann luminosity unchanged. -/
theorem equalLuminosity (r t : Rat) :
    r^2*(2*t)^4 = (4*r)^2*t^4 := by grind

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter01
