import Std

/-! # Stellar Models and Stellar Stability -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter07

/-- A linear restoring force has an even quadratic potential about equilibrium. -/
theorem restoringPotential (k x : Rat) : k*(-x)^2 = k*x^2 := by grind

/-- The energy change of a linear radial mode vanishes when its
acceleration satisfies the restoring-force equation. -/
theorem radialEnergyRate (m a v k x : Rat) (h : m*a = -(k*x)) :
    m*a*v+k*x*v = 0 := by rw [h]; grind

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter07
