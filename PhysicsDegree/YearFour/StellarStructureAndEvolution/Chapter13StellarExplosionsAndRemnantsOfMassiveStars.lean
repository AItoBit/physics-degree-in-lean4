import Std

/-! # Stellar Explosions and Remnants of Massive Stars -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter13

/-- Homologous expansion with twice the ejecta velocity quadruples kinetic energy. -/
theorem ejectaEnergy (mass velocity : Rat) :
    mass*(2*velocity)^2 = 4*(mass*velocity^2) := by grind

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter13
