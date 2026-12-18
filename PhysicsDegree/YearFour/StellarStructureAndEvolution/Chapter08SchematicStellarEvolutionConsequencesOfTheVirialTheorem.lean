import Std

/-! # Schematic Stellar Evolution Consequences of the Virial Theorem -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter08

/-- The virial relation implies total energy is the negative of kinetic energy. -/
theorem virialEnergy (kinetic potential : Rat) (h : 2*kinetic + potential = 0) :
    kinetic + potential = -kinetic := by grind

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter08
