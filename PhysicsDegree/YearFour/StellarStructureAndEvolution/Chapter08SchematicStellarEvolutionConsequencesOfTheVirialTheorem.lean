import Std

/-! # Schematic Stellar Evolution Consequences of the Virial Theorem -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter08

/-- The virial relation implies total energy is the negative of kinetic energy. -/
theorem virialEnergy (kinetic potential : Rat) (h : 2*kinetic + potential = 0) :
    kinetic + potential = -kinetic := by grind

/-- Chapter PDF p. 1, virial evolution. A virialized ideal gas heats
up as it radiates, with twice the loss in gravitational energy. -/
theorem contractionEnergy (k u k' u' loss : Rat)
    (before : 2*k + u = 0) (after : 2*k' + u' = 0)
    (balance : k'+u' = k+u-loss) :
    k'-k = loss ∧ u-u' = 2*loss := by grind

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter08
