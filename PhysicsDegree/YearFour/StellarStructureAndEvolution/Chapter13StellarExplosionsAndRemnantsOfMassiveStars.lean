import Std

/-! # Stellar Explosions and Remnants of Massive Stars -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter13

/-- Homologous expansion with twice the ejecta velocity quadruples kinetic energy. -/
theorem ejectaEnergy (mass velocity : Rat) :
    mass*(2*velocity)^2 = 4*(mass*velocity^2) := by grind

/-- Chapter PDF p. 5, Eq. (13.2). Clear the radii in the binding
energy difference to isolate the correction from the initial radius. -/
theorem collapseEnergy (g m ri rf ei ef : Rat)
    (initial : ei*ri = g*m^2) (finalState : ef*rf = g*m^2) :
    (ef-ei)*ri*rf = g*m^2*(ri-rf) := by
  calc
    _ = (ef*rf)*ri - (ei*ri)*rf := by grind
    _ = _ := by rw [initial, finalState]; grind

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter13
