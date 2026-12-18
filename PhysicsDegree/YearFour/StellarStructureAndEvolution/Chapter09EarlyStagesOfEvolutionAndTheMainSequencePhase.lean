import Std

/-! # Early Stages of Evolution and the Main Sequence Phase -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter09

/-- The same fuel budget yields equal luminosity-lifetime products. -/
theorem mainSequenceBudget (fuel l t l' t' : Rat)
    (h : l*t = fuel) (h' : l'*t' = fuel) : l*t = l'*t' := h.trans h'.symm

/-- In a toy sequence with fuel proportional to mass and cubic
luminosity, doubling mass quarters the lifetime at fixed fuel efficiency. -/
theorem lifetimeScaling (m t : Rat) :
    (2*m)^3*t = 2*(m^3*(4*t)) := by grind

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter09
