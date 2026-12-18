import Std

/-! # Early Stages of Evolution and the Main Sequence Phase -/

namespace PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter09

/-- The same fuel budget yields equal luminosity-lifetime products. -/
theorem mainSequenceBudget (fuel l t l' t' : Rat)
    (h : l*t = fuel) (h' : l'*t' = fuel) : l*t = l'*t' := h.trans h'.symm

end PhysicsDegree.YearFour.StellarStructureAndEvolution.Chapter09
