import Std

/-! # Electromagnetism and Relativity -/

namespace PhysicsDegree.YearTwo.Electromagnetism.Chapter05

/-- Transverse field invariant before Lorentz normalization in natural units. -/
theorem fieldInvariant (e b v : Rat) :
    (e-v*b)^2-(b-v*e)^2=(1-v^2)*(e^2-b^2) := by grind

end PhysicsDegree.YearTwo.Electromagnetism.Chapter05
