import Std

/-! # Electromagnetism and Relativity -/

namespace PhysicsDegree.YearTwo.Electromagnetism.Chapter05

/-- Transverse field invariant before Lorentz normalization in natural units. -/
theorem fieldInvariant (e b v : Rat) :
    (e-v*b)^2-(b-v*e)^2=(1-v^2)*(e^2-b^2) := by grind

/-- The transverse dot product picks up the inverse square normalization before multiplying by gamma. (Topic reference, chapter PDF p. 1.) -/
theorem boostParallelInvariant (e f b c v : Rat) :
    (e-v*c)*(b+v*f)+(f+v*b)*(c-v*e)=(1-v^2)*(e*b+f*c) := by grind

end PhysicsDegree.YearTwo.Electromagnetism.Chapter05
