import Std

/-! # Introduction -/

namespace PhysicsDegree.YearTwo.Electromagnetism.Chapter01

/-- The Lorentz force reverses when the charge changes sign. -/
theorem chargeReversal (q e v b : Rat) :
    (-q)*(e+v*b)=-(q*(e+v*b)) := by grind

end PhysicsDegree.YearTwo.Electromagnetism.Chapter01
