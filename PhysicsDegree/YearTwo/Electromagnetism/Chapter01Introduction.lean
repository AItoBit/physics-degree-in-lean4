import Std

/-! # Introduction -/

namespace PhysicsDegree.YearTwo.Electromagnetism.Chapter01

/-- The Lorentz force reverses when the charge changes sign. -/
theorem chargeReversal (q e v b : Rat) :
    (-q)*(e+v*b)=-(q*(e+v*b)) := by grind

/-- Only the electric term contributes to Lorentz power for a perpendicular magnetic field. (Topic reference, chapter PDF p. 5.) -/
theorem electricPower (q ex ey x y b : Rat) :
    x*q*(ex+y*b)+y*q*(ey-x*b)=q*(x*ex+y*ey) := by grind

end PhysicsDegree.YearTwo.Electromagnetism.Chapter01
