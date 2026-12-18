import Std

/-! # Applications of Integration -/

namespace PhysicsDegree.YearOne.CalculusVol2.Chapter02

/-- The exact annulus volume equals mean circumference times thickness times height. -/
theorem shellVolume (p r h t : Rat) :
    p*((r+t)^2-r^2)*h = p*(2*r+t)*t*h := by grind

end PhysicsDegree.YearOne.CalculusVol2.Chapter02
