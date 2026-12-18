import Std

/-! # Parametric Equations and Polar Coordinates -/

namespace PhysicsDegree.YearOne.CalculusVol2.Chapter07

/-- Scaling a unit direction by a radius produces the expected squared norm. -/
theorem polarRadius (c s r : Rat) (hu : c^2+s^2=1) : (r*c)^2+(r*s)^2=r^2 := by grind

end PhysicsDegree.YearOne.CalculusVol2.Chapter07
