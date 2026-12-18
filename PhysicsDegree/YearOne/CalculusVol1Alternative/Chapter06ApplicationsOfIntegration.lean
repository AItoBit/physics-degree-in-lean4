import Std

/-! # Applications of Integration -/

namespace PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter06

/-- A washer area factors into radial thickness and a sum of radii, with p representing pi. -/
theorem washerArea (p r s : Rat) :
    p*r^2 - p*s^2 = p*(r-s)*(r+s) := by grind

end PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter06
