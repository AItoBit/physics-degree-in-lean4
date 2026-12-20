import Std

/-! # Applications of Integration

This file contains rational identities. The real-variable proofs are in
RealAnalysis/IntegralApplications. See docs/coverage/IntegralApplications.md.
-/

namespace PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter06

/-- A washer area factors into radial thickness and a sum of radii, with p representing pi. -/
theorem washerArea (p r s : Rat) :
    p*r^2 - p*s^2 = p*(r-s)*(r+s) := by grind

/-- Translating both boundaries of a slice preserves its signed area. -/
theorem sliceTranslation (f g c w : Rat)
    : ((f+c)-(g+c))*w = f*w-g*w := by grind

end PhysicsDegree.YearOne.CalculusVol1Alternative.Chapter06
