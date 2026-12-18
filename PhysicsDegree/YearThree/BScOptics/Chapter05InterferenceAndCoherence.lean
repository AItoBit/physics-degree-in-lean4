import Std

/-! # Interference and Coherence -/

namespace PhysicsDegree.YearThree.BScOptics.Chapter05

/-- Squaring two superposed real amplitudes isolates the interference term. -/
theorem interferenceTerm (a b : Rat) :
    (a+b)*(a+b) - a*a - b*b = 2*a*b := by grind

/-- The sum of constructive and destructive intensities is twice the
sum of the two individual intensities for real fields. -/
theorem fringeExtremaSum (a b : Rat) :
    (a+b)^2 + (a-b)^2 = 2*(a^2+b^2) := by grind

end PhysicsDegree.YearThree.BScOptics.Chapter05
