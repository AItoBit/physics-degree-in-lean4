import Std

/-! # Interference and Coherence -/

namespace PhysicsDegree.YearThree.BScOptics.Chapter05

/-- Squaring two superposed real amplitudes isolates the interference term. -/
theorem interferenceTerm (a b : Rat) :
    (a+b)*(a+b) - a*a - b*b = 2*a*b := by grind

end PhysicsDegree.YearThree.BScOptics.Chapter05
