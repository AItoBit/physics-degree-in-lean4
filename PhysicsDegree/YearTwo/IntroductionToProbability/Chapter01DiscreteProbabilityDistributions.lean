import Std

/-! # Discrete Probability Distributions -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter01

/-- Complementation twice recovers the original mass. -/
theorem doubleComplement (p : Rat) :
    1-(1-p)=p := by grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter01
