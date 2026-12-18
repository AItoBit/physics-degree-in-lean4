import Std

/-! # Discrete Probability Distributions -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter01

/-- Complementation twice recovers the original mass. -/
theorem doubleComplement (p : Rat) :
    1-(1-p)=p := by grind

/-- Two independent trials give the same probability by complement and by disjoint cases. (Topic reference, chapter PDF p. 31.) -/
theorem atLeastOneSuccess (p : Rat) :
    1-(1-p)^2=p^2+2*p*(1-p) := by grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter01
