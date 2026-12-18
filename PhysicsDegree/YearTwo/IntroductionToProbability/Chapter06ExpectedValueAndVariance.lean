import Std

/-! # Expected Value and Variance -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter06

/-- Variance of a Bernoulli trial with success probability p. -/
theorem bernoulliVariance (p : Rat) :
    p*(1-p)^2+(1-p)*(0-p)^2=p*(1-p) := by grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter06
