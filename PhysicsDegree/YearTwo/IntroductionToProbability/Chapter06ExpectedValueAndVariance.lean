import Std

/-! # Expected Value and Variance -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter06

/-- Variance of a Bernoulli trial with success probability p. -/
theorem bernoulliVariance (p : Rat) :
    p*(1-p)^2+(1-p)*(0-p)^2=p*(1-p) := by grind

/-- The two-point variance is unchanged by a common translation. (Topic reference, chapter PDF p. 1.) -/
theorem varianceTranslation (p a b c : Rat) :
    p*(a+c)^2+(1-p)*(b+c)^2-(p*(a+c)+(1-p)*(b+c))^2=p*(1-p)*(a-b)^2 := by grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter06
