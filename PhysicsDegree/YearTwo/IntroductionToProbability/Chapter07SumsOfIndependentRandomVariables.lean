import Std

/-! # Sums of Independent Random Variables -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter07

/-- Convolution of two independent Bernoulli laws preserves total mass. -/
theorem sumDistribution (p q : Rat) :
    (1-p)*(1-q)+(p*(1-q)+(1-p)*q)+p*q=1 := by grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter07
