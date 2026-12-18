import Std

/-! # Sums of Independent Random Variables -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter07

/-- Convolution of two independent Bernoulli laws preserves total mass. -/
theorem sumDistribution (p q : Rat) :
    (1-p)*(1-q)+(p*(1-q)+(1-p)*q)+p*q=1 := by grind

/-- The mean of two independent indicators follows from their convolution. (Topic reference, chapter PDF p. 1.) -/
theorem sumMean (p q : Rat) :
    p*(1-q)+(1-p)*q+2*p*q=p+q := by grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter07
