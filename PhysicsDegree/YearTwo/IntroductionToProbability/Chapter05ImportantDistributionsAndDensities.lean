import Std

/-! # Important Distributions and Densities -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter05

/-- The masses of a two-trial binomial variable sum to one. -/
theorem binomialMass (p : Rat) :
    (1-p)^2+2*p*(1-p)+p^2=1 := by grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter05
