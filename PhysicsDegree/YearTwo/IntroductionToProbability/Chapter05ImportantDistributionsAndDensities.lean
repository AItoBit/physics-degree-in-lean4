import Std

/-! # Important Distributions and Densities -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter05

/-- The masses of a two-trial binomial variable sum to one. -/
theorem binomialMass (p : Rat) :
    (1-p)^2+2*p*(1-p)+p^2=1 := by grind

/-- Mass of success within three trials plus remaining geometric tail. (Topic reference, chapter PDF p. 2.) -/
theorem geometricTail (p : Rat) :
    p+(1-p)*p+(1-p)^2*p+(1-p)^3=1 := by grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter05
