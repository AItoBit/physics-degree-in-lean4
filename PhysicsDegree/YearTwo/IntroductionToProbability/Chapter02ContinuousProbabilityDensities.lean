import Std

/-! # Continuous Probability Densities -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter02

/-- The mass of a constant density is additive over adjacent intervals. -/
theorem uniformMass (d a b c : Rat) :
    d*(b-a)+d*(c-b)=d*(c-a) := by grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter02
