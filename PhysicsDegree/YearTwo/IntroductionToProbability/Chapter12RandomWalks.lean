import Std

/-! # Random Walks -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter12

/-- Linear functions satisfy the symmetric random walk harmonic equation. -/
theorem harmonicFunction (a b x : Rat) :
    (a*(x-1)+b)+(a*(x+1)+b)=2*(a*x+b) := by grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter12
