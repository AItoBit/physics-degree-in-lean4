import Std

/-! # Central Limit Theorem -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter09

/-- Centering a Bernoulli count equals summing centered indicators for three trials. -/
theorem centeredCount (a b c p : Rat) :
    (a+b+c)-3*p=(a-p)+(b-p)+(c-p) := by grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter09
