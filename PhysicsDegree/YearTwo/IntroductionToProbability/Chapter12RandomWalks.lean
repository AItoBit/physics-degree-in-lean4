import Std

/-! # Random Walks -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter12

/-- Linear functions satisfy the symmetric random walk harmonic equation. -/
theorem harmonicFunction (a b x : Rat) :
    (a*(x-1)+b)+(a*(x+1)+b)=2*(a*x+b) := by grind

/-- A geometric profile satisfies the interior gambler's ruin recurrence when p times its ratio equals q. (Topic reference, chapter PDF p. 16.) -/
theorem ruinRecurrence (p q r x : Rat) :
    p+q=1 → p*r=q → p*(x*r*r)+q*x=x*r := by grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter12
