import Std

/-! # Central Limit Theorem -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter09

/-- Centering a Bernoulli count equals summing centered indicators for three trials. -/
theorem centeredCount (a b c p : Rat) :
    (a+b+c)-3*p=(a-p)+(b-p)+(c-p) := by grind

/-- The Gaussian exponent uses the centered square scaled by variance. (Topic reference, chapter PDF p. 1.) -/
theorem standardizedSquare (x m s z : Rat) :
    s*z=x-m → s^2*z^2=x^2-2*m*x+m^2 := by grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter09
