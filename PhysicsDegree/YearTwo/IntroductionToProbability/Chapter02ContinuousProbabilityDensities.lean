import Std

/-! # Continuous Probability Densities -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter02

/-- The mass of a constant density is additive over adjacent intervals. -/
theorem uniformMass (d a b c : Rat) :
    d*(b-a)+d*(c-b)=d*(c-a) := by grind

/-- A uniform density assigns equal masses to the halves split at a midpoint. (Topic reference, chapter PDF p. 17.) -/
theorem uniformSubdivision (a b d m : Rat) :
    2*m=a+b → d*(m-a)=d*(b-m) := by grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter02
