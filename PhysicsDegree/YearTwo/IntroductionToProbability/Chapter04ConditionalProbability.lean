import Std

/-! # Conditional Probability -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter04

/-- The two factorizations of a joint probability give the cross-multiplied Bayes rule. -/
theorem bayes (a b ab ba joint : Rat) :
    (joint=ab*b) → (joint=ba*a) → ab*b=ba*a := by grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter04
