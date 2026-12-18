import Std

/-! # Generating Functions -/

namespace PhysicsDegree.YearTwo.IntroductionToProbability.Chapter10

/-- The product of two Bernoulli generating functions gives the binomial polynomial. -/
theorem bernoulliProduct (p z : Rat) :
    (1-p+p*z)^2=(1-p)^2+2*p*(1-p)*z+p^2*z^2 := by grind

/-- Generating polynomial of a convolution of two laws supported on zero and one. (Topic reference, chapter PDF p. 1.) -/
theorem coefficientProduct (a b c d z : Rat) :
    (a+b*z)*(c+d*z)=a*c+(a*d+b*c)*z+b*d*z^2 := by grind

end PhysicsDegree.YearTwo.IntroductionToProbability.Chapter10
