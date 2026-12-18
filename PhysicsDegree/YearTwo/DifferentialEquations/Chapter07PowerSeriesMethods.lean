import Std

/-! # Power series methods -/

namespace PhysicsDegree.YearTwo.DifferentialEquations.Chapter07

/-- First three coefficients of a product, with explicit remainder. -/
theorem seriesProduct (a b c d t : Rat) :
    (a+b*t)*(c+d*t)=a*c+(a*d+b*c)*t+b*d*t^2 := by grind

/-- Finite geometric expansion through cubic order with exact remainder. (Topic reference, chapter PDF p. 1.) -/
theorem geometricRemainder (x : Rat) :
    (1-x)*(1+x+x^2+x^3)=1-x^4 := by grind

end PhysicsDegree.YearTwo.DifferentialEquations.Chapter07
