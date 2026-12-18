import Std

/-! # Power series methods -/

namespace PhysicsDegree.YearTwo.DifferentialEquations.Chapter07

/-- First three coefficients of a product, with explicit remainder. -/
theorem seriesProduct (a b c d t : Rat) :
    (a+b*t)*(c+d*t)=a*c+(a*d+b*c)*t+b*d*t^2 := by grind

end PhysicsDegree.YearTwo.DifferentialEquations.Chapter07
