import Std

/-! # Power Series -/

namespace PhysicsDegree.YearOne.CalculusVol2.Chapter06

/-- Terms through degree two of a product of two linear polynomials. -/
theorem quadraticProduct (a b c d x : Rat) :
    (a+b*x)*(c+d*x) = a*c+(a*d+b*c)*x+b*d*x^2 := by grind

/-- Exact cubic remainder after truncating the geometric expansion at degree two. -/
theorem geometricRemainder (x : Rat)
    : 1-(1-x)*(1+x+x^2)=x^3 := by grind

end PhysicsDegree.YearOne.CalculusVol2.Chapter06
