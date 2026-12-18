import Std

/-! # State Feedback -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter07

/-- Unit input gain allows any prescribed scalar closed-loop pole. -/
theorem polePlacement (a pole x : Rat) :
    a*x - (a - pole)*x = pole*x := by grind

/-- In a two-state controllable canonical form, choose both feedback
coefficients to match a prescribed pair of poles. -/
theorem twoPolePlacement (a b p q s : Rat) :
    s^2 + (b + (-(p+q)-b))*s + (a + (p*q-a)) = (s-p)*(s-q) := by grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter07
