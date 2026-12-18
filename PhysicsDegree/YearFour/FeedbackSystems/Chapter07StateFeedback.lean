import Std

/-! # State Feedback -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter07

/-- Unit input gain allows any prescribed scalar closed-loop pole. -/
theorem polePlacement (a pole x : Rat) :
    a*x - (a - pole)*x = pole*x := by grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter07
