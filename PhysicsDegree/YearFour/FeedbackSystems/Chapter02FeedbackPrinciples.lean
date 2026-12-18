import Std

/-! # Feedback Principles -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter02

/-- Clear the closed-loop denominator in the scalar negative feedback equation. -/
theorem closedLoop (r y k : Rat) (h : y = k * (r - y)) :
    (1 + k) * y = k * r := by grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter02
