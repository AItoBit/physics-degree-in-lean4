import Std

/-! # Feedback Principles -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter02

/-- Clear the closed-loop denominator in the scalar negative feedback equation. -/
theorem closedLoop (r y k : Rat) (h : y = k * (r - y)) :
    (1 + k) * y = k * r := by grind

/-- Chapter PDF p. 3, linear regime. Multiplying the residual error by the
closed-loop denominator recovers the reference. -/
theorem errorEquation (r y k : Rat) (h : y = k * (r - y)) :
    (1 + k) * (r - y) = r := by
  have eq := closedLoop r y k h
  grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter02
