import Std

/-! # Fundamental Limits -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter14

/-- The two complementary scalar sensitivities cannot both vanish. -/
theorem simultaneousRejectionImpossible (s t : Rat) (h : s + t = 1) :
    ¬ (s = 0 ∧ t = 0) := by grind

/-- For real-valued complementary responses, their squared sum
has a fixed excess over one half given by the mismatch. -/
theorem sensitivityTradeoff (s t : Rat) (h : s+t = 1) :
    2*(s^2+t^2) = 1+(s-t)^2 := by
  calc
    _ = (s+t)^2 + (s-t)^2 := by grind
    _ = _ := by rw [h]; grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter14
