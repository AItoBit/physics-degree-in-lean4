import Std

/-! # Fundamental Limits -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter14

/-- The two complementary scalar sensitivities cannot both vanish. -/
theorem simultaneousRejectionImpossible (s t : Rat) (h : s + t = 1) :
    ¬ (s = 0 ∧ t = 0) := by grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter14
