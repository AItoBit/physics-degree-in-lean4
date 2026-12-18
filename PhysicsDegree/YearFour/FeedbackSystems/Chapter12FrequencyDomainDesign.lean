import Std

/-! # Frequency Domain Design -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter12

/-- Scalar sensitivity and complementary sensitivity sum to one. -/
theorem sensitivityIdentity (s loopGain : Rat) (h : (1 + loopGain)*s = 1) :
    s + loopGain*s = 1 := by grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter12
