import Std

/-! # Frequency Domain Design -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter12

/-- Scalar sensitivity and complementary sensitivity sum to one. -/
theorem sensitivityIdentity (s loopGain : Rat) (h : (1 + loopGain)*s = 1) :
    s + loopGain*s = 1 := by grind

/-- The sensitivity identity forces the closed-loop denominator
to be nonzero at any sampled frequency with finite sensitivity. -/
theorem denominatorNonzero (s gain : Rat) (h : (1+gain)*s = 1) :
    1+gain ≠ 0 := by
  intro hz
  rw [hz] at h
  grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter12
