import Std

/-! # Examples -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter04

/-- For cruise control with linear drag, the equilibrium thrust cancels drag. -/
theorem cruiseBalance (thrust drag speed : Rat) (h : thrust - drag * speed = 0) :
    thrust = drag * speed := by grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter04
