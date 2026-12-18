import Std

/-! # Examples -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter04

/-- For cruise control with linear drag, the equilibrium thrust cancels drag. -/
theorem cruiseBalance (thrust drag speed : Rat) (h : thrust - drag * speed = 0) :
    thrust = drag * speed := by grind

/-- For cruise control with linear drag, equal thrust yields a
homogeneous equation for the difference between two speeds. -/
theorem cruiseDifference (m a b u d v w : Rat)
    (first : m*a = u-d*v) (second : m*b = u-d*w) :
    m*(a-b) = -d*(v-w) := by grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter04
