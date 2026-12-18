import Std

/-! # System Modeling -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter03

/-- Total stored mass in two connected tanks is independent of the internal flow. -/
theorem tankBalance (inflow transfer outflow : Rat) :
    (inflow - transfer) + (transfer - outflow) = inflow - outflow := by grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter03
