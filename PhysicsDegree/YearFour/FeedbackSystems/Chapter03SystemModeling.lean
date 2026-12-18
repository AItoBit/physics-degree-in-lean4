import Std

/-! # System Modeling -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter03

/-- Total stored mass in two connected tanks is independent of the internal flow. -/
theorem tankBalance (inflow transfer outflow : Rat) :
    (inflow - transfer) + (transfer - outflow) = inflow - outflow := by grind

/-- A forward Euler step preserves the closed two-tank inventory
for any step size and any internal flow rate. -/
theorem discreteInventory (x y dt flow : Rat) :
    (x - dt*flow) + (y + dt*flow) = x + y := by grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter03
