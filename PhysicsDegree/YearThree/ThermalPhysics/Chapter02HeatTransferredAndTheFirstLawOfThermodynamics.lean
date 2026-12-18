import Std

/-! # Heat transferred and the first law of thermodynamics -/

namespace PhysicsDegree.YearThree.ThermalPhysics.Chapter02

/-- In a closed cycle the net heat equals the net work done by the system. -/
theorem cyclicFirstLaw (u₁ u₂ heat work : Rat)
    (law : u₂-u₁ = heat-work) (cycle : u₂ = u₁) : heat = work := by grind

/-- First-law balances compose across a common intermediate state
(chapter PDF p. 2). -/
theorem composeProcesses (a b c q r w z : Rat)
    (first : b-a = q-w) (second : c-b = r-z) :
    c-a = (q+r)-(w+z) := by grind

end PhysicsDegree.YearThree.ThermalPhysics.Chapter02
