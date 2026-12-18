import Std

/-! # Heat transferred and the first law of thermodynamics -/

namespace PhysicsDegree.YearThree.ThermalPhysics.Chapter02

/-- In a closed cycle the net heat equals the net work done by the system. -/
theorem cyclicFirstLaw (u₁ u₂ heat work : Rat)
    (law : u₂-u₁ = heat-work) (cycle : u₂ = u₁) : heat = work := by grind

end PhysicsDegree.YearThree.ThermalPhysics.Chapter02
