import Std

/-! # Third law of thermodynamics -/

namespace PhysicsDegree.YearThree.ThermalPhysics.Chapter08

/-- Under a common zero-temperature entropy normalization, the isothermal
entropy change between any two allowed configurations vanishes at zero. -/
theorem zeroTemperatureChange {Config : Type} (entropy : Config → Rat → Rat)
    (common : Rat) (law : ∀ c, entropy c 0 = common) (a b : Config) :
    entropy b 0 - entropy a 0 = 0 := by rw [law, law]; grind

/-- A zero-temperature entropy offset cancels from the difference
between two heating paths (chapter PDF p. 1). -/
theorem commonReference (s a b : Rat) : (a-s)-(b-s) = a-b := by grind

end PhysicsDegree.YearThree.ThermalPhysics.Chapter08
