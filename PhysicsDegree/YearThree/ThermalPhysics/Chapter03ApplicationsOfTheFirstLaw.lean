import Std

/-! # Applications of the first law -/

namespace PhysicsDegree.YearThree.ThermalPhysics.Chapter03

/-- At constant pressure, heat supplied equals the increase in enthalpy
when expansion is the only work mode. -/
theorem constantPressureHeat (u₁ u₂ p v₁ v₂ q : Rat)
    (law : u₂-u₁ = q-p*(v₂-v₁)) :
    (u₂+p*v₂) - (u₁+p*v₁) = q := by grind

end PhysicsDegree.YearThree.ThermalPhysics.Chapter03
