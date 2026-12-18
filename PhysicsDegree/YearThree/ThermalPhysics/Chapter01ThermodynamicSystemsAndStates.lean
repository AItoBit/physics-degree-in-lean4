import Std

/-! # Thermodynamic systems and states -/

namespace PhysicsDegree.YearThree.ThermalPhysics.Chapter01

/-- For a fixed amount of ideal gas at constant temperature,
the pressure-volume product is conserved. -/
theorem isothermalProduct (p₁ v₁ p₂ v₂ n r t : Rat)
    (h₁ : p₁*v₁ = n*r*t) (h₂ : p₂*v₂ = n*r*t) :
    p₁*v₁ = p₂*v₂ := h₁.trans h₂.symm

end PhysicsDegree.YearThree.ThermalPhysics.Chapter01
