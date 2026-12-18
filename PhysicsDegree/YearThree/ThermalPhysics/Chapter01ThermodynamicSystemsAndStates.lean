import Std

/-! # Thermodynamic systems and states -/

namespace PhysicsDegree.YearThree.ThermalPhysics.Chapter01

/-- For a fixed amount of ideal gas at constant temperature,
the pressure-volume product is conserved. -/
theorem isothermalProduct (p₁ v₁ p₂ v₂ n r t : Rat)
    (h₁ : p₁*v₁ = n*r*t) (h₂ : p₂*v₂ = n*r*t) :
    p₁*v₁ = p₂*v₂ := h₁.trans h₂.symm

/-- Equal pressure-volume products for the same nonzero amount of ideal
gas imply equal temperatures (chapter PDF p. 2). -/
theorem equalProducts (p v q w t u nR : Rat) (nz : nR ≠ 0)
    (first : p*v = nR*t) (second : q*w = nR*u) (eq : p*v = q*w) :
    t = u := by
  have prod : nR*(t-u) = 0 := by grind
  have hz := (Rat.mul_eq_zero.mp prod).resolve_left nz
  grind

end PhysicsDegree.YearThree.ThermalPhysics.Chapter01
