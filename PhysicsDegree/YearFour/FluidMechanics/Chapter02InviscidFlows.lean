import Std

/-! # Inviscid Flows -/

namespace PhysicsDegree.YearFour.FluidMechanics.Chapter02

/-- Horizontal Bernoulli balance gives the pressure drop in factored form. -/
theorem pressureDrop (p q density u v : Rat)
    (h : 2*p + density*u^2 = 2*q + density*v^2) :
    2*(p-q) = density*(v-u)*(v+u) := by grind

end PhysicsDegree.YearFour.FluidMechanics.Chapter02
