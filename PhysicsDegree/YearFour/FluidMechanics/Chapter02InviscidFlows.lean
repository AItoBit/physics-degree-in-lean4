import Std

/-! # Inviscid Flows -/

namespace PhysicsDegree.YearFour.FluidMechanics.Chapter02

/-- Horizontal Bernoulli balance gives the pressure drop in factored form. -/
theorem pressureDrop (p q density u v : Rat)
    (h : 2*p + density*u^2 = 2*q + density*v^2) :
    2*(p-q) = density*(v-u)*(v+u) := by grind

/-- Chapter PDF p. 8. With a conservative body force, inclining the
streamline adds a potential term to the horizontal pressure drop. -/
theorem bernoulliPotential (p q density u v a b : Rat)
    (h : 2*p + density*(u^2 + 2*a) = 2*q + density*(v^2 + 2*b)) :
    2*(p-q) = density*((v-u)*(v+u) + 2*(b-a)) := by grind

end PhysicsDegree.YearFour.FluidMechanics.Chapter02
