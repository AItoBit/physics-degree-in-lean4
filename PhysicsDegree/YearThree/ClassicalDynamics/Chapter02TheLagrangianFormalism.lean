import Std

/-! # The Lagrangian Formalism -/

namespace PhysicsDegree.YearThree.ClassicalDynamics.Chapter02

/-- The Legendre transform of a quadratic kinetic term minus potential gives total
energy, expressed here with both sides doubled. -/
theorem quadraticLegendre (m v potential momentum : Rat)
    (h : momentum = m*v) :
    2*momentum*v - (m*v*v - 2*potential) = m*v*v + 2*potential := by grind

end PhysicsDegree.YearThree.ClassicalDynamics.Chapter02
