import Std

/-! # The Lagrangian Formalism -/

namespace PhysicsDegree.YearThree.ClassicalDynamics.Chapter02

/-- The Legendre transform of a quadratic kinetic term minus potential gives total
energy, expressed here with both sides doubled. -/
theorem quadraticLegendre (m v potential momentum : Rat)
    (h : momentum = m*v) :
    2*momentum*v - (m*v*v - 2*potential) = m*v*v + 2*potential := by grind

/-- For a harmonic oscillator, the Euler–Lagrange equation makes the
chain-rule expression for the energy rate vanish. -/
theorem oscillatorEnergyRate (m k q v a : Rat) (motion : m*a = -(k*q)) :
    m*v*a + k*q*v = 0 := by
  calc
    _ = (m*a + k*q)*v := by grind
    _ = _ := by rw [motion]; grind

end PhysicsDegree.YearThree.ClassicalDynamics.Chapter02
