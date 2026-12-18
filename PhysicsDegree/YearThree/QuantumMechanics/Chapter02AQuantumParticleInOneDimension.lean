import Std

/-! # A Quantum Particle in One Dimension -/

namespace PhysicsDegree.YearThree.QuantumMechanics.Chapter02

/-- At fixed well width and mass, doubling the mode index quadruples
the energy in the infinite square well spectrum. -/
theorem doubledMode (scale n : Rat) :
    scale*(2*n)*(2*n) = 4*(scale*n*n) := by grind

/-- The gap between consecutive infinite well levels is linear in
the lower mode number (chapter PDF p. 8). -/
theorem adjacentGap (scale n : Rat) :
    scale*(n+1)^2 - scale*n^2 = scale*(2*n+1) := by grind

end PhysicsDegree.YearThree.QuantumMechanics.Chapter02
