import Std

/-! # The Motion of Rigid Bodies -/

namespace PhysicsDegree.YearThree.ClassicalDynamics.Chapter03

/-- Parallel-axis identity for equal point masses at signed coordinates ±r. -/
theorem parallelAxisPair (m r d : Rat) :
    m*(r+d)*(r+d) + m*(-r+d)*(-r+d) = 2*m*r*r + 2*m*d*d := by grind

/-- Parallel-axis theorem for two arbitrary masses in one transverse
coordinate, using the center-of-mass constraint (chapter PDF p. 8). -/
theorem parallelAxisTwoMasses (m n x y d : Rat) (center : m*x+n*y = 0) :
    m*(x+d)^2 + n*(y+d)^2 = m*x^2 + n*y^2 + (m+n)*d^2 := by
  calc
    _ = m*x^2 + n*y^2 + (m+n)*d^2 + 2*d*(m*x+n*y) := by grind
    _ = _ := by rw [center]; grind

end PhysicsDegree.YearThree.ClassicalDynamics.Chapter03
