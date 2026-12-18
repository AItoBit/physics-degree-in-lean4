import Std

/-! # More on eigenvalue problems -/

namespace PhysicsDegree.YearTwo.DifferentialEquations.Chapter05

/-- Linearity preserves an eigenvalue under scaling at the level of a solution jet. -/
theorem scaledEigenEquation (k c u z : Rat) :
    (-z=k*u) → -(c*z)=k*(c*u) := by grind

end PhysicsDegree.YearTwo.DifferentialEquations.Chapter05
