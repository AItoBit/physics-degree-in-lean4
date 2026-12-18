import Std

/-! # More on eigenvalue problems -/

namespace PhysicsDegree.YearTwo.DifferentialEquations.Chapter05

/-- Linearity preserves an eigenvalue under scaling at the level of a solution jet. -/
theorem scaledEigenEquation (k c u z : Rat) :
    (-z=k*u) → -(c*z)=k*(c*u) := by grind

/-- Squared norm of a combination of two orthogonal coefficient vectors. (Topic reference, chapter PDF p. 4.) -/
theorem orthogonalExpansion (x y u v a b : Rat) :
    x*u+y*v=0 → (a*x+b*u)^2+(a*y+b*v)^2=a^2*(x^2+y^2)+b^2*(u^2+v^2) := by grind

end PhysicsDegree.YearTwo.DifferentialEquations.Chapter05
