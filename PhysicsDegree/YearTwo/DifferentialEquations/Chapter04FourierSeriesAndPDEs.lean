import Std

/-! # Fourier series and PDEs -/

namespace PhysicsDegree.YearTwo.DifferentialEquations.Chapter04

/-- A linear combination preserves a zero Dirichlet boundary value. -/
theorem boundaryValue (a b u v : Rat) :
    (u=0) → (v=0) → a*u+b*v=0 := by grind

end PhysicsDegree.YearTwo.DifferentialEquations.Chapter04
