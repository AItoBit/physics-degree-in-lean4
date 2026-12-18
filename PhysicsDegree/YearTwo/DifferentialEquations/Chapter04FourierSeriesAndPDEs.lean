import Std

/-! # Fourier series and PDEs -/

namespace PhysicsDegree.YearTwo.DifferentialEquations.Chapter04

/-- A linear combination preserves a zero Dirichlet boundary value. -/
theorem boundaryValue (a b u v : Rat) :
    (u=0) → (v=0) → a*u+b*v=0 := by grind

/-- The sum of squared characteristic variables equals twice the scaled wave energy density. (Topic reference, chapter PDF p. 44.) -/
theorem waveCharacteristics (u v c : Rat) :
    (u+c*v)^2+(u-c*v)^2=2*(u^2+c^2*v^2) := by grind

end PhysicsDegree.YearTwo.DifferentialEquations.Chapter04
