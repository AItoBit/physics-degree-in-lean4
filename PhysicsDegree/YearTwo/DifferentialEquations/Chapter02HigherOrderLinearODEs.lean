import Std

/-! # Higher order linear ODEs -/

namespace PhysicsDegree.YearTwo.DifferentialEquations.Chapter02

/-- Superposition for pointwise solution jets of a homogeneous linear equation. -/
theorem linearJets (a b c x y z u v w : Rat) :
    (z+a*y+b*x=0) → (w+a*v+b*u=0) → z+c*w+a*(y+c*v)+b*(x+c*u)=0 := by grind

/-- Substitute the two second derivatives to recover Abel's identity at a point. (Topic reference, chapter PDF p. 13.) -/
theorem wronskianDerivative (a b x y u v : Rat) :
    x*(-a*v-b*u)-u*(-a*y-b*x)=(-a)*(x*v-u*y) := by grind

end PhysicsDegree.YearTwo.DifferentialEquations.Chapter02
