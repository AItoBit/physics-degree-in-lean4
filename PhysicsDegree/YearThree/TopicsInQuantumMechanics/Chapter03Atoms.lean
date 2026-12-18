import Std

/-! # Atoms -/

namespace PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter03

/-- Exchanging two identical particles reverses the sign of a two-orbital determinant. -/
theorem exchangeAntisymmetry {X : Type} (f g : X → Rat) (x y : X) :
    f y*g x - f x*g y = -(f x*g y - f y*g x) := by grind

end PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter03
