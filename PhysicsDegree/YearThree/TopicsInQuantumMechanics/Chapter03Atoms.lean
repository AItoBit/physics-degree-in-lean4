import Std

/-! # Atoms -/

namespace PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter03

/-- Exchanging two identical particles reverses the sign of a two-orbital determinant. -/
theorem exchangeAntisymmetry {X : Type} (f g : X → Rat) (x y : X) :
    f y*g x - f x*g y = -(f x*g y - f y*g x) := by grind

/-- The Pauli X and Z matrices anticommute on two-component real
spinors (Pauli matrices, chapter PDF p. 15). -/
theorem pauliXZ (a b : Rat) :
    let X := fun p : Rat × Rat => (p.2, p.1)
    let Z := fun p : Rat × Rat => (p.1, -p.2)
    X (Z (a,b)) = (-(Z (X (a,b))).1, -(Z (X (a,b))).2) := by
  simp

end PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter03
