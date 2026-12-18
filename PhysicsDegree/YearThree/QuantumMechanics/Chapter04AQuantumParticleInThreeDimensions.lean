import Std

/-! # A Quantum Particle in Three Dimensions -/

namespace PhysicsDegree.YearThree.QuantumMechanics.Chapter04

/-- The orbital angular momentum r × p is orthogonal to the position vector. -/
theorem orbitalOrthogonality (x y z px py pz : Rat) :
    x*(y*pz-z*py) + y*(z*px-x*pz) + z*(x*py-y*px) = 0 := by grind

/-- Squared orbital angular momentum via the radial momentum component
(chapter PDF p. 1). -/
theorem orbitalMagnitude (x y z a b c : Rat) :
    (y*c-z*b)^2 + (z*a-x*c)^2 + (x*b-y*a)^2 =
      (x^2+y^2+z^2)*(a^2+b^2+c^2) - (x*a+y*b+z*c)^2 := by grind

end PhysicsDegree.YearThree.QuantumMechanics.Chapter04
