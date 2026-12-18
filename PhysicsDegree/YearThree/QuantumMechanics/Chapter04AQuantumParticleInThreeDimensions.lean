import Std

/-! # A Quantum Particle in Three Dimensions -/

namespace PhysicsDegree.YearThree.QuantumMechanics.Chapter04

/-- The orbital angular momentum r × p is orthogonal to the position vector. -/
theorem orbitalOrthogonality (x y z px py pz : Rat) :
    x*(y*pz-z*py) + y*(z*px-x*pz) + z*(x*py-y*px) = 0 := by grind

end PhysicsDegree.YearThree.QuantumMechanics.Chapter04
