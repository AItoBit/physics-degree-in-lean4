import Std

/-! # Introduction -/

namespace PhysicsDegree.YearThree.QuantumMechanics.Chapter01

/-- The Born weight of one amplitude is invariant under a global sign change. -/
theorem signInvariantWeight (re im : Rat) :
    (-re)*(-re) + (-im)*(-im) = re*re + im*im := by grind

/-- Multiplication by a unit complex phase preserves the Born weight of
an amplitude in rational coordinates (probability, chapter PDF p. 1). -/
theorem phaseInvariantWeight (x y a b : Rat) (unit : a*a+b*b = 1) :
    (a*x-b*y)^2 + (a*y+b*x)^2 = x*x+y*y := by
  calc
    _ = (a*a+b*b)*(x*x+y*y) := by grind
    _ = _ := by rw [unit]; grind

end PhysicsDegree.YearThree.QuantumMechanics.Chapter01
