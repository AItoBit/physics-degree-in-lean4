import Std

/-! # Simulation of the d 2 Ising Model -/

namespace PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter13

/-- Energy increment from flipping a spin with four fixed neighbors. -/
theorem spinFlip (j s a b c d : Rat) :
    (-j)*(-s)*(a+b+c+d)-(-j)*s*(a+b+c+d)=2*j*s*(a+b+c+d) := by grind

end PhysicsDegree.YearTwo.ComputationalPhysicsCpp.Chapter13
