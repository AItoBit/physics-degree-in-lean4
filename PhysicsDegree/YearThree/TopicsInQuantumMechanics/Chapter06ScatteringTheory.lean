import Std

/-! # Scattering Theory -/

namespace PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter06

/-- Two complex scattering amplitudes with vanishing real inner product
give an additive differential cross section. -/
theorem incoherentCrossSection (a b c d : Rat) (ortho : a*c+b*d = 0) :
    (a+c)*(a+c) + (b+d)*(b+d) = (a*a+b*b) + (c*c+d*d) := by grind

end PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter06
