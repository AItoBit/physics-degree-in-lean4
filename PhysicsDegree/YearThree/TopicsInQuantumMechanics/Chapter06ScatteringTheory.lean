import Std

/-! # Scattering Theory -/

namespace PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter06

/-- Two complex scattering amplitudes with vanishing real inner product
give an additive differential cross section. -/
theorem incoherentCrossSection (a b c d : Rat) (ortho : a*c+b*d = 0) :
    (a+c)*(a+c) + (b+d)*(b+d) = (a*a+b*b) + (c*c+d*d) := by grind

/-- An impenetrable barrier with unit incoming flux and zero
transmission has unit reflection (chapter PDF p. 17). -/
theorem impenetrableBarrier (r t : Rat) (flux : r+t = 1) (blocked : t = 0) :
    r = 1 := by grind

end PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter06
