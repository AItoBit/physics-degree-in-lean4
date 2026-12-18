import Std

/-! # Atoms in Electromagnetic Fields -/

namespace PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter04

/-- Adjacent magnetic sublevels are equally spaced in the linear Zeeman model. -/
theorem zeemanSpacing (base slope m : Rat) :
    (base+slope*(m+1)) - (base+slope*m) = slope := by grind

end PhysicsDegree.YearThree.TopicsInQuantumMechanics.Chapter04
