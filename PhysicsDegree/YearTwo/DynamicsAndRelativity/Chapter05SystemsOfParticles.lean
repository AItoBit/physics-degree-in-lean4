import Std

/-! # Systems of Particles -/

namespace PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter05

/-- Internal action and reaction leave the net external force. -/
theorem internalForces (f g h : Rat) :
    (f+h)+(g-h)=f+g := by grind

end PhysicsDegree.YearTwo.DynamicsAndRelativity.Chapter05
