import Std

/-! # Entropy and some consequences of the 2nd law -/

namespace PhysicsDegree.YearThree.ThermalPhysics.Chapter05

/-- Entropy production adds when two subsystems exchange heat, with the
same entropy flux leaving one and entering the other. -/
theorem entropyBalance (flux generatedA generatedB : Rat) :
    (generatedA-flux) + (generatedB+flux) = generatedA + generatedB := by grind

end PhysicsDegree.YearThree.ThermalPhysics.Chapter05
