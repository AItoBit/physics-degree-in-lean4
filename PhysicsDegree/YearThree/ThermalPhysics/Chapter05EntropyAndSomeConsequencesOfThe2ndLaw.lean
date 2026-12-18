import Std

/-! # Entropy and some consequences of the 2nd law -/

namespace PhysicsDegree.YearThree.ThermalPhysics.Chapter05

/-- Entropy production adds when two subsystems exchange heat, with the
same entropy flux leaving one and entering the other. -/
theorem entropyBalance (flux generatedA generatedB : Rat) :
    (generatedA-flux) + (generatedB+flux) = generatedA + generatedB := by grind

/-- A common shift of entropy reference leaves all entropy differences
unchanged (chapter PDF p. 2). -/
theorem entropyReference (a b shift : Rat) : (b+shift)-(a+shift) = b-a := by grind

end PhysicsDegree.YearThree.ThermalPhysics.Chapter05
