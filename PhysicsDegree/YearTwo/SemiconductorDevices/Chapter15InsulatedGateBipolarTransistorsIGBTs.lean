import Std

/-! # Insulated Gate Bipolar Transistors IGBTs -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter15

/-- Average conduction loss for a constant on-state voltage and current. -/
theorem conductionLoss (d v i : Rat) :
    d*(v*i)+(1-d)*(v*0)=v*(d*i) := by grind

/-- Conduction and turn-on and turn-off energy budgets combine into average loss. (Topic reference, chapter PDF p. 1.) -/
theorem switchingBudget (f a b d v i : Rat) :
    f*a+f*b+d*v*i=f*(a+b)+d*(v*i) := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter15
