import Std

/-! # JFET Small Signal Amplifiers -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter11

/-- Source degeneration collects the feedback term on the current side. -/
theorem sourceFeedback (i g v r : Rat) :
    (i=g*(v-r*i)) → (1+g*r)*i=g*v := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter11
