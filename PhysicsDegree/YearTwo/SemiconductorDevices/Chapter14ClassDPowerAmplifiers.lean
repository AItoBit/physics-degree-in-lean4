import Std

/-! # Class D Power Amplifiers -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter14

/-- Average output of a bipolar switching stage at duty fraction d. -/
theorem pwmAverage (d v : Rat) :
    d*v+(1-d)*(-v)=(2*d-1)*v := by grind

/-- Complementary duty fractions give opposite mean voltages in a bipolar bridge. (Topic reference, chapter PDF p. 1.) -/
theorem complementaryDuty (d v : Rat) :
    (1-d)*v+(1-(1-d))*(-v)= -(d*v+(1-d)*(-v)) := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter14
