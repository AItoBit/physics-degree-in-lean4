import Std

/-! # PID Control -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter11

/-- With constant sampled error, the backward difference term vanishes. -/
theorem pidConstantError (kp ki kd e acc : Rat) :
    kp*e + ki*acc + kd*(e - e) = kp*e + ki*acc := by grind

/-- Chapter PDF p. 2, Fig. 11.1. With equal integrator states and
backward differences, moving derivative action to the measurement
removes exactly the reference kick. -/
theorem derivativeKick (kp ki kd r rOld y yOld acc : Rat) :
    (kp*(r-y) + ki*acc + kd*((r-y) - (rOld-yOld))) -
    (kp*(r-y) + ki*acc - kd*(y-yOld)) = kd*(r-rOld) := by grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter11
