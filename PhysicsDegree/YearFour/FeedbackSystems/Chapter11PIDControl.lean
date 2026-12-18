import Std

/-! # PID Control -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter11

/-- With constant sampled error, the backward difference term vanishes. -/
theorem pidConstantError (kp ki kd e acc : Rat) :
    kp*e + ki*acc + kd*(e - e) = kp*e + ki*acc := by grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter11
