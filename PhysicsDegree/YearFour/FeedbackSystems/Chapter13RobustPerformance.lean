import Std

/-! # Robust Performance -/

namespace PhysicsDegree.YearFour.FeedbackSystems.Chapter13

/-- Factor the characteristic expression under multiplicative plant uncertainty. -/
theorem perturbedLoop (gain delta t : Rat) (ht : (1 + gain)*t = gain) :
    1 + gain*(1 + delta) = (1 + gain)*(1 + t*delta) := by
  calc
    _ = (1 + gain) + gain*delta := by grind
    _ = (1 + gain) + ((1 + gain)*t)*delta := by rw [ht]
    _ = _ := by grind

end PhysicsDegree.YearFour.FeedbackSystems.Chapter13
