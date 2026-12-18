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

/-- A nonzero nominal characteristic value and a nonzero uncertainty
factor suffice to rule out a perturbed zero at the sampled point. -/
theorem robustNonzero (gain delta t : Rat) (ht : (1 + gain)*t = gain)
    (nominal : 1 + gain ≠ 0) (margin : 1 + t*delta ≠ 0) :
    1 + gain*(1 + delta) ≠ 0 := by
  rw [perturbedLoop gain delta t ht]
  intro hz
  exact (Rat.mul_eq_zero.mp hz).elim nominal margin

end PhysicsDegree.YearFour.FeedbackSystems.Chapter13
