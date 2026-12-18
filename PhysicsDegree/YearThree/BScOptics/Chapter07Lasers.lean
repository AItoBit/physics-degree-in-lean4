import Std

/-! # Lasers -/

namespace PhysicsDegree.YearThree.BScOptics.Chapter07

/-- At threshold the round-trip gain exactly compensates the attenuation factor. -/
theorem thresholdRoundTrip (gain transmission intensity : Rat)
    (h : gain * transmission = 1) :
    transmission * (gain * intensity) = intensity := by
  calc
    _ = (gain * transmission) * intensity := by grind
    _ = _ := by rw [h]; grind

/-- At fixed total population, inversion is equivalent to the upper
population exceeding half the total (chapter PDF p. 1). -/
theorem inversionCriterion (lower upper total : Nat) (count : total = lower+upper) :
    lower < upper ↔ total < 2*upper := by omega

end PhysicsDegree.YearThree.BScOptics.Chapter07
