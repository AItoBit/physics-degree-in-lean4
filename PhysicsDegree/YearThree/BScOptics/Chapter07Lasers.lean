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

end PhysicsDegree.YearThree.BScOptics.Chapter07
