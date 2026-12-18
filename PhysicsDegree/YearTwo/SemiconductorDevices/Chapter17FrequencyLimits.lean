import Std

/-! # Frequency Limits -/

namespace PhysicsDegree.YearTwo.SemiconductorDevices.Chapter17

/-- Adjacent bandwidths add when the upper and lower cutoffs meet. -/
theorem bandwidth (low mid high : Rat) :
    (mid-low)+(high-mid)=high-low := by grind

/-- Squared magnitude of the product of two normalized first-order denominators. (Topic reference, chapter PDF p. 1.) -/
theorem polePair (x y : Rat) :
    (1-x*y)^2+(x+y)^2=(1+x^2)*(1+y^2) := by grind

end PhysicsDegree.YearTwo.SemiconductorDevices.Chapter17
